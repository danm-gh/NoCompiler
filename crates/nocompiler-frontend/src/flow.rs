//! ISA-generic forward abstract interpretation for annotation candidates.
//! The linked-image checker validates emitted annotations.
use crate::{
    machine::{
        CmpRhs, CmpUpdate, CondOp, FLAG_LHS, FLAG_RHS, IsaSpec, MachineFunc, MachineOp,
        MachinePoint,
    },
    target::Target,
};
use nocompiler_typed::{
    asm::Func,
    isa::{Instr, Reg, SP, ZERO},
    lin::{Lin, Var},
};
use std::collections::{BTreeMap, BTreeSet};

pub type Nodes = BTreeSet<usize>;
#[derive(Clone, Default, PartialEq, Eq)]
pub struct State {
    pub regs: BTreeMap<Reg, Lin>,
    pub words: BTreeMap<(Var, i128), Lin>,
}
pub const ENTRY_SP: Var = Var(u32::MAX);
pub fn entry() -> State {
    State {
        regs: BTreeMap::from([(SP, Lin::var(ENTRY_SP))]),
        words: BTreeMap::new(),
    }
}
impl State {
    pub fn reg(&self, reg: Reg) -> Option<Lin> {
        self.reg_for(reg, IsaSpec::for_target(Target::Riscv64))
    }

    pub fn reg_for(&self, reg: Reg, isa: IsaSpec) -> Option<Lin> {
        if isa.is_zero(reg) {
            Some(Lin::default())
        } else {
            self.regs.get(&reg).cloned()
        }
    }

    pub fn after_call_for(&mut self, isa: IsaSpec) {
        self.regs.retain(|r, _| isa.is_preserved(*r));
        self.words.clear();
    }

    pub fn edge_constant_op(
        &self,
        op: &MachineOp,
        index: usize,
        successor: usize,
        isa: IsaSpec,
    ) -> Option<(Reg, Lin)> {
        if let MachineOp::Branch {
            op: op @ (CondOp::Eq | CondOp::Ne),
            rs1,
            rs2,
            target,
        } = *op
            && target != index + 1
            && (successor == target) == (op == CondOp::Eq)
        {
            match (self.reg_for(rs1, isa), self.reg_for(rs2, isa)) {
                (Some(value), _) if value.as_const().is_some() && !isa.is_zero(rs2) => {
                    Some((rs2, value))
                }
                (_, Some(value)) if value.as_const().is_some() && !isa.is_zero(rs1) => {
                    Some((rs1, value))
                }
                _ => None,
            }
        } else {
            None
        }
    }

    pub fn step_point(&mut self, point: &MachinePoint, isa: IsaSpec, opaque: Option<Var>) {
        // Snapshot pre-step comparison operands before `op` can overwrite them (e.g. `subs x9, x9, #1`).
        let cmp_snapshot = match point.cmp {
            Some(CmpUpdate::Sub { lhs, rhs }) => {
                let l = self.reg_for(lhs, isa);
                let r = match rhs {
                    CmpRhs::Reg(reg) => self.reg_for(reg, isa),
                    CmpRhs::Imm(imm) => Some(Lin::konst(imm.into())),
                };
                Some(Some((l, r)))
            }
            Some(CmpUpdate::Clear) => Some(None),
            None => None,
        };

        let word_bytes = i128::from(isa.word_bytes);
        let mut handled = false;
        let out = match &point.op {
            MachineOp::Nop | MachineOp::Branch { .. } => {
                handled = true;
                None
            }
            MachineOp::AddImm { rs1, imm, .. } => self
                .reg_for(*rs1, isa)
                .and_then(|v| v.add_const((*imm).into())),
            MachineOp::ShlImm { rs1, sh, .. } => {
                self.reg_for(*rs1, isa).and_then(|v| v.scale(1i128 << sh))
            }
            MachineOp::AddReg { rs1, rs2, sub, .. } => self
                .reg_for(*rs1, isa)
                .zip(self.reg_for(*rs2, isa))
                .and_then(|(a, b)| if *sub { a.sub(&b) } else { a.add(&b) }),
            MachineOp::AddShl {
                rs1, rs2, shl, sub, ..
            } => self
                .reg_for(*rs1, isa)
                .zip(self.reg_for(*rs2, isa).and_then(|b| b.scale(1i128 << shl)))
                .and_then(|(a, b)| if *sub { a.sub(&b) } else { a.add(&b) }),
            op if op.low_bit_mask() => opaque.map(Lin::var),
            MachineOp::Const { imm, .. } => Some(Lin::konst((*imm).into())),
            MachineOp::Load {
                rd,
                base,
                offset,
                width,
                writeback,
                ..
            } => {
                let loaded = if *width == isa.word_bytes {
                    address_for(self, *base, *offset, isa)
                        .and_then(word_key)
                        .and_then(|key| self.words.get(&key).cloned())
                } else {
                    None
                };
                if let Some(delta) = *writeback {
                    let updated = self
                        .reg_for(*base, isa)
                        .and_then(|v| v.add_const(delta.into()));
                    if let Some(val) = updated {
                        self.regs.insert(*base, val);
                    } else {
                        self.regs.remove(base);
                    }
                }
                if !isa.is_zero(*rd) {
                    if let Some(val) = loaded {
                        self.regs.insert(*rd, val);
                    } else {
                        self.regs.remove(rd);
                    }
                }
                handled = true;
                None
            }
            MachineOp::Store {
                rs,
                base,
                offset,
                width,
                writeback,
            } => {
                let key = address_for(self, *base, *offset, isa).and_then(word_key);
                self.words.retain(|&(b, start), _| {
                    key.is_some_and(|(v, off)| {
                        b == v && (start + word_bytes <= off || off + i128::from(*width) <= start)
                    })
                });
                if *width == isa.word_bytes
                    && let (Some(key), Some(value)) = (key, self.reg_for(*rs, isa))
                {
                    self.words.insert(key, value);
                }
                if let Some(delta) = *writeback {
                    let updated = self
                        .reg_for(*base, isa)
                        .and_then(|v| v.add_const(delta.into()));
                    if let Some(val) = updated {
                        self.regs.insert(*base, val);
                    } else {
                        self.regs.remove(base);
                    }
                }
                handled = true;
                None
            }
            MachineOp::Call { .. } => {
                self.after_call_for(isa);
                handled = true;
                None
            }
            MachineOp::Clobber {
                clobbers,
                writeback,
            } => {
                for r in clobbers {
                    self.regs.remove(r);
                }
                if let Some((base, delta)) = *writeback {
                    let updated = self
                        .reg_for(base, isa)
                        .and_then(|v| v.add_const(delta.into()));
                    if let Some(val) = updated {
                        self.regs.insert(base, val);
                    } else {
                        self.regs.remove(&base);
                    }
                }
                handled = true;
                None
            }
            _ => None,
        };
        if !handled
            && let Some(rd) = point.op.rd()
            && !isa.is_zero(rd)
        {
            if let Some(value) = out {
                self.regs.insert(rd, value);
            } else {
                self.regs.remove(&rd);
            }
        }
        match cmp_snapshot {
            Some(Some((l, r))) => {
                if let Some(v) = l {
                    self.regs.insert(FLAG_LHS, v);
                } else {
                    self.regs.remove(&FLAG_LHS);
                }
                if let Some(v) = r {
                    self.regs.insert(FLAG_RHS, v);
                } else {
                    self.regs.remove(&FLAG_RHS);
                }
            }
            Some(None) => {
                self.regs.remove(&FLAG_LHS);
                self.regs.remove(&FLAG_RHS);
            }
            None => {}
        }
    }
}

pub fn address(state: &State, base: Reg, offset: i64) -> Option<Lin> {
    address_for(state, base, offset, IsaSpec::for_target(Target::Riscv64))
}

pub fn address_for(state: &State, base: Reg, offset: i64, isa: IsaSpec) -> Option<Lin> {
    state.reg_for(base, isa)?.add_const(offset.into())
}

pub fn word_key(value: Lin) -> Option<(Var, i128)> {
    let (var, coef) = value.terms.first_key_value()?;
    (value.terms.len() == 1 && *coef == 1).then_some((*var, value.konst))
}

pub fn access(instr: &Instr) -> Option<(Reg, i64, u32, bool)> {
    match *instr {
        Instr::Load { op, rs1, off, .. } => Some((rs1, off, op.width(), false)),
        Instr::Store { op, rs1, off, .. } => Some((rs1, off, op.width(), true)),
        _ => None,
    }
}

pub fn call(instr: &Instr) -> Option<(&str, bool)> {
    match instr {
        Instr::CallPair {
            rd,
            target: nocompiler_typed::isa::Target::Symbol(name),
            ..
        }
        | Instr::Jal {
            rd,
            target: nocompiler_typed::isa::Target::Symbol(name),
        } => Some((name, *rd == ZERO)),
        _ => None,
    }
}

pub fn merge<'a>(mut states: impl Iterator<Item = &'a State>) -> State {
    let Some(first) = states.next() else {
        return State::default();
    };
    let mut result = first.clone();
    for state in states {
        result.regs.retain(|r, v| state.regs.get(r) == Some(v));
        result.words.retain(|r, v| state.words.get(r) == Some(v));
    }
    result
}

pub struct AffineJoin {
    pub bases: [Lin; 2],
    pub steps: [i128; 2],
    pub min: i128,
    pub max: i128,
}

/// Find the integer line through incoming pairs of affine values. The
/// symbolic components must be fixed across edges; only the distance along
/// the line can vary.
pub fn affine_join_for(
    incoming: &[&State],
    anchor: Reg,
    related: Reg,
    isa: IsaSpec,
) -> Option<AffineJoin> {
    let a = incoming.first()?.reg_for(anchor, isa)?;
    let b = incoming.first()?.reg_for(related, isa)?;
    let offsets: Vec<_> = incoming
        .iter()
        .map(|state| {
            let x = state.reg_for(anchor, isa)?.sub(&a)?.as_const()?;
            let y = state.reg_for(related, isa)?.sub(&b)?.as_const()?;
            Some((x, y))
        })
        .collect::<Option<_>>()?;
    let &(x, y) = offsets.iter().find(|&&(x, y)| x != 0 && y != 0)?;
    let gcd = |mut a: u128, mut b: u128| {
        while b != 0 {
            (a, b) = (b, a % b);
        }
        a
    };
    let divisor = i128::try_from(gcd(x.unsigned_abs(), y.unsigned_abs())).ok()?;
    let dx = x / divisor;
    let dy = y / divisor;
    let mut lo = 0;
    let mut hi = 0;
    let mut stride = 0;
    for (x, y) in offsets {
        let t = x.checked_div(dx)?;
        if dx.checked_mul(t)? != x || dy.checked_mul(t)? != y {
            return None;
        }
        lo = lo.min(t);
        hi = hi.max(t);
        stride = gcd(stride, t.unsigned_abs());
    }
    let stride = i128::try_from(stride).ok()?;
    Some(AffineJoin {
        bases: [a, b],
        steps: [dx.checked_mul(stride)?, dy.checked_mul(stride)?],
        min: lo.checked_div(stride)?,
        max: hi.checked_div(stride)?,
    })
}

pub struct Schedule {
    pub preds: Vec<Nodes>,
    pub order: Vec<usize>,
}

pub fn calls(func: &Func) -> impl Iterator<Item = (&str, bool)> {
    func.instrs.iter().filter_map(|p| call(&p.instr))
}

mod domain;
pub(crate) use domain::{
    AbstractState, RelativeAddress, analyze, analyze_detailed, analyze_with_edges,
};

pub(crate) fn analyze_rv64(func: &Func, start: State) -> Vec<Option<State>> {
    analyze(&MachineFunc::from_rv64(func), start)
}

pub(crate) fn analyze_detailed_rv64(func: &Func, start: State) -> Vec<Option<AbstractState>> {
    analyze_detailed(&MachineFunc::from_rv64(func), start)
}

pub(crate) fn analyze_with_edges_rv64(
    func: &Func,
    start: State,
    unreachable: &crate::chc::Edges,
) -> Vec<Option<AbstractState>> {
    analyze_with_edges(&MachineFunc::from_rv64(func), start, unreachable)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn affine_join_accepts_distinct_steps_and_rejects_non_collinear_values() {
        let isa = IsaSpec::for_target(Target::Riscv64);
        let (a, b) = (Reg(10), Reg(11));
        let (p, n) = (Lin::var(Var(0)), Lin::var(Var(1)));
        let mut states: Vec<_> = [0, 7, 12]
            .into_iter()
            .map(|i| State {
                regs: BTreeMap::from([
                    (a, p.add_const(6 * i).unwrap()),
                    (b, n.add_const(-4 * i).unwrap()),
                ]),
                ..State::default()
            })
            .collect();
        let refs: Vec<_> = states.iter().collect();
        let join = affine_join_for(&refs, a, b, isa).unwrap();
        assert_eq!(join.steps, [6, -4]);
        assert_eq!((join.min, join.max), (0, 12));

        states[2].regs.insert(b, n.add_const(-47).unwrap());
        let refs: Vec<_> = states.iter().collect();
        assert!(affine_join_for(&refs, a, b, isa).is_none());
    }
}
