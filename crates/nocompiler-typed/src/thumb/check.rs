//! Lower the acyclic Thumb leaf profile and check it with the shared point walker.

use super::parse::{AddrMode, Func, Instr};
use crate::cfg::{Step, check_points};
use crate::diagnostic::{CheckError, Rule};
use crate::formula::Formula;
use crate::isa::Reg;
use crate::lin::{Lin, Names, Var};
use crate::point::{Point, check_facts, check_values};
use crate::presburger::{self, QueryPolicy};
use crate::program::changed_preserved;
use crate::sig::{CapKind, Sig};
use crate::syntax::Mode;
use crate::target::Target;
use crate::transfer::{Access, AccessProof, AddSub, CapabilityValidity, Indexing, Operand, capability_facts, equal_modulo};
use std::collections::BTreeMap;

const WORD: i128 = 1 << 32;
const SP: u8 = 13;
const LR: u8 = 14;
const PC: u8 = 15;
const KEPT: [u8; 10] = [LR, 4, 5, 6, 7, 8, 9, 10, 11, SP];

pub(super) type Ty = Point<BTreeMap<u8, Lin>, Formula, (), (), ()>;

pub(super) struct Record {
    pub(super) kept: Vec<(u8, Var)>,
    pub(super) points: Vec<Option<Ty>>,
    pub(super) fresh: usize,
}

fn congruence(a: &Lin, b: &Lin) -> Option<Formula> {
    Some(Formula::Dvd(WORD, a.sub(b)?))
}

fn entails(state: &Ty, base: &[Formula], goal: &Formula) -> bool {
    presburger::query(QueryPolicy::ExactFacts(&state.facts), goal, || {
        state.facts.iter().chain(base).cloned().collect()
    }).0
}

fn equivalent(state: &Ty, base: &[Formula], a: &Lin, b: &Lin) -> bool {
    equal_modulo(a, b, WORD, |goal| entails(state, base, goal))
}

fn memory_address(state: &Ty, mode: &AddrMode) -> Option<Lin> {
    let (base, offset) = match *mode {
        AddrMode::Offset { rn, imm } => (rn, Lin::konst(imm as i128)),
        AddrMode::RegOffset { rn, rm, shift } if shift < 32 => {
            (rn, state.regs.get(&rm)?.scale(1i128 << shift)?)
        }
        _ => return None,
    };
    let (address, _) = crate::transfer::address(
        state.regs.get(&base)?.clone(), &offset, Indexing::Offset, || Err(())
    ).ok()?;
    Some(address)
}

fn memory_allowed(
    state: &Ty, base: &[Formula], sig: &Sig, address: &Lin, width: u8, align: u8, write: bool,
) -> bool {
    let access = Access { address, width: width as i128 };
    (align <= 1 || entails(state, base, &Formula::Dvd(align as i128, address.clone())))
        && sig.borrow.iter().any(|clause| {
            let CapKind::Bytes { base: start, len, mode, .. } = &clause.kind else { return false };
            (!write || *mode == Mode::Rw) && access.covered(
                (start, len), &clause.guard, AccessProof::BoundsThenGuard,
                |_, goal| entails(state, base, goal),
            ).unwrap_or(false)
        })
}

fn effect(instr: &Instr) -> Option<(u8, AddSub<u8>)> {
    use Operand::{Immediate, Register, ScaledRegister};
    let (rd, lhs, rhs, subtract) = match *instr {
        Instr::MovImm { rd, imm, .. } => (rd, Immediate(0), Immediate((imm as i128).rem_euclid(WORD)), false),
        Instr::Movw { rd, imm } => (rd, Immediate(0), Immediate(imm as i128), false),
        Instr::MovReg { rd, rm, .. } if rm < PC => (rd, Register(rm), Immediate(0), false),
        Instr::AddImm { rd, rn, imm, .. } | Instr::SubImm { rd, rn, imm, .. } if rn < PC => (
            rd, Register(rn), Immediate((imm as i128).rem_euclid(WORD)), matches!(instr, Instr::SubImm { .. }),
        ),
        Instr::AddReg { rd, rn, rm, ref shift, .. } | Instr::SubReg { rd, rn, rm, ref shift, .. } if rn < PC && rm < PC => {
            let rhs = match shift {
                None => Register(rm),
                Some((super::parse::ShiftKind::Lsl, amount)) if *amount < 32 => ScaledRegister(rm, 1i128 << amount),
                _ => return None,
            };
            (rd, Register(rn), rhs, matches!(instr, Instr::SubReg { .. }))
        }
        _ => return None,
    };
    (rd < SP || rd == LR).then_some((rd, AddSub { lhs, rhs, subtract }))
}

pub(super) fn function(func: &Func, sig: &Sig, names: &mut Names) -> Result<Record, CheckError> {
    let error = |rule, line, message: &str| CheckError::new(rule, line, message);
    let unsupported = || error(Rule::Profile, sig.line, "signature outside the Thumb leaf profile");
    if sig.partial || sig.syscall || sig.frame.is_some() || !sig.take.is_empty()
        || !sig.give.is_empty() || sig.borrow.iter().any(|clause| {
            clause.guard != Formula::True || !clause.exit_fields().is_empty()
                || !matches!(&clause.kind, CapKind::Bytes { heap: false, fields, u8s, .. }
                    if fields.is_empty() && u8s.is_empty())
        }) || sig.ins.iter().chain(&sig.outs).any(|(reg, _)| reg.0 >= PC)
    {
        return Err(unsupported());
    }
    let count = func.instrs.len();
    if count == 0 {
        return Err(error(Rule::Cfg, func.line, "empty Thumb function"));
    }

    let kept: Vec<_> = KEPT.into_iter().map(|r| (r, names.fresh(Target::Thumb.reg_name(Reg(r))))).collect();
    let mut entry = Ty {
        regs: kept.iter().map(|&(r, v)| (r, Lin::var(v))).collect(),
        facts: sig.pre.clone(),
        ..Default::default()
    };
    for (r, value) in &sig.ins {
        if let Some(existing) = entry.regs.get(&r.0) {
            entry.facts.push(congruence(existing, value).ok_or_else(|| {
                error(Rule::Syntax, sig.line, "overflow in an entry binding")
            })?);
        } else {
            entry.regs.insert(r.0, value.clone());
        }
    }
    let base: Vec<_> = sig.borrow.iter().map(|clause| {
        capability_facts(&clause.guard, &clause.kind, CapabilityValidity::RangeBounds, WORD)
            .ok_or_else(|| error(Rule::Sig, sig.line, "overflow in capability bounds"))
    }).collect::<Result<_, _>>()?;
    let mut points = vec![None; count];
    check_points(
        names,
        0..count,
        count,
        entry,
        |names, index, incoming| {
            let state = match incoming.as_slice() {
                [] => None,
                [state] => Some(state.clone()),
                [first, peers @ ..] => Some(Ty {
                    regs: crate::point::join_sparse_registers(
                        &first.regs, peers.iter().map(|p| &p.regs), |_| names.fresh("x"),
                    ),
                    facts: crate::point::intersect_facts(
                        &first.facts, peers.iter().map(|p| p.facts.as_slice()), |fact| fact,
                    ),
                    ..Default::default()
                }),
            };
            points[index] = state.clone();
            Ok(state)
        },
        |names, index, mut state| {
            let p = &func.instrs[index];
            let target_index = |label: &str| func.labels.get(label).copied()
                .filter(|&target| target > index && target < count)
                .ok_or_else(|| error(Rule::Cfg, p.line, "expected a forward branch within the function"));
            match &p.instr {
                Instr::Bx { rm: LR, cond: None } => return Ok(Step::Return(state)),
                Instr::B { target } => return Ok(Step::Edges(vec![(target_index(target)?, state)])),
                Instr::Cbz { nz, rn, target } => {
                    let target = target_index(target)?;
                    let guards = state.regs.get(rn).map(|value| {
                        let bounded = Formula::unsigned_bounds(value, WORD)
                            .is_some_and(|bounds| bounds.iter().all(|goal| entails(&state, &base, goal)));
                        let zero = if bounded { Formula::Eq(value.clone()) } else {
                            Formula::Dvd(WORD, value.clone())
                        };
                        crate::transfer::branch_guards(zero, !nz)
                    });
                    let (yes, no) = guards.map_or((None, None), |(yes, no)| (Some(yes), Some(no)));
                    let edges = crate::transfer::branch(
                        &state, [(target, yes), (index + 1, no)], &[],
                        |point, facts| {
                            let mut point = point.clone();
                            point.facts.splice(0..0, facts);
                            Some(point)
                        },
                    );
                    return Ok(Step::Edges(edges));
                }
                Instr::Nop => {}
                Instr::Load { rt, width, align, signed, mode } => {
                    let address = memory_address(&state, mode).ok_or_else(|| {
                        error(Rule::Profile, p.line, "unsupported or unknown Thumb load address")
                    })?;
                    if *rt >= SP || !memory_allowed(&state, &base, sig, &address, *width, *align, false) {
                        return Err(error(Rule::MemBounds, p.line, "load is not covered by an aligned byte capability"));
                    }
                    let value = Lin::var(names.fresh("x"));
                    let extension = if *signed { crate::transfer::LoadExtension::Word }
                        else { crate::transfer::LoadExtension::Zero };
                    let (_, bound) = crate::transfer::load_limits(4, *width as i128, extension);
                    state.facts.splice(0..0, Formula::unsigned_bounds(&value, bound).unwrap());
                    state.regs.insert(*rt, value);
                }
                Instr::Store { rt, width, align, mode } => {
                    let address = memory_address(&state, mode).ok_or_else(|| {
                        error(Rule::Profile, p.line, "unsupported or unknown Thumb store address")
                    })?;
                    if !state.regs.contains_key(rt) || !memory_allowed(&state, &base, sig, &address, *width, *align, true) {
                        return Err(error(Rule::MemWrite, p.line, "store is not covered by an aligned writable byte capability"));
                    }
                }
                instr => {
                    let (dest, lowered) = effect(instr).ok_or_else(|| error(
                        Rule::Profile, p.line, "instruction outside the Thumb leaf profile",
                    ))?;
                    let result = lowered.evaluate(|r| state.regs.get(&r).cloned())
                        .map_err(|_| error(Rule::Syntax, p.line, "overflow in an index expression"))?
                        .ok_or_else(|| error(Rule::Profile, p.line, "register operand has no known value"))?;
                    state.regs.insert(dest, result.value);
                }
            }
            Ok(Step::Edges(vec![(index + 1, state)]))
        },
        |_, index, state| {
            let line = func.instrs[index].line;
            if let Some((reg, _)) = changed_preserved(
                kept.iter().copied(), |r| state.regs.get(&r), |a, b| equivalent(&state, &base, a, b),
            ) {
                return Err(CheckError::new(Rule::RetPreserved, line, format!(
                    "{} does not hold its entry value", Target::Thumb.reg_name(Reg(reg)),
                )));
            }
            let mut output = BTreeMap::new();
            for (r, expected) in &sig.outs {
                if let Some(v) = expected.as_var().filter(|v| sig.out_vars.contains(v))
                    && let Some(actual) = state.regs.get(&r.0)
                {
                    output.entry(v).or_insert_with(|| actual.clone());
                }
            }
            let registers = sig.outs.iter().map(|(r, want)| (r.0, state.regs.get(&r.0), want));
            check_values(registers, &output, |_, have, want| equivalent(&state, &base, have, want))
                .map_err(|_| error(Rule::RetOut, line, "return register does not satisfy its output binding"))?;
            check_facts(&sig.post, &output, |goal| entails(&state, &base, goal))
                .map_err(|_| error(Rule::RetOut, line, "return postcondition does not follow"))
        },
        |_, index| error(Rule::Cfg, func.instrs[index].line, "control falls off the end of the function"),
        |_, _, _| false,
        |_, _, _, _| unreachable!("the leaf profile only lowers forward branches"),
    )?;
    Ok(Record { kept, points, fresh: names.len() })
}
