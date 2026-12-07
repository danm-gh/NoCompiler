//! ISA-generic abstract domains and worklist solver over the normalized `MachineFunc` CFG.
use super::{State, merge, word_key};
use crate::{
    machine::{
        BitRegOp, CmpRhs, CmpUpdate, CondOp, FLAG_LHS, FLAG_RHS, IsaSpec, MachineFunc, MachineOp,
        MachinePoint,
    },
    target::Target,
};
use nocompiler_typed::{
    isa::Reg,
    lin::{Lin, Var},
};
use std::collections::{BTreeMap, BTreeSet, VecDeque};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Interval {
    lo: u64,
    hi: u64,
}

impl Interval {
    fn top(word_max: u64) -> Self {
        Self {
            lo: 0,
            hi: word_max,
        }
    }

    fn negative(self, word_bits: u32) -> Option<bool> {
        let (lower, upper) = if word_bits == 32 {
            (
                (self.lo as i32).is_negative(),
                (self.hi as i32).is_negative(),
            )
        } else {
            (
                (self.lo as i64).is_negative(),
                (self.hi as i64).is_negative(),
            )
        };
        (lower == upper).then_some(lower)
    }

    fn shifted(self, offset: i64, word_max: u64) -> Option<Self> {
        let lo = self.lo.checked_add_signed(offset)?;
        let hi = self.hi.checked_add_signed(offset)?;
        (hi <= word_max).then_some(Self { lo, hi })
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct UnsignedDomain(BTreeMap<Reg, Interval>);

/// Sparse upper bounds on differences of unsigned register representatives.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct DifferenceBounds(BTreeMap<(Reg, Reg), i128>);

impl DifferenceBounds {
    /// Assign an affine copy when unsigned arithmetic is known to stay
    /// in range. Translate both directions of the source's pair bounds.
    fn assign_offset(&mut self, dst: Reg, src: Reg, offset: i64, word_max: u64) {
        let offset = i128::from(offset);
        let mut translated = Vec::new();
        for (&(a, b), &bound) in &self.0 {
            if a == src && b != dst {
                translated.push(((dst, b), bound + offset));
            }
            if b == src && a != dst {
                translated.push(((a, dst), bound - offset));
            }
        }
        self.forget(dst);
        if dst != src {
            translated.extend([((dst, src), offset), ((src, dst), -offset)]);
        }
        let limit = i128::from(word_max);
        self.0.extend(
            translated
                .into_iter()
                .filter(|&(_, bound)| (-limit..limit).contains(&bound)),
        );
    }

    fn forget(&mut self, reg: Reg) {
        self.0.retain(|&(a, b), _| a != reg && b != reg);
    }

    /// Add a constraint and propagate paths through the new edge.
    fn refine(&mut self, low: Reg, high: Reg, bound: i128, word_max: u64) -> bool {
        if low == high {
            return bound >= 0;
        }
        if self
            .0
            .get(&(low, high))
            .is_some_and(|&prior| prior <= bound)
        {
            return true;
        }
        if self
            .0
            .get(&(high, low))
            .is_some_and(|&reverse| reverse + bound < 0)
        {
            return false;
        }
        let mut left = vec![(low, 0)];
        let mut right = vec![(high, 0)];
        for (&(a, b), &delta) in &self.0 {
            if b == low {
                left.push((a, delta));
            }
            if a == high {
                right.push((b, delta));
            }
        }
        let limit = i128::from(word_max);
        for (a, prefix) in left {
            for &(b, suffix) in &right {
                if a != b {
                    let through = prefix + bound + suffix;
                    if through < -limit {
                        return false;
                    }
                    self.0
                        .entry((a, b))
                        .and_modify(|prior| *prior = (*prior).min(through))
                        .or_insert(through);
                }
            }
        }
        true
    }
}

/// A congruence modulo a power of two, represented by known low bits.
#[derive(Clone, Copy, Default, PartialEq, Eq)]
struct LowBits {
    count: u32,
    value: u64,
}

impl LowBits {
    fn mask(count: u32) -> u64 {
        u64::MAX.checked_shr(64 - count).unwrap_or(0)
    }

    fn new(count: u32, value: u64) -> Self {
        Self {
            count,
            value: value & Self::mask(count),
        }
    }

    fn constant(value: u64) -> Self {
        Self { count: 64, value }
    }

    fn join(self, other: Self) -> Self {
        let common = (self.value ^ other.value).trailing_zeros();
        Self::new(self.count.min(other.count).min(common), self.value)
    }

    fn add(self, other: Self) -> Self {
        Self::new(
            self.count.min(other.count),
            self.value.wrapping_add(other.value),
        )
    }

    fn negate(self) -> Self {
        Self::new(self.count, self.value.wrapping_neg())
    }
}

/// Bounds on the offset of an address relative to one symbolic input.
/// Hardware addition remains modulo 2^word_bits. The checker separately establishes
/// that the resulting access is valid inside the proposed region.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) struct RelativeAddress {
    pub(crate) base: Var,
    pub(crate) lo: i128,
    pub(crate) hi: i128,
    low_bits: LowBits,
}

impl RelativeAddress {
    pub(crate) fn aligned(self, alignment: i128) -> bool {
        let Ok(alignment) = u64::try_from(alignment) else {
            return false;
        };
        alignment.is_power_of_two()
            && self.low_bits.count >= alignment.trailing_zeros()
            && self.low_bits.value % alignment == 0
    }

    fn offset(self, lo: i128, hi: i128, bits: LowBits) -> Option<Self> {
        Some(Self {
            base: self.base,
            lo: self.lo.checked_add(lo)?,
            hi: self.hi.checked_add(hi)?,
            low_bits: self.low_bits.add(bits),
        })
    }
}

#[derive(Clone, PartialEq, Eq)]
pub(crate) struct AbstractState {
    pub(crate) exact: State,
    isa: IsaSpec,
    unsigned: UnsignedDomain,
    differences: DifferenceBounds,
    value_differences: BTreeMap<(Var, Var), i128>,
    nonzero_implies_less: BTreeMap<Reg, BTreeSet<(Var, Var)>>,
    addresses: BTreeMap<Reg, RelativeAddress>,
    low_bits: BTreeMap<Reg, LowBits>,
}

fn tracked_regs(isa: IsaSpec) -> Vec<Reg> {
    let mut regs: Vec<Reg> = isa.arch_regs().collect();
    if isa.target != Target::Riscv64 {
        regs.push(FLAG_LHS);
        regs.push(FLAG_RHS);
    }
    regs
}

impl AbstractState {
    pub(crate) fn value_difference(&self, left: Var, right: Var) -> Option<i128> {
        self.value_differences.get(&(left, right)).copied()
    }

    pub(crate) fn unsigned_max(&self, reg: Reg) -> u64 {
        self.interval(reg).hi
    }

    pub(crate) fn relative_address(&self, reg: Reg, offset: i64) -> Option<RelativeAddress> {
        let address = self
            .exact
            .reg_for(reg, self.isa)
            .and_then(word_key)
            .map(|(base, delta)| RelativeAddress {
                base,
                lo: delta,
                hi: delta,
                low_bits: LowBits::constant(delta as u64),
            })
            .or_else(|| self.addresses.get(&reg).copied())?;
        address.offset(
            offset.into(),
            offset.into(),
            LowBits::constant(offset as u64),
        )
    }

    fn interval(&self, reg: Reg) -> Interval {
        if let Some(value) = self.exact.reg_for(reg, self.isa).and_then(|e| e.as_const()) {
            let masked = (value as u64) & self.isa.word_max;
            return Interval {
                lo: masked,
                hi: masked,
            };
        }
        self.unsigned
            .0
            .get(&reg)
            .copied()
            .unwrap_or_else(|| Interval::top(self.isa.word_max))
    }

    fn known_bits(&self, reg: Reg) -> LowBits {
        let range = self.interval(reg);
        if range.lo == range.hi {
            LowBits::constant(range.lo)
        } else {
            self.low_bits.get(&reg).copied().unwrap_or_default()
        }
    }

    fn transfer_bits(&self, op: &MachineOp) -> LowBits {
        let bits_cap = self.isa.word_bits;
        match *op {
            MachineOp::AddImm { rs1, imm, .. } => {
                self.known_bits(rs1).add(LowBits::constant(imm as u64))
            }
            MachineOp::AndImm { rs1, imm, .. } => {
                let bits = self.known_bits(rs1);
                let mask = imm as u64;
                LowBits::new(
                    (LowBits::mask(bits.count) | !mask).trailing_ones(),
                    bits.value & mask,
                )
            }
            MachineOp::ShlImm { rs1, sh, .. } => {
                let bits = self.known_bits(rs1);
                LowBits::new(
                    (bits.count + u32::from(sh)).min(bits_cap),
                    bits.value.wrapping_shl(u32::from(sh)),
                )
            }
            MachineOp::AddReg { rs1, rs2, sub, .. } => {
                let rhs = self.known_bits(rs2);
                let rhs = if sub { rhs.negate() } else { rhs };
                self.known_bits(rs1).add(rhs)
            }
            MachineOp::AddShl {
                rs1, rs2, shl, sub, ..
            } => {
                let bits = self.known_bits(rs2);
                let shifted = LowBits::new(
                    (bits.count + u32::from(shl)).min(bits_cap),
                    bits.value.wrapping_shl(u32::from(shl)),
                );
                let rhs = if sub { shifted.negate() } else { shifted };
                self.known_bits(rs1).add(rhs)
            }
            MachineOp::Const { imm, .. } => LowBits::constant((imm as u64) & self.isa.word_max),
            _ => LowBits::default(),
        }
    }

    fn constrain(&mut self, reg: Reg, interval: Interval) {
        if self.isa.is_zero(reg) {
            return;
        }
        if interval == Interval::top(self.isa.word_max) {
            self.unsigned.0.remove(&reg);
        } else {
            self.unsigned.0.insert(reg, interval);
        }
        if interval.lo == interval.hi {
            self.exact
                .regs
                .insert(reg, Lin::konst(i128::from(interval.lo)));
        }
    }

    fn clear_reg(&mut self, reg: Reg) {
        self.unsigned.0.remove(&reg);
        self.addresses.remove(&reg);
        self.nonzero_implies_less.remove(&reg);
        self.low_bits.remove(&reg);
        self.differences.forget(reg);
    }

    fn copy_cmp_operand(&mut self, dst: Reg, src: CmpRhs) {
        let word_max = self.isa.word_max;
        match src {
            CmpRhs::Reg(reg) => {
                let interval = self.interval(reg);
                let bits = self.known_bits(reg);
                let addr = self.relative_address(reg, 0);
                let imp = self.nonzero_implies_less.get(&reg).cloned();
                self.differences.assign_offset(dst, reg, 0, word_max);
                if let Some(imp) = imp {
                    self.nonzero_implies_less.insert(dst, imp);
                } else {
                    self.nonzero_implies_less.remove(&dst);
                }
                if bits.count > 0 {
                    self.low_bits.insert(dst, bits);
                } else {
                    self.low_bits.remove(&dst);
                }
                if let Some(addr) = addr {
                    self.addresses.insert(dst, addr);
                } else {
                    self.addresses.remove(&dst);
                }
                self.constrain(dst, interval);
            }
            CmpRhs::Imm(imm) => {
                let val = (imm as u64) & word_max;
                self.differences.forget(dst);
                self.nonzero_implies_less.remove(&dst);
                self.addresses.remove(&dst);
                self.low_bits.insert(dst, LowBits::constant(val));
                self.constrain(dst, Interval { lo: val, hi: val });
            }
        }
    }

    fn apply_writeback(&mut self, base: Reg, delta: i64) {
        let word_max = self.isa.word_max;
        let bounds = self.interval(base).shifted(delta, word_max);
        let bits = self.known_bits(base).add(LowBits::constant(delta as u64));
        let relative = self.relative_address(base, delta);
        self.nonzero_implies_less.remove(&base);
        if bounds.is_some_and(|range| range.lo != range.hi) {
            self.differences.assign_offset(base, base, delta, word_max);
        } else {
            self.differences.forget(base);
        }
        if bits.count > 0 {
            self.low_bits.insert(base, bits);
        } else {
            self.low_bits.remove(&base);
        }
        if let Some(relative) = relative {
            self.addresses.insert(base, relative);
        } else {
            self.addresses.remove(&base);
        }
        if let Some(bounds) = bounds {
            self.constrain(base, bounds);
        } else {
            self.unsigned.0.remove(&base);
        }
    }

    fn step_point(&mut self, point: &MachinePoint) {
        let word_max = self.isa.word_max;
        // Snapshot pre-step comparison operands into virtual flag registers BEFORE `op` can overwrite them.
        if let Some(CmpUpdate::Sub { lhs, rhs }) = point.cmp {
            self.copy_cmp_operand(FLAG_LHS, CmpRhs::Reg(lhs));
            self.copy_cmp_operand(FLAG_RHS, rhs);
        }

        let op = &point.op;
        let binary_add_sub = |sub: bool, a: Interval, b: Interval| {
            let (lo, hi) = if sub {
                (a.lo.checked_sub(b.hi)?, a.hi.checked_sub(b.lo)?)
            } else {
                let lo = a.lo.checked_add(b.lo)?;
                let hi = a.hi.checked_add(b.hi)?;
                if hi > word_max {
                    return None;
                }
                (lo, hi)
            };
            Some(Interval { lo, hi })
        };
        let bounds = match *op {
            MachineOp::AddReg { rs1, rs2, sub, .. } => {
                binary_add_sub(sub, self.interval(rs1), self.interval(rs2))
            }
            MachineOp::BitwiseReg {
                op: BitRegOp::And,
                rs1,
                rs2,
                ..
            } => {
                let (a, b) = (self.interval(rs1), self.interval(rs2));
                Some(Interval {
                    lo: 0,
                    hi: a.hi.min(b.hi),
                })
            }
            MachineOp::ShrImm {
                rs1,
                sh,
                signed: false,
                ..
            } => {
                let range = self.interval(rs1);
                Some(Interval {
                    lo: range.lo >> sh,
                    hi: range.hi >> sh,
                })
            }
            MachineOp::ShlImm { rs1, sh, .. } => {
                let range = self.interval(rs1);
                (range.hi <= word_max >> sh).then(|| Interval {
                    lo: range.lo << sh,
                    hi: range.hi << sh,
                })
            }
            MachineOp::Load {
                width,
                unsigned: true,
                ..
            } if width * 8 < 64 => Some(Interval {
                lo: 0,
                hi: (1u64 << (8 * width)) - 1,
            }),
            MachineOp::AddImm { rs1, imm, .. } => self.interval(rs1).shifted(imm, word_max),
            MachineOp::AndImm { imm, .. } if imm >= 0 => Some(Interval {
                lo: 0,
                hi: (imm as u64).min(word_max),
            }),
            MachineOp::SetLess { .. } => Some(Interval { lo: 0, hi: 1 }),
            _ => None,
        };
        let bits = self.transfer_bits(op);
        let top = Interval::top(word_max);
        let relative = match *op {
            MachineOp::AddImm { rs1, imm, .. } => self.relative_address(rs1, imm),
            MachineOp::AddReg { rs1, rs2, sub, .. } => {
                let shifted = |pointer, scalar, subtract| {
                    let relative = self.relative_address(pointer, 0)?;
                    let range = self.interval(scalar);
                    if range == top {
                        return None;
                    }
                    let (lo, hi) = (i128::from(range.lo), i128::from(range.hi));
                    let (lo, hi) = if subtract { (-hi, -lo) } else { (lo, hi) };
                    let bits = self.known_bits(scalar);
                    relative.offset(lo, hi, if subtract { bits.negate() } else { bits })
                };
                if sub {
                    shifted(rs1, rs2, true)
                } else {
                    shifted(rs1, rs2, false).or_else(|| shifted(rs2, rs1, false))
                }
            }
            MachineOp::AddShl {
                rs1, rs2, shl, sub, ..
            } => {
                let relative = self.relative_address(rs1, 0);
                let range = self.interval(rs2);
                relative.and_then(|rel| {
                    if range == top || range.hi > word_max >> shl {
                        return None;
                    }
                    let (lo, hi) = (i128::from(range.lo << shl), i128::from(range.hi << shl));
                    let (lo, hi) = if sub { (-hi, -lo) } else { (lo, hi) };
                    let b = self.known_bits(rs2);
                    let shifted_bits = LowBits::new(
                        (b.count + u32::from(shl)).min(self.isa.word_bits),
                        b.value.wrapping_shl(u32::from(shl)),
                    );
                    rel.offset(
                        lo,
                        hi,
                        if sub {
                            shifted_bits.negate()
                        } else {
                            shifted_bits
                        },
                    )
                })
            }
            _ => None,
        };
        let implications = match *op {
            MachineOp::SetLess {
                rs1,
                rhs: CmpRhs::Reg(rs2),
                signed: false,
                ..
            } => self
                .exact
                .reg_for(rs1, self.isa)
                .and_then(|e| e.as_var())
                .zip(self.exact.reg_for(rs2, self.isa).and_then(|e| e.as_var()))
                .into_iter()
                .collect(),
            MachineOp::BitwiseReg {
                op: BitRegOp::And,
                rs1,
                rs2,
                ..
            } => [rs1, rs2]
                .iter()
                .filter_map(|reg| self.nonzero_implies_less.get(reg))
                .flatten()
                .copied()
                .collect(),
            MachineOp::AddImm { rs1, imm: 0, .. } => self
                .nonzero_implies_less
                .get(&rs1)
                .cloned()
                .unwrap_or_default(),
            _ => BTreeSet::new(),
        };

        // Handle writeback on Load/Store/Clobber before updating exact state so interval uses pre-step base.
        let writeback = match *op {
            MachineOp::Load {
                base,
                writeback: Some(delta),
                ..
            }
            | MachineOp::Store {
                base,
                writeback: Some(delta),
                ..
            } => Some((base, delta)),
            MachineOp::Clobber { writeback, .. } => writeback,
            _ => None,
        };

        self.exact.step_point(point, self.isa, None);

        if op.is_call() {
            let isa = self.isa;
            self.unsigned.0.retain(|r, _| isa.is_preserved(*r));
            self.addresses.retain(|r, _| isa.is_preserved(*r));
            self.nonzero_implies_less
                .retain(|r, _| isa.is_preserved(*r));
            self.low_bits.retain(|r, _| isa.is_preserved(*r));
            self.differences.0.retain(|&(a, b), _| {
                (isa.is_zero(a) || isa.is_preserved(a)) && (isa.is_zero(b) || isa.is_preserved(b))
            });
        } else if let MachineOp::Clobber { clobbers, .. } = op {
            for &r in clobbers {
                if !self.isa.is_zero(r) {
                    self.clear_reg(r);
                }
            }
        } else if let Some(rd) = op.rd()
            && !self.isa.is_zero(rd)
        {
            if implications.is_empty() {
                self.nonzero_implies_less.remove(&rd);
            } else {
                self.nonzero_implies_less.insert(rd, implications);
            }
            if let MachineOp::AddImm { rs1, imm, .. } = *op
                && bounds.is_some_and(|range| range.lo != range.hi)
            {
                self.differences.assign_offset(rd, rs1, imm, word_max);
            } else {
                self.differences.forget(rd);
            }
            if bits.count > 0 {
                self.low_bits.insert(rd, bits);
            } else {
                self.low_bits.remove(&rd);
            }
            if let Some(relative) = relative {
                self.addresses.insert(rd, relative);
            } else {
                self.addresses.remove(&rd);
            }
            // Transfer replaces the old range. Exact affine facts, when available,
            // still take precedence over intervals.
            if let Some(bounds) = bounds {
                self.constrain(rd, bounds);
            } else {
                self.unsigned.0.remove(&rd);
            }
        }
        if let Some((base, delta)) = writeback
            && !self.isa.is_zero(base)
        {
            self.apply_writeback(base, delta);
        }
        if matches!(point.cmp, Some(CmpUpdate::Clear)) {
            self.clear_reg(FLAG_LHS);
            self.clear_reg(FLAG_RHS);
        }
    }

    fn edge(&mut self, op: &MachineOp, index: usize, successor: usize) -> bool {
        let word_max = self.isa.word_max;
        if let MachineOp::Branch {
            op,
            rs1,
            rs2,
            target,
        } = *op
            && target != index + 1
        {
            let taken = successor == target;
            let a = self.interval(rs1);
            let b = self.interval(rs2);
            if matches!(op, CondOp::Eq | CondOp::Ne) {
                if taken == (op == CondOp::Eq) {
                    let common = Interval {
                        lo: a.lo.max(b.lo),
                        hi: a.hi.min(b.hi),
                    };
                    if common.lo > common.hi
                        || !self.differences.refine(rs1, rs2, 0, word_max)
                        || !self.differences.refine(rs2, rs1, 0, word_max)
                    {
                        return false;
                    }
                    self.constrain(rs1, common);
                    self.constrain(rs2, common);
                    return self.reduce_intervals();
                }
                if let Some(reg) = match (self.isa.is_zero(rs1), self.isa.is_zero(rs2)) {
                    (true, false) => Some(rs2),
                    (false, true) => Some(rs1),
                    _ => None,
                } && let Some(facts) = self.nonzero_implies_less.get(&reg)
                {
                    for &pair in facts {
                        self.value_differences
                            .entry(pair)
                            .and_modify(|bound| *bound = (*bound).min(-1))
                            .or_insert(-1);
                    }
                }
                return rs1 != rs2 && !(a.lo == a.hi && a == b);
            }
            let op = match op {
                CondOp::Lt | CondOp::Ge => {
                    let (Some(left), Some(right)) = (
                        a.negative(self.isa.word_bits),
                        b.negative(self.isa.word_bits),
                    ) else {
                        return true;
                    };
                    if left != right {
                        return taken == (left == (op == CondOp::Lt));
                    }
                    if op == CondOp::Lt {
                        CondOp::Ltu
                    } else {
                        CondOp::Geu
                    }
                }
                _ => op,
            };
            let ordered = match (op, taken) {
                (CondOp::Ltu, true) | (CondOp::Geu, false) => Some((rs1, rs2, 1i128)),
                (CondOp::Ltu, false) | (CondOp::Geu, true) => Some((rs2, rs1, 0)),
                _ => None,
            };
            if let Some((low, high, gap)) = ordered {
                if let (Some(left), Some(right)) = (
                    self.exact.reg_for(low, self.isa).and_then(|e| e.as_var()),
                    self.exact.reg_for(high, self.isa).and_then(|e| e.as_var()),
                ) {
                    self.value_differences
                        .entry((left, right))
                        .and_modify(|bound| *bound = (*bound).min(-gap))
                        .or_insert(-gap);
                }
                return self.differences.refine(low, high, -gap, word_max)
                    && self.reduce_intervals();
            }
        }
        true
    }

    fn reduce_intervals(&mut self) -> bool {
        let facts: Vec<_> = self
            .differences
            .0
            .iter()
            .map(|(&pair, &bound)| (pair, bound))
            .collect();
        let rounds = tracked_regs(self.isa).len();
        for _ in 0..rounds {
            let mut changed = false;
            for &((low, high), bound) in &facts {
                let a = self.interval(low);
                let b = self.interval(high);
                let upper = i128::from(b.hi) + bound;
                let lower = i128::from(a.lo) - bound;
                if upper < i128::from(a.lo) || lower > i128::from(b.hi) {
                    return false;
                }
                if upper < i128::from(a.hi) {
                    self.constrain(
                        low,
                        Interval {
                            lo: a.lo,
                            hi: upper as u64,
                        },
                    );
                    changed = true;
                }
                if lower > i128::from(b.lo) {
                    self.constrain(
                        high,
                        Interval {
                            lo: lower as u64,
                            hi: b.hi,
                        },
                    );
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        true
    }

    fn narrow(&mut self, incoming: Self) {
        for reg in tracked_regs(self.isa) {
            let old = self.interval(reg);
            let new = incoming.interval(reg);
            let bounds = Interval {
                lo: old.lo.max(new.lo),
                hi: old.hi.min(new.hi),
            };
            if bounds.lo <= bounds.hi {
                self.constrain(reg, bounds);
            }
        }
        for (reg, value) in incoming.exact.regs {
            self.exact.regs.entry(reg).or_insert(value);
        }
        self.exact.words.extend(incoming.exact.words);
        for (reg, bits) in incoming.low_bits {
            let prior = self.low_bits.entry(reg).or_default();
            if bits.count > prior.count {
                *prior = bits;
            }
        }
        for (reg, address) in incoming.addresses {
            self.addresses.entry(reg).or_insert(address);
        }
        for (pair, bound) in incoming.value_differences {
            self.value_differences
                .entry(pair)
                .and_modify(|old| *old = (*old).min(bound))
                .or_insert(bound);
        }
        for (pair, bound) in incoming.differences.0 {
            self.differences
                .0
                .entry(pair)
                .and_modify(|old| *old = (*old).min(bound))
                .or_insert(bound);
        }
    }

    fn join(&self, incoming: &Self, widen: bool) -> Self {
        let isa = self.isa;
        let top = Interval::top(isa.word_max);
        let exact = merge([&self.exact, &incoming.exact].into_iter());
        let regs = tracked_regs(isa);
        let unsigned = UnsignedDomain(
            regs.iter()
                .copied()
                .filter(|&r| !isa.is_zero(r))
                .filter_map(|r| {
                    let a = self.interval(r);
                    let b = incoming.interval(r);
                    let bounds = Interval {
                        lo: if widen && b.lo < a.lo {
                            0
                        } else {
                            a.lo.min(b.lo)
                        },
                        hi: if widen && b.hi > a.hi {
                            isa.word_max
                        } else {
                            a.hi.max(b.hi)
                        },
                    };
                    (bounds != top).then_some((r, bounds))
                })
                .collect(),
        );
        let differences = DifferenceBounds(
            self.differences
                .0
                .iter()
                .filter_map(|(pair, a)| {
                    let b = incoming.differences.0.get(pair)?;
                    (!widen || b <= a).then_some((*pair, (*a).max(*b)))
                })
                .collect(),
        );
        let addresses = regs
            .iter()
            .copied()
            .filter_map(|reg| {
                let left = self.relative_address(reg, 0)?;
                let right = incoming.relative_address(reg, 0)?;
                if left.base != right.base || (widen && (right.lo < left.lo || right.hi > left.hi))
                {
                    return None;
                }
                Some((
                    reg,
                    RelativeAddress {
                        base: left.base,
                        lo: left.lo.min(right.lo),
                        hi: left.hi.max(right.hi),
                        low_bits: left.low_bits.join(right.low_bits),
                    },
                ))
            })
            .collect();
        Self {
            exact,
            isa,
            unsigned,
            differences,
            value_differences: self
                .value_differences
                .iter()
                .filter_map(|(pair, a)| {
                    let b = incoming.value_differences.get(pair)?;
                    Some((*pair, (*a).max(*b)))
                })
                .collect(),
            nonzero_implies_less: self
                .nonzero_implies_less
                .iter()
                .filter_map(|(reg, facts)| {
                    let common: BTreeSet<_> = facts
                        .intersection(incoming.nonzero_implies_less.get(reg)?)
                        .copied()
                        .collect();
                    (!common.is_empty()).then_some((*reg, common))
                })
                .collect(),
            addresses,
            low_bits: regs
                .iter()
                .copied()
                .filter(|&reg| !isa.is_zero(reg))
                .filter_map(|reg| {
                    let bits = self.known_bits(reg).join(incoming.known_bits(reg));
                    (bits.count > 0).then_some((reg, bits))
                })
                .collect(),
        }
    }
}

pub(crate) fn analyze(func: &MachineFunc, start: State) -> Vec<Option<State>> {
    analyze_detailed(func, start)
        .into_iter()
        .map(|entry| entry.map(|entry| entry.exact))
        .collect()
}

/// Forward interpretation of the full CFG. The returned states are pre-states.
/// Widen at the targets of reverse-postorder retreating edges, which cut every cycle.
pub(crate) fn analyze_detailed(func: &MachineFunc, start: State) -> Vec<Option<AbstractState>> {
    analyze_with_edges(func, start, &crate::chc::Edges::new())
}

pub(crate) fn analyze_with_edges(
    func: &MachineFunc,
    start: State,
    unreachable: &crate::chc::Edges,
) -> Vec<Option<AbstractState>> {
    let mut states = vec![None; func.points.len()];
    if states.is_empty() {
        return Vec::new();
    }
    let mut rank = vec![usize::MAX; states.len()];
    for (order, &node) in func.reverse_postorder.iter().enumerate() {
        rank[node] = order;
    }
    let mut widening_points = vec![false; states.len()];
    for &node in &func.reverse_postorder {
        for &next in &func.successors[node] {
            if rank[next] <= rank[node] {
                widening_points[next] = true;
            }
        }
    }
    let mut updates = vec![0u8; states.len()];
    let mut pending = VecDeque::from([0]);
    let mut queued = vec![false; states.len()];
    queued[0] = true;
    let initial = AbstractState {
        exact: start,
        isa: func.isa,
        unsigned: UnsignedDomain(BTreeMap::new()),
        differences: DifferenceBounds::default(),
        value_differences: BTreeMap::new(),
        nonzero_implies_less: BTreeMap::new(),
        addresses: BTreeMap::new(),
        low_bits: BTreeMap::new(),
    };
    states[0] = Some(initial.clone());
    let mut widened = false;
    while let Some(node) = pending.pop_front() {
        queued[node] = false;
        let point = &func.points[node];
        let mut state = states[node].as_ref().expect("queued CFG state").clone();
        state.step_point(point);
        for &next in &func.successors[node] {
            if unreachable.contains(&(node, next)) {
                continue;
            }
            let mut candidate = state.clone();
            if !candidate.edge(&point.op, node, next) {
                continue;
            }
            if let Some(old) = &states[next] {
                let widen = widening_points[next] && updates[next] >= 2;
                let joined = old.join(&candidate, widen);
                widened |= widen && joined != old.join(&candidate, false);
                candidate = joined;
                if *old == candidate {
                    continue;
                }
            }
            states[next] = Some(candidate);
            updates[next] = updates[next].saturating_add(1);
            if !queued[next] {
                queued[next] = true;
                pending.push_back(next);
            }
        }
    }
    if widened {
        // Every sweep recomputes incoming states from a snapshot that already
        // covers reachable executions. No state is strengthened using a single predecessor.
        for _ in 0..2 {
            let mut incoming = vec![None; states.len()];
            incoming[0] = Some(initial.clone());
            for &node in &func.reverse_postorder {
                let Some(mut state) = states[node].clone() else {
                    continue;
                };
                let point = &func.points[node];
                state.step_point(point);
                for &next in &func.successors[node] {
                    if unreachable.contains(&(node, next)) {
                        continue;
                    }
                    let mut edge = state.clone();
                    if edge.edge(&point.op, node, next) {
                        incoming[next] = Some(match &incoming[next] {
                            Some(previous) => previous.join(&edge, false),
                            None => edge,
                        });
                    }
                }
            }
            for (old, incoming) in states.iter_mut().zip(incoming) {
                if let (Some(old), Some(incoming)) = (old, incoming) {
                    old.narrow(incoming);
                }
            }
        }
    }
    states
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::machine::lower_rv64;
    use nocompiler_typed::isa::{BrOp, IOp, Instr, Target as RvTarget};

    fn state() -> AbstractState {
        AbstractState {
            exact: super::super::entry(),
            isa: IsaSpec::for_target(Target::Riscv64),
            unsigned: UnsignedDomain(BTreeMap::new()),
            differences: DifferenceBounds::default(),
            value_differences: BTreeMap::new(),
            nonzero_implies_less: BTreeMap::new(),
            addresses: BTreeMap::new(),
            low_bits: BTreeMap::new(),
        }
    }

    #[test]
    fn narrowing_recovers_a_bound_at_the_cycle_header() {
        let program = nocompiler_typed::asm::parse(
            r#"
.type scan, @function
scan:
    li a1, 0
    li a2, 1000
.Lloop:
    addi a1, a1, 1
    bltu a1, a2, .Lloop
    ret
.size scan, .-scan
"#,
        )
        .unwrap();
        let func = &program.funcs[0];
        let states = analyze_detailed(&MachineFunc::from_rv64(func), super::super::entry());
        assert_eq!(
            states[func.labels[".Lloop"]]
                .as_ref()
                .unwrap()
                .interval(Reg(11)),
            Interval { lo: 0, hi: 999 },
        );
    }

    #[test]
    fn unsigned_branch_bounds_propagate_through_intermediate_registers() {
        let mut state = state();
        let (a, b, c) = (Reg(10), Reg(11), Reg(12));
        state.constrain(c, Interval { lo: 2, hi: 2 });
        for (rs1, rs2) in [(a, b), (b, c)] {
            assert!(state.edge(
                &lower_rv64(&Instr::Branch {
                    op: BrOp::Bltu,
                    rs1,
                    rs2,
                    target: RvTarget::Local(2)
                }),
                0,
                2,
            ));
        }
        assert_eq!(state.interval(a), Interval { lo: 0, hi: 0 });
        assert_eq!(state.interval(b), Interval { lo: 1, hi: 1 });
    }

    #[test]
    fn join_retains_a_difference_implied_by_different_paths() {
        let mut left = state();
        let mut right = state();
        let (a, b, c, d) = (Reg(10), Reg(11), Reg(12), Reg(13));
        for (state, via) in [(&mut left, b), (&mut right, c)] {
            assert!(state.differences.refine(a, via, -1, u64::MAX));
            assert!(state.differences.refine(via, d, 0, u64::MAX));
        }
        let joined = left.join(&right, false);
        assert_eq!(joined.differences.0, BTreeMap::from([((a, d), -1)]));
    }

    #[test]
    fn nonwrapping_addition_translates_difference_bounds() {
        let mut state = state();
        let (a, b) = (Reg(10), Reg(11));
        state.constrain(a, Interval { lo: 0, hi: 100 });
        assert!(state.differences.refine(a, b, -3, u64::MAX));
        state.step_point(&MachinePoint {
            line: 0,
            op: lower_rv64(&Instr::IOp {
                op: IOp::Addi,
                rd: a,
                rs1: a,
                imm: 2,
            }),
            cmp: None,
        });
        assert_eq!(state.differences.0[&(a, b)], -1);
    }

    #[test]
    fn unsigned_addition_discards_interval_when_range_crosses_wraparound() {
        let mut state = state();
        let reg = Reg(10);
        state.constrain(
            reg,
            Interval {
                lo: u64::MAX - 1,
                hi: u64::MAX,
            },
        );
        state.step_point(&MachinePoint {
            line: 0,
            op: lower_rv64(&Instr::IOp {
                op: IOp::Addi,
                rd: reg,
                rs1: reg,
                imm: 1,
            }),
            cmp: None,
        });
        assert_eq!(state.interval(reg), Interval::top(u64::MAX));
    }
}
