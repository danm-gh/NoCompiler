//! ISA-independent transfer of lowered integer expressions.

use crate::formula::Formula;
use crate::lin::Lin;
use crate::sig::CapKind;
use crate::syntax::Mode;

pub(crate) enum Operand<R> {
    Register(R),
    ScaledRegister(R, i128),
    Immediate(i128),
}

impl<R> Operand<R> {
    pub(crate) fn read(self, register: &mut impl FnMut(R) -> Option<Lin>) -> Option<Lin> {
        match self {
            Self::Register(key) => register(key),
            Self::ScaledRegister(key, scale) => register(key)?.scale(scale),
            Self::Immediate(value) => Some(Lin::konst(value)),
        }
    }
}

/// A shared integer datapath operation. Register write policy, flags, and the
/// target's extension of narrow results are applied by the ISA.
pub(crate) struct AddSub<R> {
    pub(crate) lhs: Operand<R>,
    pub(crate) rhs: Operand<R>,
    pub(crate) subtract: bool,
}

pub(crate) struct Arithmetic {
    pub(crate) lhs: Lin,
    pub(crate) rhs: Lin,
    pub(crate) value: Lin,
}

#[derive(Debug)]
pub(crate) struct ArithmeticOverflow;

impl<R> AddSub<R> {
    pub(crate) fn evaluate(
        self,
        mut register: impl FnMut(R) -> Option<Lin>,
    ) -> Result<Option<Arithmetic>, ArithmeticOverflow> {
        let lhs = self.lhs.read(&mut register);
        let rhs = self.rhs.read(&mut register);
        let (Some(lhs), Some(rhs)) = (lhs, rhs) else {
            return Ok(None);
        };
        let value = if self.subtract {
            lhs.sub(&rhs)
        } else {
            lhs.add(&rhs)
        }
        .ok_or(ArithmeticOverflow)?;
        Ok(Some(Arithmetic { lhs, rhs, value }))
    }
}

/// Two outgoing Typed edges, in instruction order. The ISA supplies the
/// conditions and decides where facts enter its point and whether to prune.
pub(crate) fn branch<S>(
    source: &S,
    successors: [(usize, Option<Formula>); 2],
    requirements: &[Formula],
    mut assume: impl FnMut(&S, Vec<Formula>) -> Option<S>,
) -> Vec<(usize, S)> {
    successors
        .into_iter()
        .filter_map(|(target, guard)| {
            let mut facts = requirements.to_vec();
            facts.extend(guard);
            assume(source, facts).map(|point| (target, point))
        })
        .collect()
}

/// The lowered address and width of an access, in bytes.
pub(crate) struct Access<'a> {
    pub(crate) address: &'a Lin,
    pub(crate) width: i128,
}

/// Keep the profile's guard order and the shape of its arithmetic goals.
pub(crate) enum AccessProof {
    BoundsThenGuard,
    GuardThenBounds,
}

pub(crate) enum AccessRequirement {
    Bounds,
    Guard,
}

impl Access<'_> {
    pub(crate) fn covered(
        &self,
        (base, len): (&Lin, &Lin),
        guard: &Formula,
        policy: AccessProof,
        mut entails: impl FnMut(AccessRequirement, &Formula) -> bool,
    ) -> Option<bool> {
        use AccessRequirement::{Bounds, Guard};
        match policy {
            AccessProof::BoundsThenGuard => {
                let bounds = self.within(base, len)?;
                Some(entails(Bounds, &bounds) && (*guard == Formula::True || entails(Guard, guard)))
            }
            AccessProof::GuardThenBounds => {
                let [lo, hi] = self.bounds(base, len);
                Some(entails(Guard, guard) && entails(Bounds, &lo) && entails(Bounds, &hi))
            }
        }
    }

    /// Bounds as a single query, with checked linear arithmetic.
    fn within(&self, base: &Lin, len: &Lin) -> Option<Formula> {
        Some(Formula::and(vec![
            Formula::le(base, self.address)?,
            Formula::le(&self.address.add_const(self.width)?, &base.add(len)?)?,
        ]))
    }

    /// Bounds as two separate queries, matching Lean's default endpoint
    /// arithmetic for the AArch64 profile.
    fn bounds(&self, base: &Lin, len: &Lin) -> [Formula; 2] {
        let end = base.add(len).unwrap_or_default();
        let high = self.address.add_const(self.width).unwrap_or_default();
        [
            Formula::le(base, self.address).unwrap_or(Formula::False),
            Formula::le(&high, &end).unwrap_or(Formula::False),
        ]
    }
}

/// Two half-open byte ranges do not overlap.
pub(crate) fn ranges_apart(a: (&Lin, &Lin), b: (&Lin, &Lin)) -> Option<Formula> {
    Some(Formula::or(vec![
        Formula::le(a.1, b.0)?,
        Formula::le(b.1, a.0)?,
    ]))
}

/// Equal affine expressions need no solver call, even for modular equality.
pub(crate) fn equal_modulo(
    a: &Lin,
    b: &Lin,
    modulus: i128,
    mut entails: impl FnMut(&Formula) -> bool,
) -> bool {
    a == b || a.sub(b).is_some_and(|d| entails(&Formula::Dvd(modulus, d)))
}

pub(crate) enum CapabilityValidity {
    FieldBounds,
    RangeBounds,
}

/// A held byte capability supplies its validity constraints under its guard.
pub(crate) fn capability_facts(
    guard: &Formula,
    kind: &CapKind,
    policy: CapabilityValidity,
    word_limit: i128,
) -> Option<Formula> {
    let CapKind::Bytes {
        base, len, fields, ..
    } = kind
    else {
        return None;
    };
    let limit = Lin::konst(word_limit);
    let end_bound = match policy {
        CapabilityValidity::FieldBounds => Formula::le(&base.add(len)?, &limit)?,
        CapabilityValidity::RangeBounds => {
            Formula::le(&base.add(len).unwrap_or_default(), &limit).unwrap_or(Formula::False)
        }
    };
    let mut facts = vec![
        Formula::Ge(base.clone()),
        Formula::Ge(len.clone()),
        end_bound,
    ];
    if matches!(policy, CapabilityValidity::FieldBounds) {
        for offset in fields.keys() {
            facts.push(Formula::le(&Lin::konst(offset + 8), len)?);
            facts.push(Formula::Dvd(8, base.add_const(*offset)?));
        }
    }
    Some(guarded_fact(guard, Formula::and(facts)))
}

pub(crate) fn guarded_fact(guard: &Formula, fact: Formula) -> Formula {
    Formula::or(vec![Formula::negate(guard.clone()), fact])
}

/// Characterise the unsigned representative of a value modulo `modulus`.
pub(crate) fn unsigned_representative(
    value: &Lin,
    representative: &Lin,
    modulus: i128,
) -> Option<[Formula; 3]> {
    representative_facts(representative, modulus, false, value.sub(representative)?)
}

/// Bounds for a borrowed range within its source capability. The caller may
/// require the length's non-negativity as part of this same obligation.
pub(crate) fn loan_bounds(
    base: &Lin,
    len: &Lin,
    end: &Lin,
    held_base: &Lin,
    held_end: &Lin,
    nonnegative: bool,
) -> Option<Formula> {
    let mut facts = vec![Formula::le(held_base, base)?, Formula::le(end, held_end)?];
    if nonnegative {
        facts.push(Formula::Ge(len.clone()));
    }
    Some(Formula::and(facts))
}

/// Word range and congruence facts, ordered lower bound, upper bound, congruence.
pub(crate) fn representative_facts(
    value: &Lin,
    modulus: i128,
    signed: bool,
    difference: Lin,
) -> Option<[Formula; 3]> {
    let lower = if signed { -(modulus / 2) } else { 0 };
    let [lo, hi] = Formula::bounds(value, lower, lower + modulus)?;
    Some([lo, hi, Formula::Dvd(modulus, difference)])
}

pub(crate) fn constant_representative(value: i128, modulus: i128, signed: bool) -> i128 {
    let unsigned = value.rem_euclid(modulus);
    if signed && unsigned >= modulus / 2 {
        unsigned - modulus
    } else {
        unsigned
    }
}

/// The predicate of a branch and its complement, in taken/fallthrough order.
pub(crate) fn branch_guards(predicate: Formula, taken_on_true: bool) -> (Formula, Formula) {
    let complement = Formula::negate(predicate.clone());
    if taken_on_true {
        (predicate, complement)
    } else {
        (complement, predicate)
    }
}

/// A product is affine if one operand is constant. Non-affine inputs let the
/// target use its approximation; arithmetic overflow is reported separately.
pub(crate) fn affine_product(a: &Lin, b: &Lin) -> Result<Option<Lin>, ArithmeticOverflow> {
    let (factor, expression) = if let Some(factor) = a.as_const() {
        (factor, b)
    } else if let Some(factor) = b.as_const() {
        (factor, a)
    } else {
        return Ok(None);
    };
    expression.scale(factor).map(Some).ok_or(ArithmeticOverflow)
}

pub(crate) fn low_mask_width(mask: u128) -> Option<u32> {
    let modulus = mask.checked_add(1)?;
    modulus.is_power_of_two().then(|| modulus.trailing_zeros())
}

pub(crate) enum QuotientProof {
    RemainderBounds,
    EndpointBounds,
}

/// Constrain `quotient` to floor division by a positive constant.
pub(crate) fn quotient_facts(
    input: &Lin,
    quotient: &Lin,
    divisor: i128,
    policy: QuotientProof,
) -> Option<[Formula; 2]> {
    let scaled = quotient.scale(divisor)?;
    match policy {
        QuotientProof::RemainderBounds => Formula::unsigned_bounds(&input.sub(&scaled)?, divisor),
        QuotientProof::EndpointBounds => Some([
            Formula::le(&scaled, input)?,
            Formula::lt(input, &scaled.add_const(divisor)?)?,
        ]),
    }
}

/// Make a pair of exhaustive cases part of a point's constraints. The
/// caller supplies the guards so it can preserve the certificate's form.
pub(crate) fn cases(a: (Formula, Formula), b: (Formula, Formula)) -> Formula {
    Formula::or(vec![
        Formula::and(vec![a.0, a.1]),
        Formula::and(vec![b.0, b.1]),
    ])
}

pub(crate) fn iff(a: Formula, b: Formula) -> Formula {
    cases(
        (a.clone(), b.clone()),
        (Formula::negate(a), Formula::negate(b)),
    )
}

/// Pairs of claims on the same source capability, in certificate order.
pub(crate) fn same_origin_pairs<T, Id: Eq>(
    claims: &[T],
    symmetric: bool,
    origin: impl Fn(&T) -> Id + Copy,
) -> impl Iterator<Item = (&T, &T)> {
    claims.iter().enumerate().flat_map(move |(i, claim)| {
        let start = if symmetric { 0 } else { i + 1 };
        claims
            .iter()
            .enumerate()
            .skip(start)
            .filter_map(move |(j, other)| {
                (i != j && origin(claim) == origin(other)).then_some((claim, other))
            })
    })
}

pub(crate) fn loans_apart(
    (base, len): (&Lin, &Lin),
    (other_base, other_len): (&Lin, &Lin),
) -> Option<Formula> {
    ranges_apart(
        (base, &base.add(len)?),
        (other_base, &other_base.add(other_len)?),
    )
}

pub(crate) enum DecreaseProof {
    Conjunction,
    SeparateGoals,
}

pub(crate) enum DecreaseFailure {
    Overflow,
    Nonnegative,
    Strict(Lin),
}

/// Check that a loop's current measure is nonnegative and that the
/// instantiated measure at the next iteration strictly decreases.
pub(crate) fn check_decrease(
    measure: &Lin,
    subst: &std::collections::BTreeMap<crate::lin::Var, Lin>,
    proof: DecreaseProof,
    mut entails: impl FnMut(&Formula) -> bool,
) -> Result<(), DecreaseFailure> {
    let next = match proof {
        DecreaseProof::Conjunction => measure.subst_all(subst).ok_or(DecreaseFailure::Overflow)?,
        DecreaseProof::SeparateGoals => measure.subst_all(subst).unwrap_or_default(),
    };
    let nonnegative = Formula::Ge(measure.clone());
    let decreases = match proof {
        DecreaseProof::Conjunction => {
            let strict = Formula::lt(&next, measure).ok_or(DecreaseFailure::Overflow)?;
            entails(&Formula::and(vec![nonnegative, strict]))
        }
        DecreaseProof::SeparateGoals => {
            if !entails(&nonnegative) {
                return Err(DecreaseFailure::Nonnegative);
            }
            entails(&Formula::lt(&next, measure).unwrap_or(Formula::False))
        }
    };
    if decreases {
        Ok(())
    } else {
        Err(DecreaseFailure::Strict(next))
    }
}

#[derive(Clone, Copy)]
pub(crate) enum Indexing {
    Offset,
    Before,
    After,
}

/// Effective address and optional writeback. The profile supplies its policy
/// for an overflowing address expression.
pub(crate) fn address<E>(
    base: Lin,
    offset: &Lin,
    indexing: Indexing,
    overflow: impl FnOnce() -> Result<Lin, E>,
) -> Result<(Lin, Option<Lin>), E> {
    let adjusted = match base.add(offset) {
        Some(value) => value,
        None => overflow()?,
    };
    Ok(match indexing {
        Indexing::Offset => (adjusted, None),
        Indexing::Before => (adjusted.clone(), Some(adjusted)),
        Indexing::After => (base, Some(adjusted)),
    })
}

/// Register values or bindings required by the continuation.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) struct Demand {
    pub(crate) val: u32,
    pub(crate) pres: u32,
    pub(crate) flags: bool,
}

impl Demand {
    pub(crate) fn union(self, other: Self) -> Self {
        Self {
            val: self.val | other.val,
            pres: self.pres | other.pres,
            flags: self.flags || other.flags,
        }
    }
}

/// Register requirements of a lowered instruction, independent of encoding.
#[derive(Clone, Copy, Default)]
pub(crate) struct RegisterEffect {
    pub(crate) writes: u32,
    pub(crate) operands: u32,
    pub(crate) required: Demand,
    pub(crate) writes_flags: bool,
    pub(crate) reads_flags_for_result: bool,
}

impl RegisterEffect {
    pub(crate) fn backwards(self, after: Demand) -> Demand {
        let value_used = after.val & self.writes != 0;
        let inputs_used = value_used || (self.writes_flags && after.flags);
        let operands = if inputs_used { self.operands } else { 0 };
        Demand {
            val: (after.val & !self.writes) | operands,
            pres: after.pres & !self.writes,
            flags: (after.flags && !self.writes_flags)
                || (value_used && self.reads_flags_for_result),
        }
        .union(self.required)
    }
}

pub(crate) fn register_mask(registers: impl IntoIterator<Item = u8>) -> u32 {
    registers
        .into_iter()
        .fold(0, |mask, reg| mask | (1u32 << reg))
}

pub(crate) enum LoadExtension {
    Signed,
    Zero,
    Word,
}

/// Range of an unknown loaded value in the checker's integer representation.
pub(crate) fn load_limits(word_bytes: i128, bytes: i128, extension: LoadExtension) -> (i128, i128) {
    match extension {
        LoadExtension::Signed if bytes < word_bytes => {
            let half = 1i128 << (8 * bytes - 1);
            (-half, half)
        }
        LoadExtension::Zero => (0, 1i128 << (8 * bytes)),
        _ => (0, 1i128 << (8 * word_bytes)),
    }
}

/// Substitute the two endpoints of a capability described by base and length.
pub(crate) fn instantiated_range(
    base: &Lin,
    length: &Lin,
    substitution: &std::collections::BTreeMap<crate::lin::Var, Lin>,
) -> Option<(Lin, Lin, Lin)> {
    let base = base.subst_all(substitution)?;
    let length = length.subst_all(substitution)?;
    let end = base.add(&length)?;
    Some((base, length, end))
}

/// Retain known fields whose byte ranges all writes provably miss. A caller
/// can supply its own overflow handling and solver query label.
pub(crate) fn fields_unaffected<'a>(
    base: &Lin,
    fields: &std::collections::BTreeMap<i128, Lin>,
    writes: impl Iterator<Item = (&'a Lin, &'a Lin)> + Clone,
    mut entails: impl FnMut(&Formula) -> bool,
) -> Option<std::collections::BTreeMap<i128, Lin>> {
    let mut retained = std::collections::BTreeMap::new();
    for (&offset, value) in fields {
        let start = base.add_const(offset)?;
        let end = start.add_const(8)?;
        let mut disjoint = true;
        for (write_start, write_end) in writes.clone() {
            if !entails(&ranges_apart((write_start, write_end), (&start, &end))?) {
                disjoint = false;
                break;
            }
        }
        if disjoint {
            retained.insert(offset, value.clone());
        }
    }
    Some(retained)
}

/// Read-only loans may overlap; any pair with a writer must be disjoint.
pub(crate) fn prove_loan_separation(
    (left_base, left_len, left_mode): (&Lin, &Lin, Mode),
    (right_base, right_len, right_mode): (&Lin, &Lin, Mode),
    prove: impl FnOnce(&Formula) -> bool,
) -> Option<bool> {
    if left_mode == Mode::Ro && right_mode == Mode::Ro {
        return Some(true);
    }
    let goal = loans_apart((left_base, left_len), (right_base, right_len))?;
    Some(prove(&goal))
}

/// Replace a halfword in a constant 32- or 64-bit register value.
pub(crate) fn replace_halfword(value: i128, halfword: u16, shift: u32, word32: bool) -> Lin {
    let mask = 0xffffu64.checked_shl(shift).unwrap_or(0);
    let bits = u64::from(halfword).checked_shl(shift).unwrap_or(0);
    let value = ((value as u64) & !mask) | bits;
    Lin::konst(if word32 {
        value as u32 as i128
    } else {
        value as i128
    })
}

/// Floor-divide an affine term by a positive constant, recording the
/// quotient constraints when the result cannot be computed directly.
fn floor_quotient(
    value: &Lin,
    divisor: i128,
    mut fresh: impl FnMut() -> Lin,
    facts: &mut Vec<Formula>,
) -> Option<Lin> {
    if divisor == 1 {
        return Some(value.clone());
    }
    if let Some(value) = value.as_const() {
        return Some(Lin::konst(value.div_euclid(divisor)));
    }
    let quotient = fresh();
    facts.extend(quotient_facts(
        value,
        &quotient,
        divisor,
        QuotientProof::RemainderBounds,
    )?);
    Some(quotient)
}

/// Extract a little-endian byte slice from an affine value. Quotient bounds
/// keep the slice exact even when the original value is symbolic or negative.
pub(crate) fn byte_slice(
    value: &Lin,
    offset: u32,
    width: u32,
    mut fresh: impl FnMut() -> Lin,
    facts: &mut Vec<Formula>,
    mut entails: impl FnMut(&Formula) -> bool,
) -> Option<Lin> {
    let scale = 1_i128.checked_shl(offset.checked_mul(8)?)?;
    let modulus = 1_i128.checked_shl(width.checked_mul(8)?)?;
    let end = scale.checked_mul(modulus)?;
    let mut quotient = |divisor| {
        if Formula::unsigned_bounds(value, divisor)?
            .iter()
            .all(&mut entails)
        {
            Some(Lin::konst(0))
        } else {
            floor_quotient(value, divisor, &mut fresh, facts)
        }
    };
    quotient(scale)?.sub(&quotient(end)?.scale(modulus)?)
}
