//! ISA-independent transfer of lowered integer expressions.

use crate::formula::Formula;
use crate::lin::Lin;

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
                Some(entails(Bounds, &bounds)
                    && (*guard == Formula::True || entails(Guard, guard)))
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

/// Validity supplies the lower bounds and end bound of a held byte range.
pub(crate) fn byte_range_facts(base: &Lin, len: &Lin, end_bound: Formula) -> Vec<Formula> {
    vec![
        Formula::Ge(base.clone()),
        Formula::Ge(len.clone()),
        end_bound,
    ]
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
