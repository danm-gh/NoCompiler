//! Stored program-point types and joins shared by the ISA checkers.

use crate::formula::Formula;
use crate::lin::{Lin, Var};
use std::collections::BTreeMap;
use std::ops::Add;

/// Register bindings, ordered facts, stack slots, held capabilities and ISA state.
///
/// Existing ISA policies determine the register container, whether facts carry
/// identities, the slot coordinates and the capability payload.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Point<Registers, Fact, Slots, Capability, Extension> {
    pub regs: Registers,
    pub facts: Vec<Fact>,
    pub slots: Slots,
    pub caps: Vec<Capability>,
    pub extra: Extension,
}

impl<Registers: Default, Fact, Slots: Default, Capability, Extension: Default> Default
    for Point<Registers, Fact, Slots, Capability, Extension>
{
    fn default() -> Self {
        Self {
            regs: Registers::default(),
            facts: Vec::new(),
            slots: Slots::default(),
            caps: Vec::new(),
            extra: Extension::default(),
        }
    }
}

/// Keep the first edge's fact order, intersecting by fact or by stable fact identity.
pub(crate) fn intersect_facts<'a, T: Clone + 'a, K: PartialEq + ?Sized>(
    first: &[T],
    incoming: impl Iterator<Item = &'a [T]> + Clone,
    key: impl Fn(&T) -> &K,
) -> Vec<T> {
    first
        .iter()
        .filter(|f| {
            incoming
                .clone()
                .all(|fs| fs.iter().any(|g| key(f) == key(g)))
        })
        .cloned()
        .collect()
}

/// Keep saved values on which every incoming edge agrees.
pub(crate) fn intersect_slots<'a, K: Ord + Copy + 'a>(
    first: &BTreeMap<K, Lin>,
    incoming: impl Iterator<Item = &'a BTreeMap<K, Lin>> + Clone,
) -> BTreeMap<K, Lin> {
    first
        .iter()
        .filter(|(offset, value)| incoming.clone().all(|s| s.get(offset) == Some(value)))
        .map(|(offset, value)| (*offset, value.clone()))
        .collect()
}

/// Invalidate overlapping slots, retaining the new value when it has the slot's width.
pub(crate) fn slots_after_write<K: Copy + Ord + Add<Output = K>>(
    slots: &BTreeMap<K, Lin>,
    offset: Option<K>,
    write_width: K,
    slot_width: K,
    value: Option<Lin>,
) -> BTreeMap<K, Lin> {
    let Some(offset) = offset else {
        return BTreeMap::new();
    };
    let mut kept = slots
        .iter()
        .filter(|(p, _)| **p + slot_width <= offset || offset + write_width <= **p)
        .map(|(p, e)| (*p, e.clone()))
        .collect::<BTreeMap<_, _>>();
    if let Some(value) = value
        && write_width == slot_width
    {
        kept.insert(offset, value);
    }
    kept
}

/// First unsuccessful binding during a typed edge check.
pub(crate) enum BindingMismatch<'a, K> {
    Overflow,
    Value {
        key: &'a K,
        actual: Option<&'a Lin>,
        expected: Lin,
    },
}

/// Reuse the source point's binding after instantiating the successor's
/// variables. The ISA supplies the width-dependent equality query.
pub(crate) fn check_bindings<'a, K: Ord>(
    source: &'a BTreeMap<K, Lin>,
    target: &'a BTreeMap<K, Lin>,
    subst: &BTreeMap<Var, Lin>,
    mut equal: impl FnMut(&Lin, &Lin) -> bool,
) -> Result<(), BindingMismatch<'a, K>> {
    for (key, need) in target {
        let expected = need.subst_all(subst).ok_or(BindingMismatch::Overflow)?;
        let actual = source.get(key);
        if !actual.is_some_and(|actual| equal(actual, &expected)) {
            return Err(BindingMismatch::Value {
                key,
                actual,
                expected,
            });
        }
    }
    Ok(())
}

/// Check instantiated facts in certificate order. Failure retains the exact
/// query for the ISA's diagnostic; None denotes substitution overflow.
pub(crate) fn check_facts(
    facts: &[Formula],
    subst: &BTreeMap<Var, Lin>,
    mut entails: impl FnMut(&Formula) -> bool,
) -> Result<(), Option<Formula>> {
    for fact in facts {
        let query = fact.map_lin(&mut |e| e.subst_all(subst)).ok_or(None)?;
        if !entails(&query) {
            return Err(Some(query));
        }
    }
    Ok(())
}

/// Instantiate one affine variable from a register or slot equality.
pub(crate) fn solve_binding(
    pattern: &Lin,
    value: &Lin,
    variable: Var,
    subst: &BTreeMap<Var, Lin>,
) -> Option<Lin> {
    let divisor = pattern.coef(variable);
    let mut remainder = pattern.clone();
    remainder.terms.remove(&variable);
    let mut result = value.sub(&remainder.subst_all(subst)?)?;
    if result.konst.checked_rem(divisor)? != 0
        || result
            .terms
            .values()
            .any(|k| k.checked_rem(divisor) != Some(0))
    {
        return None;
    }
    result.konst = result.konst.checked_div(divisor)?;
    for k in result.terms.values_mut() {
        *k = k.checked_div(divisor)?;
    }
    Some(result)
}

/// Join one register. A sparse input can lose the binding entirely, while
/// different known values require a fresh variable in the join.
pub(crate) fn join_register<'a>(
    first: &'a Lin,
    incoming: impl IntoIterator<Item = Option<&'a Lin>>,
    fresh: impl FnOnce() -> Var,
) -> Option<Lin> {
    let mut agrees = true;
    for value in incoming {
        agrees &= value? == first;
    }
    Some(if agrees {
        first.clone()
    } else {
        Lin::var(fresh())
    })
}
