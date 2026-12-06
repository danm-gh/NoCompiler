//! Stored program-point types and joins shared by the ISA checkers.

use crate::lin::Lin;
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
