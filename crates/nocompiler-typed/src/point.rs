//! Stored program-point types shared by the ISA checkers.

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
