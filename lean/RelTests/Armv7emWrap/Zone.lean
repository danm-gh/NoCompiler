import NoCompiler.ISA.Armv7EM.Rel.Main

/-! The dead stack zone below the entry `sp` may not wrap below address 0: `RelEntry.spNoWrap`
(part of every `Armv7em.Rel.PartialEquiv` entry condition) rejects a zone larger than `sp`. -/
namespace RelTests.Armv7emWrap
open NoCompiler NoCompiler.Armv7em NoCompiler.Armv7em.Rel

/-- Rejected: an 8-byte zone at `sp = 4` would cover `0xFFFFFFFC..0x3`. -/
theorem zone_across_zero_rejected {DL DR : Dom32} {s : Armv7em.State}
    (hsp : s.reg Reg4.sp = 4#32) : ¬ RelEntry DL DR 8 s := by
  intro h
  have := h.spNoWrap
  rw [hsp] at this
  simp at this

/-- Accepted: the same zone at `sp = 8` ends exactly at address 0 and passes `spNoWrap`. -/
theorem zone_to_zero_ok {s : Armv7em.State} (hsp : s.reg Reg4.sp = 8#32) :
    8 ≤ (s.reg Reg4.sp).toNat := by
  rw [hsp]; decide

/-- The zone of `PartialEquiv` is `[sp - zone, sp)` with no wrap: `Spec.stackRegion` at an entry
    satisfying `spNoWrap` starts at `sp - zone` as a natural number. -/
theorem zone_start {s : Armv7em.State} {z : Nat} (h : z ≤ (s.reg Reg4.sp).toNat) :
    ((s.reg Reg4.sp) - BitVec.ofNat 32 z).toNat = (s.reg Reg4.sp).toNat - z := by
  have := (s.reg Reg4.sp).isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show z < 2 ^ 32 by omega)]
  omega

end RelTests.Armv7emWrap
