import RelTests.Armv7emWrap.Common

/-! `x + 1 ≡ x - 0xFFFFFFFF` (mod 2^32) on a symbolic register. -/
namespace RelTests.Armv7emWrap
open NoCompiler NoCompiler.Armv7em

/-- `adds r0, r0, #1; bx lr`. -/
def incR0 : List Halfword := [0x1c40#16, 0x4770#16]
/-- `sub.w r0, r0, #0xFFFFFFFF; bx lr`: r0 - (2^32 - 1), i.e. r0 + 1 only modulo 2^32. -/
def subMaxR0 : List Halfword := [0xf1a0#16, 0x30ff#16, 0x4770#16]
/-- `add.w r0, r0, #0xFFFFFFFF; bx lr`: r0 - 1 modulo 2^32. -/
def addMaxR0 : List Halfword := [0xf100#16, 0x30ff#16, 0x4770#16]

/-- Accepted: equal modulo 2^32 (they differ by 2^32 as 64-bit integers). -/
theorem inc_subMax : relCheck incR0 subMaxR0 = true := by decide +kernel

theorem inc_subMax_equiv : Equiv incR0 subMaxR0 := equiv_of_check inc_subMax

/-- Rejected: `+ 0xFFFFFFFF` is `- 1`, not `+ 1`. -/
theorem inc_addMax : relCheck incR0 addMaxR0 = false := by decide +kernel

end RelTests.Armv7emWrap
