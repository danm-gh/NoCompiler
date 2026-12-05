import RelTests.Armv7emWrap.Common

/-! `0xFFFFFFFF + 1 ≡ 0` (mod 2^32) on constants. -/
namespace RelTests.Armv7emWrap
open NoCompiler NoCompiler.Armv7em

/-- `mvn r0, #0; adds r0, #1; bx lr`: r0 = 0xFFFFFFFF + 1. -/
def addOneMax : List Halfword := [0xf06f#16, 0x0000#16, 0x3001#16, 0x4770#16]
/-- `movs r0, #0; bx lr`. -/
def zeroR0 : List Halfword := [0x2000#16, 0x4770#16]
/-- `mvn r0, #0; bx lr`: r0 = 0xFFFFFFFF (the `+ 1` dropped). -/
def maxR0 : List Halfword := [0xf06f#16, 0x0000#16, 0x4770#16]

/-- Accepted: the 32-bit sum wraps to 0 (in 64 bits it would be 2^32). -/
theorem addOneMax_zero : relCheck addOneMax zeroR0 = true := by decide +kernel

theorem addOneMax_zero_equiv : Equiv addOneMax zeroR0 := equiv_of_check addOneMax_zero

/-- Rejected: dropping the `+ 1` changes `r0`. -/
theorem addOneMax_max : relCheck addOneMax maxR0 = false := by decide +kernel

end RelTests.Armv7emWrap
