import RelTests.Armv7emWrap.AddConst

/-! The carry flag is the carry out of bit 31, not of bit 63. -/
namespace RelTests.Armv7emWrap
open NoCompiler NoCompiler.Armv7em

/-- `adds r0, r0, r1; ite hs; movhs r0, #1; movlo r0, #0; bx lr`: `C` of the 32-bit add. -/
def carryL : List Halfword := [0x1840#16, 0xbf2c#16, 0x2001#16, 0x2000#16, 0x4770#16]
/-- `adds r2, r0, r1; cmp r2, r0; ite lo; movlo r0, #1; movhs r0, #0; bx lr`:
    carry recomputed as `(r0 + r1) mod 2^32 <u r0`. -/
def carryR : List Halfword :=
  [0x1842#16, 0x4282#16, 0xbf34#16, 0x2001#16, 0x2000#16, 0x4770#16]

/-- Accepted: the 32-bit carry equals the unsigned wrap test. -/
theorem carry_wrap : relCheck carryL carryR = true := by decide +kernel

theorem carry_wrap_equiv : Equiv carryL carryR := equiv_of_check carry_wrap

/-- Rejected: in 64 bits two zero-extended words never carry; in 32 bits they can. -/
theorem carry_never : relCheck carryL zeroR0 = false := by decide +kernel

end RelTests.Armv7emWrap
