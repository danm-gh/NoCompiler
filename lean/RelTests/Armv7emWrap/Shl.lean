import RelTests.Armv7emWrap.AddConst

/-! `0x80000000 << 1 ≡ 0`: shifted-out bits are lost at bit 32. -/
namespace RelTests.Armv7emWrap
open NoCompiler NoCompiler.Armv7em

/-- `mov.w r0, #0x80000000; lsls r0, r0, #1; bx lr`. -/
def shlTop : List Halfword := [0xf04f#16, 0x4000#16, 0x0040#16, 0x4770#16]
/-- `lsls r0, r0, #1; lsrs r0, r0, #1; bx lr`: clears bit 31 of r0. -/
def shlShr : List Halfword := [0x0040#16, 0x0840#16, 0x4770#16]
/-- `bx lr`: r0 unchanged. -/
def retOnly : List Halfword := [0x4770#16]

/-- Accepted: `0x80000000 << 1` is 0 in 32 bits. -/
theorem shlTop_zero : relCheck shlTop zeroR0 = true := by decide +kernel

theorem shlTop_zero_equiv : Equiv shlTop zeroR0 := equiv_of_check shlTop_zero

/-- Rejected: `(x << 1) >> 1 = x` holds in 64 bits for a 32-bit `x`, but not in 32 bits. -/
theorem shlShr_id : relCheck shlShr retOnly = false := by decide +kernel

end RelTests.Armv7emWrap
