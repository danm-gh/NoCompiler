import RelTests.Armv7emWrap.Common

/-! Sign- and zero-extension are distinguished, and sign fill stops at bit 31.

(`sxtb`/`uxtb`/`sbfx`/`ubfx` have no relational symbolic step, so the extensions are written as
shift pairs; loaded values are opaque to the checker's arithmetic, so the operands are constants
or registers.) -/
namespace RelTests.Armv7emWrap
open NoCompiler NoCompiler.Armv7em

/-- `movs r0, #0x80; lsls r0, r0, #24; asrs r0, r0, #24; bx lr`: sign-extend byte 0x80. -/
def sext80 : List Halfword := [0x2080#16, 0x0600#16, 0x1600#16, 0x4770#16]
/-- `movs r0, #0x80; lsls r0, r0, #24; lsrs r0, r0, #24; bx lr`: zero-extend byte 0x80. -/
def zext80 : List Halfword := [0x2080#16, 0x0600#16, 0x0e00#16, 0x4770#16]
/-- `mvn r0, #0x7f; bx lr`: r0 = 0xFFFFFF80. -/
def ffffff80 : List Halfword := [0xf06f#16, 0x007f#16, 0x4770#16]
/-- `movs r0, #0x80; bx lr`. -/
def const80 : List Halfword := [0x2080#16, 0x4770#16]
/-- `asr.w r0, r0, #32; bx lr` (shift by 32 fills with bit 31). -/
def asr32 : List Halfword := [0xea4f#16, 0x0020#16, 0x4770#16]
/-- `asrs r0, r0, #31; bx lr`. -/
def asr31 : List Halfword := [0x17c0#16, 0x4770#16]
/-- `lsrs r0, r0, #31; bx lr`. -/
def lsr31 : List Halfword := [0x0fc0#16, 0x4770#16]

/-- Accepted: sign-extending 0x80 gives the 32-bit word 0xFFFFFF80 (not a 64-bit all-ones). -/
theorem sext80_ok : relCheck sext80 ffffff80 = true := by decide +kernel

theorem sext80_equiv : Equiv sext80 ffffff80 := equiv_of_check sext80_ok

/-- Accepted: zero-extending 0x80 gives 0x80. -/
theorem zext80_ok : relCheck zext80 const80 = true := by decide +kernel

/-- Rejected: sign and zero extension of 0x80 differ. -/
theorem sext80_zext : relCheck sext80 const80 = false := by decide +kernel

/-- Accepted: `asr #32` and `asr #31` both fill with bit 31 of the 32-bit word. -/
theorem asr32_asr31 : relCheck asr32 asr31 = true := by decide +kernel

theorem asr32_asr31_equiv : Equiv asr32 asr31 := equiv_of_check asr32_asr31

/-- Rejected: arithmetic and logical shift right by 31 differ when bit 31 is set. -/
theorem asr31_lsr31 : relCheck asr31 lsr31 = false :=
  -- `r0 = 0x80000000`: `asrs` gives 0xFFFFFFFF, `lsrs` gives 1 (`relCheck_false_of_counter`)
  relCheck_false_of_counter (entryState 0x80000000#32 0#32) (by decide +kernel)

end RelTests.Armv7emWrap
