import RelTests.Armv7emWrap.Common

/-! Signed and unsigned 32-bit compares are distinguished. -/
namespace RelTests.Armv7emWrap
open NoCompiler NoCompiler.Armv7em

/-- `cmp r0, r1; ite lt; movlt r0, #1; movge r0, #0; bx lr`: signed `r0 < r1`. -/
def sltL : List Halfword := [0x4288#16, 0xbfb4#16, 0x2001#16, 0x2000#16, 0x4770#16]
/-- `cmp r1, r0; ite gt; movgt r0, #1; movle r0, #0; bx lr`: signed `r1 > r0`. -/
def sgtR : List Halfword := [0x4281#16, 0xbfcc#16, 0x2001#16, 0x2000#16, 0x4770#16]
/-- `cmp r0, r1; ite lo; movlo r0, #1; movhs r0, #0; bx lr`: unsigned `r0 < r1`. -/
def ultR : List Halfword := [0x4288#16, 0xbf34#16, 0x2001#16, 0x2000#16, 0x4770#16]

/-- Accepted: `r0 <s r1` iff `r1 >s r0`. -/
theorem slt_sgt : relCheck sltL sgtR = true := by decide +kernel

theorem slt_sgt_equiv : Equiv sltL sgtR := equiv_of_check slt_sgt

/-- Rejected: signed and unsigned `<` differ when exactly one operand has bit 31 set. With
    `r0 = 0x80000000` and `r1 = 0` the left returns 1 (signed `r0 < r1`) and the right 0 (not
    unsigned below): `relCheck_false_of_counter`, no refutation search in the kernel. -/
theorem slt_ult : relCheck sltL ultR = false :=
  relCheck_false_of_counter (entryState 0x80000000#32 0#32) (by decide +kernel)

end RelTests.Armv7emWrap
