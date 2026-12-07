import NoCompiler.Tactic.AArch64
import NoCompiler.Tactic.Armv7EM
import RelTests.A64Basic
import RelTests.Armv7emWrap.Common

/-!
`nocompiler_equiv` on AArch64 and ARMv7E-M (`Tactic/AArch64.lean`, `Tactic/Armv7EM.lean`): the
goal's head picks the ISA's soundness theorem (`A64.Rel.checkV_sound`,
`Armv7em.Rel.checkV_sound`, or `checkVH_sound` with `assuming`).
-/
namespace RelTests.TacticISA
open NoCompiler

/-- AArch64: `sum` vs `sum` re-entered (`RelTests.A64Basic`), by the tactic. -/
theorem a64_sum_equiv :
    A64.Rel.PartialEquiv A64Basic.code A64Basic.DL 0x210120 A64Basic.code A64Basic.DR 0x210148
      (A64.Rel.Pre A64Basic.X) (A64.Rel.obsOf A64Basic.X) := by
  nocompiler_equiv A64Basic.X

/-- The same with an (empty) list of hand goals. -/
theorem a64_sum_equiv' :
    A64.Rel.PartialEquiv A64Basic.code A64Basic.DL 0x210120 A64Basic.code A64Basic.DR 0x210148
      (A64.Rel.Pre A64Basic.X) (A64.Rel.obsOf A64Basic.X) := by
  nocompiler_equiv A64Basic.X assuming []

/-- `cmp r0, r1; ite lt; movlt r0, #1; movge r0, #0; bx lr`: signed `r0 < r1`. -/
def sltL : List Armv7em.Halfword := [0x4288#16, 0xbfb4#16, 0x2001#16, 0x2000#16, 0x4770#16]
/-- `cmp r1, r0; ite gt; movgt r0, #1; movle r0, #0; bx lr`: signed `r1 > r0`. -/
def sgtR : List Armv7em.Halfword := [0x4281#16, 0xbfcc#16, 0x2001#16, 0x2000#16, 0x4770#16]

/-- ARMv7E-M: signed `r0 < r1` vs `r1 > r0` (as `RelTests.Armv7emWrap.slt_sgt`). -/
theorem thumb_slt_sgt : Armv7emWrap.Equiv sltL sgtR := by
  nocompiler_equiv Armv7emWrap.cert

#print axioms a64_sum_equiv
#print axioms thumb_slt_sgt

end RelTests.TacticISA
