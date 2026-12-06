import NoCompiler.Deployment.L2
import RelTests.ThumbTypedReplacement

namespace RelCheck

open NoCompiler NoCompiler.Armv7em RelTests.ThumbTypedReplacement
open NoCompiler.Deployment.ThumbBootPrefix.Fixture

set_option maxRecDepth 32000

theorem firmware_inputs :
    (elf_file "left.elf").data = (input false).data ∧
    (elf_file "right.elf").data = (input true).data := by
  constructor <;> rfl

theorem deployed_l4 (T : TokEnv32) :
    ((elf_file "left.elf").data = (input false).data ∧
      (elf_file "right.elf").data = (input true).data) ∧
    Armv7em.HwRun Profile.base bootBody (completeBoot false) (arrived false) ∧
    Armv7em.HwRun Profile.base bootBody (completeBoot true) (arrived true) ∧
    (∃ r, Armv7em.HwRun Profile.base leafBody (arrived true) r ∧ ¬ Armv7em.InD leafBody r) ∧
    ∀ r, Armv7em.HwRun Profile.base leafBody (arrived true) r → ¬ Armv7em.InD leafBody r →
      ∃ l, Armv7em.HwRun Profile.base leafBody (arrived false) l ∧ ¬ Armv7em.InD leafBody l ∧
        NoCompiler.Rel.Gen.FinalFrom (M := Armv7em.Rel.mach Profile.base) Armv7em.Rel.keepRegs
          (Armv7em.Rel.isa Profile.base) relation.outs relation.zone (arrived false) l r
          ((Armv7em.Rel.mach Profile.base).mem (arrived true)) :=
  And.intro firmware_inputs (typed_l4 T)

run_cmd do
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for axiomName in ← Lean.collectAxioms `RelCheck.deployed_l4 do
    unless allowed.contains axiomName do
      throwError "nonstandard axiom in Thumb deployment proof: {axiomName}"

#print axioms deployed_l4

end RelCheck
