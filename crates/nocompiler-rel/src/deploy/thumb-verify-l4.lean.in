import NoCompiler.Deployment.L2
import RelTests.ThumbTypedReplacement

namespace RelCheck

open NoCompiler.Armv7em RelTests.ThumbTypedReplacement

set_option maxRecDepth 32000

theorem firmware_inputs :
    (elf_file "left.elf").data = (input false).data ∧
    (elf_file "right.elf").data = (input true).data := by
  constructor <;> rfl

theorem deployed_l4 (T : TokEnv32) :
    type_of% (And.intro firmware_inputs (typed_l4 T)) :=
  And.intro firmware_inputs (typed_l4 T)

run_cmd do
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for axiomName in ← Lean.collectAxioms `RelCheck.deployed_l4 do
    unless allowed.contains axiomName do
      throwError "nonstandard axiom in Thumb deployment proof: {axiomName}"

#print axioms deployed_l4

end RelCheck
