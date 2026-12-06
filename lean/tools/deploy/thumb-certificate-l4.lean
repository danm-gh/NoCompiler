import NoCompiler.Deployment.L2
import NoCompiler.Deployment.ThumbReplacement
import CERTIFICATE_MODULE

namespace RelCheck

open NoCompiler.Deployment.ThumbFlash

set_option maxRecDepth 32000

def certificate : ReplacementCertificate CERTIFICATE_MODULE.profile
    (elf_file "left.elf") (elf_file "right.elf") := CERTIFICATE_MODULE.certificate

/-- The kernel infers the statement, retaining every handoff premise of the
shared deployment theorem for this exact pair. -/
theorem deployed_l4 : type_of% (@ReplacementCertificate.sound _ _ _ certificate) :=
  @ReplacementCertificate.sound _ _ _ certificate

run_cmd do
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for axiomName in ← Lean.collectAxioms `RelCheck.deployed_l4 do
    unless allowed.contains axiomName do
      throwError "nonstandard axiom in Thumb deployment proof: {axiomName}"

#print axioms deployed_l4

end RelCheck
