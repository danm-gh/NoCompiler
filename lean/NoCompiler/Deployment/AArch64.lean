import NoCompiler.Deployment.Target
import NoCompiler.ISA.AArch64.Adequacy

namespace NoCompiler.Deployment.AArch64
open NoCompiler.A64

structure Ready {I W : Type} (target : Target I W Arm64.State) (code : Code)
    (grant : I → Arm64.State → Perm) : Prop where
  loaded : ∀ a w, target.legal a w → code.LoadedA (target.initial a w).mem
  mapped : ∀ a w, target.legal a w → Mapped (grant a (target.initial a w)) (target.initial a w).mem
  protectedCode : ∀ a w, target.legal a w → Protected code (grant a (target.initial a w))

end NoCompiler.Deployment.AArch64
