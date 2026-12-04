import NoCompiler.Deployment.Binding
import NoCompiler.Deployment.Target

/-! Initial image and permission facts for the RV64 hardware adequacy theorem. -/
namespace NoCompiler.Deployment.RV64

structure Pages where
  read : Word → Prop
  write : Word → Prop
  exec : Word → Prop
  wx : ∀ a, write a → ¬ exec a

/-- Ownership/capabilities come from the verified ABI and allocator. A byte
being mapped does not supply an ownership grant. -/
def Pages.containsGrant (pages : Pages) (grant : Perm) : Prop :=
  (∀ a, grant.readable a → pages.read a) ∧ (∀ a, grant.writable a → pages.write a)

theorem Pages.protect {c : Code} {pages : Pages} {p : Perm}
    (maps : ∀ a, c.mem a → pages.exec a) (owns : pages.containsGrant p) : Protected c p :=
  fun a wr inside => pages.wx a (owns.2 a wr) (maps a inside)

structure Ready {I W : Type} (target : Target I W State) (code : Code)
    (pages : I → W → Pages) (grant : I → State → Perm) : Prop where
  aligned : aligned code.base 4
  loaded : ∀ a w, target.legal a w → code.Loaded (target.initial a w).mem
  executable : ∀ a w, target.legal a w → ∀ x, code.mem x → (pages a w).exec x
  capabilities : ∀ a w, target.legal a w →
    (pages a w).containsGrant (grant a (target.initial a w))

end NoCompiler.Deployment.RV64
