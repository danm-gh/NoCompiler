import NoCompiler.Rel.Replacement.Checker.Gen
import NoCompiler.ISA.AArch64.Rel.Main
import NoCompiler.ISA.AArch64.Typed.Sem

/-!
AArch64's use of the ISA-generic replacement adapter (`Rel.Gen.regionRefines_of_gen`).
- AArch64 supplies only the candidate's totality: its typed theorem (`A64.Meets`, an `Exec` under
  the signature's permission) seen as an `Exec` of the generic checker's machine
  (`A64.Rel.mach`, the permission-free step). `exec_mach` does this with `A64.Rel.step_top` /
  `step_restrict`: where a permitted step exists, every step is a permitted one.
- The relational part is `regionRefines_of_gen` itself, since `A64.Rel.checkV` is `Rel.Gen.checkWith`.
-/
namespace NoCompiler.Rel.Gen.A64Replace
open NoCompiler NoCompiler.A64 NoCompiler.A64.Rel

/-- A typed `Exec` under a permission is an `Exec` of the generic checker's AArch64 machine. -/
theorem exec_mach {c : Code} {P : Perm} {D : Dom} {Q : Arm64.State → Prop} {s : Arm64.State}
    (h : A64.Exec c P D Q s) : Core.Exec (mach.step c) (mach.inD D) Q s :=
  Core.Reach.lift h (fun _ h => h) (fun _ _ h => step_top h)
    (fun _ _ _ ⟨_, h1⟩ h' => step_restrict h1 h')

/-- The candidate's typed entry conditions (what `A64.Meets` assumes). -/
def TypedPre (c : Code) (D : Dom) (e : Word) (T : Typed.TokEnv) (σ : Typed.Sig) (t : Arm64.State) :
    Prop :=
  ∃ a, A64.Entry D e t ∧ (A64.Sig.spec σ T).pre a t ∧
    A64.Mapped ((A64.Sig.spec σ T).perm a t) t.mem ∧ A64.Protected c ((A64.Sig.spec σ T).perm a t)

/-- The candidate's totality on the generic machine, from its typed theorem. -/
theorem total_of_meets {c : Code} {D : Dom} {e : Word} {T : Typed.TokEnv} {σ : Typed.Sig}
    (h : A64.Meets c D e T σ) :
    ∀ t, TypedPre c D e T σ t → Core.Exec (mach.step c) (mach.inD D) (fun _ => True) t :=
  fun t ⟨a, he, hp, hm, hk⟩ => (exec_mach (h a t he hp hm hk)).mono fun _ _ => trivial

/-- **AArch64 region refinement.** An accepted `A64.Rel.checkV` certificate and the candidate's
    typed theorem give `Core.RegionRefines` for `genContract`, with the candidate's typed entry
    conditions as `PreR`. -/
theorem regionRefines_of_checkV {cL cR : Code} {DL DR : Dom} {eL eR : Word} {X : Cert}
    {T : Typed.TokEnv} {σR : Typed.Sig} (hck : A64.Rel.checkV cL DL eL cR DR eR X = true)
    (ht : TableOk X.table) (hR : A64.Meets cR DR eR T σR) :
    Core.RegionRefines (mach.step cL) (mach.step cR) (mach.inD DL) (mach.inD DR)
      (genContract A64.preservedRegs isa X DL DR eL eR (TypedPre cR DR eR T σR)) :=
  regionRefines_of_gen sym_sound (decArithWith_sound (refutesV_sound ht)) hck (total_of_meets hR)

end NoCompiler.Rel.Gen.A64Replace
