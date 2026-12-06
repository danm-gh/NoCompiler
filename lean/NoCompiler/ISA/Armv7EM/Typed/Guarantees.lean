import NoCompiler.ISA.Armv7EM.Typed.Sem

/-!
# What a typed ARMv7E-M (Thumb-2) function guarantees: public names

The names of `ISA.RV64.Typed` (`NoCompiler/ISA/RV64/Typed/Guarantees.lean`) on ARMv7E-M under
an architectural profile `prof`. The total and partial meanings are the ones with the memory
frame (`Armv7em.MeetsF`, `Armv7em.MeetsFP`), what the checker proves. Entry assumptions:
`Armv7em.Entry`, the precondition, the code not writable (`Protected`). `Terminates` includes
memory safety (steps are permission-checked).
-/
namespace NoCompiler.ISA.Armv7EM.Typed

variable (prof : Armv7em.Profile) (c : Armv7em.Code) (D : Armv7em.Dom32)
  (entry : Armv7em.Addr32) (T : Armv7em.TokEnv32) (σ : NoCompiler.Typed.Sig)

/-- ⟦σ⟧, total, with the memory frame (`Armv7em.MeetsF`). -/
abbrev MeetsTotal : Prop := Armv7em.MeetsF prof c D entry T σ

/-- ⟦σ⟧ with the frame, without termination (`Armv7em.MeetsFP`). -/
abbrev MeetsPartial : Prop := Armv7em.MeetsFP prof c D entry T σ

/-- Every prefix of every run from a valid entry is safe under the signature's permission. -/
def MemorySafe : Prop :=
  ∀ a s, Armv7em.Entry D entry s → (Armv7em.Sig32.spec σ T).pre a s →
    Armv7em.Protected c ((Armv7em.Sig32.spec σ T).perm a s) →
    Armv7em.ExecP prof c ((Armv7em.Sig32.spec σ T).perm a s) D (fun _ => True) s

/-- Every run from a valid entry leaves the function, by safe steps. -/
def Terminates : Prop :=
  ∀ a s, Armv7em.Entry D entry s → (Armv7em.Sig32.spec σ T).pre a s →
    Armv7em.Protected c ((Armv7em.Sig32.spec σ T).perm a s) →
    Armv7em.Exec prof c ((Armv7em.Sig32.spec σ T).perm a s) D (fun _ => True) s

/-- Wherever a run stops, memory the permission does not make writable is unchanged. -/
def FramePreserved : Prop :=
  ∀ a s, Armv7em.Entry D entry s → (Armv7em.Sig32.spec σ T).pre a s →
    Armv7em.Protected c ((Armv7em.Sig32.spec σ T).perm a s) →
    Armv7em.ExecP prof c ((Armv7em.Sig32.spec σ T).perm a s) D
      (fun s' => Armv7em.Frame ((Armv7em.Sig32.spec σ T).perm a s) s.mem s'.mem) s

variable {prof c D entry T σ}

namespace MeetsPartial

theorem postcondition (h : MeetsPartial prof c D entry T σ) :
    ∀ a s, Armv7em.Entry D entry s → (Armv7em.Sig32.spec σ T).pre a s →
      Armv7em.Protected c ((Armv7em.Sig32.spec σ T).perm a s) →
      Armv7em.ExecP prof c ((Armv7em.Sig32.spec σ T).perm a s) D
        ((Armv7em.Sig32.spec σ T).Done a s) s :=
  fun a s he hp hc n => Core.ReachP.mono (fun _ hq => ⟨hq.1, hq.2.1⟩) (h a s he hp hc n)

theorem memorySafe (h : MeetsPartial prof c D entry T σ) : MemorySafe prof c D entry T σ :=
  fun a s he hp hc n => Core.ReachP.mono (fun _ hq => ⟨hq.1, trivial⟩) (h a s he hp hc n)

theorem framePreserved (h : MeetsPartial prof c D entry T σ) :
    FramePreserved prof c D entry T σ :=
  fun a s he hp hc n => Core.ReachP.mono (fun _ hq => ⟨hq.1, hq.2.2⟩) (h a s he hp hc n)

end MeetsPartial

namespace MeetsTotal

theorem toPartial (h : MeetsTotal prof c D entry T σ) : MeetsPartial prof c D entry T σ :=
  Armv7em.MeetsF.partial h

/-- The total meaning without the frame (`Armv7em.Meets`). -/
theorem meets (h : MeetsTotal prof c D entry T σ) : Armv7em.Meets prof c D entry T σ :=
  Armv7em.MeetsF.meets h

theorem postcondition (h : MeetsTotal prof c D entry T σ) :
    ∀ a s, Armv7em.Entry D entry s → (Armv7em.Sig32.spec σ T).pre a s →
      Armv7em.Protected c ((Armv7em.Sig32.spec σ T).perm a s) →
      Armv7em.Exec prof c ((Armv7em.Sig32.spec σ T).perm a s) D
        ((Armv7em.Sig32.spec σ T).Done a s) s :=
  meets h

theorem terminates (h : MeetsTotal prof c D entry T σ) : Terminates prof c D entry T σ :=
  fun a s he hp hc => Core.Exec.mono (fun _ _ => trivial) (h a s he hp hc)

theorem memorySafe (h : MeetsTotal prof c D entry T σ) : MemorySafe prof c D entry T σ :=
  MeetsPartial.memorySafe (toPartial h)

theorem framePreserved (h : MeetsTotal prof c D entry T σ) :
    FramePreserved prof c D entry T σ :=
  MeetsPartial.framePreserved (toPartial h)

end MeetsTotal

end NoCompiler.ISA.Armv7EM.Typed
