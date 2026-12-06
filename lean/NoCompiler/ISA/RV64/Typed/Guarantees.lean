import NoCompiler.Typed.SemPartial

/-!
# What a typed RV64 function guarantees: public names

Uniform names for the meaning of a signature, the same in `ISA.RV64.Typed`, `ISA.AArch64.Typed`
and `ISA.Armv7EM.Typed`. They are abbreviations of, or consequences of, the definitions the
checkers prove (`Typed.Meets`, `Typed.MeetsP`); nothing here is new semantics.

* `MeetsTotal`: every run from a valid entry is memory safe, terminates, and returns with the
  callee-saved registers and the exit conditions (`Typed.Meets`).
* `MeetsPartial`: the same without termination (`Typed.MeetsP`).
* `MemorySafe`: every prefix of every run takes only steps the signature's permission allows.
* `Terminates`: every run leaves the function (or ends the process) after finitely many such
  steps. Steps are permission-checked, so this includes memory safety.
* `FramePreserved`: wherever a run stops, the bytes the permission does not make writable are as
  on entry.

Projections: `MeetsTotal.toPartial`, `.terminates`, `.postcondition`, `.memorySafe`,
`.framePreserved`; `MeetsPartial.memorySafe`, `.postcondition`, `.framePreserved`.
-/
namespace NoCompiler.ISA.RV64.Typed

variable (c : Code) (D : Dom) (entry : Word) (T : NoCompiler.Typed.TokEnv)
  (σ : NoCompiler.Typed.Sig)

/-- ⟦σ⟧, total (`Typed.Meets`). -/
abbrev MeetsTotal : Prop := NoCompiler.Typed.Meets c D entry T σ

/-- ⟦σ⟧ without termination (`Typed.MeetsP`). -/
abbrev MeetsPartial : Prop := NoCompiler.Typed.MeetsP c D entry T σ

/-- Every prefix of every run from a valid entry is safe under the signature's permission. -/
def MemorySafe : Prop :=
  ∀ a s, Entry D entry s → (σ.spec T).pre a s →
    ExecP c ((σ.spec T).perm a s) D (fun _ => True) s

/-- Every run from a valid entry leaves the function or ends the process, by safe steps. -/
def Terminates : Prop :=
  ∀ a s, Entry D entry s → (σ.spec T).pre a s →
    Exec c ((σ.spec T).perm a s) D (fun _ => True) s

/-- Wherever a run stops, memory the permission does not make writable is unchanged. -/
def FramePreserved : Prop :=
  ∀ a s, Entry D entry s → (σ.spec T).pre a s →
    ExecP c ((σ.spec T).perm a s) D
      (fun s' => ∀ x, ¬ ((σ.spec T).perm a s).writable x → s'.mem x = s.mem x) s

variable {c D entry T σ}

namespace MeetsPartial

/-- Where a run stops, it has returned with the exit conditions (or ended the process). -/
theorem postcondition (h : MeetsPartial c D entry T σ) :
    ∀ a s, Entry D entry s → (σ.spec T).pre a s →
      ExecP c ((σ.spec T).perm a s) D ((σ.spec T).Done a s) s := h

theorem memorySafe (h : MeetsPartial c D entry T σ) : MemorySafe c D entry T σ :=
  fun a s he hp n => ReachP.mono (fun _ hq => ⟨hq.1, trivial⟩) (h a s he hp n)

theorem framePreserved (h : MeetsPartial c D entry T σ) : FramePreserved c D entry T σ :=
  fun a s he hp n => ReachP.mono (fun _ hq => ⟨hq.1.1, hq.2⟩) (VerifiedImgP.frame h a s he hp n)

end MeetsPartial

namespace MeetsTotal

theorem toPartial (h : MeetsTotal c D entry T σ) : MeetsPartial c D entry T σ :=
  NoCompiler.Typed.Meets.toP h

/-- Every run returns with the exit conditions (or ends the process). -/
theorem postcondition (h : MeetsTotal c D entry T σ) :
    ∀ a s, Entry D entry s → (σ.spec T).pre a s →
      Exec c ((σ.spec T).perm a s) D ((σ.spec T).Done a s) s := h

theorem terminates (h : MeetsTotal c D entry T σ) : Terminates c D entry T σ :=
  fun a s he hp => Exec.mono (fun _ _ => trivial) (h a s he hp)

theorem memorySafe (h : MeetsTotal c D entry T σ) : MemorySafe c D entry T σ :=
  MeetsPartial.memorySafe (toPartial h)

theorem framePreserved (h : MeetsTotal c D entry T σ) : FramePreserved c D entry T σ :=
  MeetsPartial.framePreserved (toPartial h)

end MeetsTotal

end NoCompiler.ISA.RV64.Typed
