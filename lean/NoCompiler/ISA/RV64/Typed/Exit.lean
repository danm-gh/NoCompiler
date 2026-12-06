import NoCompiler.ISA.RV64.Typed.Guarantees
import NoCompiler.Typed.ExitPolicy

/-!
# How a typed RV64 run ends, under an explicit exit policy

`Ends pol`: returned (`Returned`), or `pol` allows exiting and the process exited (`Exited`).
The same names in `ISA.AArch64.Typed` and `ISA.Armv7EM.Typed` (`NoCompiler/Typed/ExitPolicy.lean`).
`Sig.spec` (`onExit := True`) is `Ends .mayExit`: `MeetsTotal.ends`, `MeetsPartial.ends`.
-/
namespace NoCompiler.ISA.RV64.Typed

open NoCompiler.Typed (ExitPolicy)

variable (c : Code) (D : Dom) (entry : Word) (T : NoCompiler.Typed.TokEnv)
  (σ : NoCompiler.Typed.Sig)

/-- The run returned: running, at the entry `ra`, callee-saved registers preserved, the exit
    conditions (`Sig.Post`). -/
def Returned (a : NoCompiler.Typed.Val × NoCompiler.Typed.TokFp) (s s' : State) : Prop :=
  s'.exit = none ∧ s'.pc = s.reg Reg.ra ∧ Preserved s s' ∧ σ.Post T a.1 a.2 s s'

/-- The run ended the process. -/
def Exited (s' : State) : Prop := s'.exit ≠ none

/-- How a run ends under the policy `pol`. -/
def Ends (pol : ExitPolicy) (a : NoCompiler.Typed.Val × NoCompiler.Typed.TokFp) (s s' : State) :
    Prop :=
  Returned T σ a s s' ∨ (pol.Allows ∧ Exited s')

/-- ⟦σ⟧, total, under the exit policy `pol`. -/
def MeetsTotalWith (pol : ExitPolicy) : Prop :=
  ∀ a s, Entry D entry s → (σ.spec T).pre a s →
    Exec c ((σ.spec T).perm a s) D (Ends T σ pol a s) s

/-- ⟦σ⟧ without termination, under the exit policy `pol`. -/
def MeetsPartialWith (pol : ExitPolicy) : Prop :=
  ∀ a s, Entry D entry s → (σ.spec T).pre a s →
    ExecP c ((σ.spec T).perm a s) D (Ends T σ pol a s) s

variable {c D entry T σ}

theorem Ends.mono {p q : ExitPolicy} (hpq : p ≤ q) {a s s'} (h : Ends T σ p a s s') :
    Ends T σ q a s s' :=
  h.imp_right fun ⟨hp, hx⟩ => ⟨hpq hp, hx⟩

/-- `Sig.spec`'s `Done` is `Ends .mayExit`. -/
theorem done_iff_ends {a s s'} : (σ.spec T).Done a s s' ↔ Ends T σ .mayExit a s s' := by
  simp only [Spec.Done, Ends, Returned, Exited, NoCompiler.Typed.Sig.spec,
    ExitPolicy.allows_mayExit, true_and, and_true]

theorem MeetsTotalWith.mono {p q : ExitPolicy} (hpq : p ≤ q)
    (h : MeetsTotalWith c D entry T σ p) : MeetsTotalWith c D entry T σ q :=
  fun a s he hp => Exec.mono (fun _ => Ends.mono hpq) (h a s he hp)

theorem MeetsPartialWith.mono {p q : ExitPolicy} (hpq : p ≤ q)
    (h : MeetsPartialWith c D entry T σ p) : MeetsPartialWith c D entry T σ q :=
  fun a s he hp n => ReachP.mono (fun _ hq => ⟨hq.1, Ends.mono hpq hq.2⟩) (h a s he hp n)

theorem MeetsTotalWith.toPartial {p : ExitPolicy} (h : MeetsTotalWith c D entry T σ p) :
    MeetsPartialWith c D entry T σ p :=
  fun a s he hp => ReachP.of_reach (h a s he hp)

/-- What the checker proves, with the exit policy explicit: return, or end the process. -/
theorem MeetsTotal.ends (h : MeetsTotal c D entry T σ) : MeetsTotalWith c D entry T σ .mayExit :=
  fun a s he hp => Exec.mono (fun _ => done_iff_ends.mp) (h a s he hp)

theorem MeetsPartial.ends (h : MeetsPartial c D entry T σ) :
    MeetsPartialWith c D entry T σ .mayExit :=
  fun a s he hp n => ReachP.mono (fun _ hq => ⟨hq.1, done_iff_ends.mp hq.2⟩) (h a s he hp n)

/-- Conversely, `Ends .mayExit` is `MeetsTotal`. -/
theorem MeetsTotalWith.meetsTotal (h : MeetsTotalWith c D entry T σ .mayExit) :
    MeetsTotal c D entry T σ :=
  fun a s he hp => Exec.mono (fun _ => done_iff_ends.mpr) (h a s he hp)

end NoCompiler.ISA.RV64.Typed
