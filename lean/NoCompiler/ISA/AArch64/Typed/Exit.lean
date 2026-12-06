import NoCompiler.ISA.AArch64.Typed.Guarantees
import NoCompiler.Typed.ExitPolicy

/-!
# How a typed AArch64 run ends, under an explicit exit policy

The names of `NoCompiler/ISA/RV64/Typed/Exit.lean` on AArch64. `A64.Spec.Done` (`∨ mayExit ∧ Exited`)
is `Ends σ.exits`: `MeetsTotal.returnsOrExits`; every signature gives `.mayExit` (`MeetsTotal.ends`). The meanings keep the memory frame,
as `MeetsTotal`/`MeetsPartial` do.
-/
namespace NoCompiler.ISA.AArch64.Typed

open NoCompiler.Typed (ExitPolicy)

variable (c : Code) (D : Dom) (entry : Word) (T : NoCompiler.Typed.TokEnv)
  (σ : NoCompiler.Typed.Sig)

/-- The run returned: running, at the entry `x30`, callee-saved state preserved, the exit
    conditions. -/
def Returned (a : NoCompiler.Typed.Val × NoCompiler.Typed.TokFp) (s s' : Arm64.State) : Prop :=
  s'.status = .Running ∧ s'.pc = A64.reg s A64.Reg.x30 ∧ A64.Preserved s s' ∧
    (A64.Sig.spec σ T).post a s s'

/-- The run ended the process. -/
def Exited (s' : Arm64.State) : Prop := ∃ code, s'.status = .Exited code

/-- How a run ends under the policy `pol`. -/
def Ends (pol : ExitPolicy) (a : NoCompiler.Typed.Val × NoCompiler.Typed.TokFp)
    (s s' : Arm64.State) : Prop :=
  Returned T σ a s s' ∨ (pol.Allows ∧ Exited s')

/-- ⟦σ⟧, total, with the memory frame, under the exit policy `pol`. -/
def MeetsTotalWith (pol : ExitPolicy) : Prop :=
  ∀ a s, A64.Entry D entry s → (A64.Sig.spec σ T).pre a s →
    A64.Mapped ((A64.Sig.spec σ T).perm a s) s.mem → A64.Protected c ((A64.Sig.spec σ T).perm a s) →
    A64.Exec c ((A64.Sig.spec σ T).perm a s) D
      (fun s' => Ends T σ pol a s s' ∧ A64.Frame ((A64.Sig.spec σ T).perm a s) s.mem s'.mem) s

/-- ⟦σ⟧ with the frame, without termination, under the exit policy `pol`. -/
def MeetsPartialWith (pol : ExitPolicy) : Prop :=
  ∀ a s, A64.Entry D entry s → (A64.Sig.spec σ T).pre a s →
    A64.Mapped ((A64.Sig.spec σ T).perm a s) s.mem → A64.Protected c ((A64.Sig.spec σ T).perm a s) →
    A64.ExecP c ((A64.Sig.spec σ T).perm a s) D
      (fun s' => Ends T σ pol a s s' ∧ A64.Frame ((A64.Sig.spec σ T).perm a s) s.mem s'.mem) s

variable {c D entry T σ}

theorem Ends.mono {p q : ExitPolicy} (hpq : p ≤ q) {a s s'} (h : Ends T σ p a s s') :
    Ends T σ q a s s' :=
  h.imp_right fun ⟨hp, hx⟩ => ⟨hpq hp, hx⟩

/-- `A64.Spec.Done` is `Ends σ.exits`: the signature's own policy. -/
theorem done_iff_ends {a s s'} : (A64.Sig.spec σ T).Done a s s' ↔ Ends T σ σ.exits a s s' := by
  simp only [A64.Spec.Done, Ends, Returned, Exited, A64.Sig.spec]

theorem MeetsTotalWith.mono {p q : ExitPolicy} (hpq : p ≤ q)
    (h : MeetsTotalWith c D entry T σ p) : MeetsTotalWith c D entry T σ q :=
  fun a s he hp hm hc =>
    Core.Exec.mono (fun _ hq => ⟨Ends.mono hpq hq.1, hq.2⟩) (h a s he hp hm hc)

theorem MeetsPartialWith.mono {p q : ExitPolicy} (hpq : p ≤ q)
    (h : MeetsPartialWith c D entry T σ p) : MeetsPartialWith c D entry T σ q :=
  fun a s he hp hm hc n =>
    Core.ReachP.mono (fun _ hq => ⟨hq.1, Ends.mono hpq hq.2.1, hq.2.2⟩) (h a s he hp hm hc n)

/-- What the checker proves, with the exit policy explicit: the signature's own (`σ.exits`). -/
theorem MeetsTotal.returnsOrExits (h : MeetsTotal c D entry T σ) :
    MeetsTotalWith c D entry T σ σ.exits :=
  fun a s he hp hm hc =>
    Core.Exec.mono (fun _ hq => ⟨done_iff_ends.mp hq.1, hq.2⟩) (h a s he hp hm hc)

/-- The statement shared by every signature: return, or end the process. -/
theorem MeetsTotal.ends (h : MeetsTotal c D entry T σ) : MeetsTotalWith c D entry T σ .mayExit :=
  (MeetsTotal.returnsOrExits h).mono (ExitPolicy.le_mayExit _)

/-- A signature without `exits`: every run returns. -/
theorem MeetsTotal.returns (h : MeetsTotal c D entry T σ) (hr : σ.exits = .returns) :
    MeetsTotalWith c D entry T σ .returns :=
  hr ▸ MeetsTotal.returnsOrExits h

theorem MeetsPartial.returnsOrExits (h : MeetsPartial c D entry T σ) :
    MeetsPartialWith c D entry T σ σ.exits :=
  fun a s he hp hm hc n =>
    Core.ReachP.mono (fun _ hq => ⟨hq.1, done_iff_ends.mp hq.2.1, hq.2.2⟩) (h a s he hp hm hc n)

theorem MeetsPartial.ends (h : MeetsPartial c D entry T σ) :
    MeetsPartialWith c D entry T σ .mayExit :=
  (MeetsPartial.returnsOrExits h).mono (ExitPolicy.le_mayExit _)

/-- Conversely, `Ends σ.exits` is `MeetsTotal`. -/
theorem MeetsTotalWith.meetsTotal (h : MeetsTotalWith c D entry T σ σ.exits) :
    MeetsTotal c D entry T σ :=
  fun a s he hp hm hc =>
    Core.Exec.mono (fun _ hq => ⟨done_iff_ends.mpr hq.1, hq.2⟩) (h a s he hp hm hc)

end NoCompiler.ISA.AArch64.Typed
