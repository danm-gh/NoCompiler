import NoCompiler.ISA.Armv7EM.Typed.Guarantees
import NoCompiler.Typed.ExitPolicy

/-!
# How a typed ARMv7E-M run ends, under an explicit exit policy

The names of `NoCompiler/ISA/RV64/Typed/Exit.lean` on ARMv7E-M. Bare metal: there is no process
to end, so `Exited` is `False` and `Ends pol` is `Returned` for every policy. `Armv7em.Spec.Done`
is `Ends .returns`: `MeetsTotal.returns`; with `MeetsTotalWith.mono`, also `.mayExit`
(`MeetsTotal.ends`), the statement the three ISAs share. A halted core is not an exit: a run
that halts does not meet either policy.
-/
namespace NoCompiler.ISA.Armv7EM.Typed

open NoCompiler.Typed (ExitPolicy)

variable (prof : Armv7em.Profile) (c : Armv7em.Code) (D : Armv7em.Dom32)
  (entry : Armv7em.Addr32) (T : Armv7em.TokEnv32) (σ : NoCompiler.Typed.Sig)

/-- The run returned: running, at `lr & ~1`, IT state clear, callee-saved registers preserved,
    the exit conditions. -/
def Returned (a : NoCompiler.Typed.Val × Armv7em.TokFp32) (s s' : Armv7em.State) : Prop :=
  s'.halted = false ∧ s'.pc = Armv7em.returnPc (s.reg Armv7em.Reg4.lr) ∧ s'.itState = 0#8 ∧
    Armv7em.Preserved s s' ∧ (Armv7em.Sig32.spec σ T).post a s s'

/-- The run ended the process: never, on bare metal. -/
def Exited (_ : Armv7em.State) : Prop := False

/-- How a run ends under the policy `pol`. -/
def Ends (pol : ExitPolicy) (a : NoCompiler.Typed.Val × Armv7em.TokFp32) (s s' : Armv7em.State) :
    Prop :=
  Returned T σ a s s' ∨ (pol.Allows ∧ Exited s')

/-- ⟦σ⟧, total, with the memory frame, under the exit policy `pol`. -/
def MeetsTotalWith (pol : ExitPolicy) : Prop :=
  ∀ a s, Armv7em.Entry D entry s → (Armv7em.Sig32.spec σ T).pre a s →
    Armv7em.Protected c ((Armv7em.Sig32.spec σ T).perm a s) →
    Armv7em.Exec prof c ((Armv7em.Sig32.spec σ T).perm a s) D
      (fun s' => Ends T σ pol a s s' ∧
        Armv7em.Frame ((Armv7em.Sig32.spec σ T).perm a s) s.mem s'.mem) s

/-- ⟦σ⟧ with the frame, without termination, under the exit policy `pol`. -/
def MeetsPartialWith (pol : ExitPolicy) : Prop :=
  ∀ a s, Armv7em.Entry D entry s → (Armv7em.Sig32.spec σ T).pre a s →
    Armv7em.Protected c ((Armv7em.Sig32.spec σ T).perm a s) →
    Armv7em.ExecP prof c ((Armv7em.Sig32.spec σ T).perm a s) D
      (fun s' => Ends T σ pol a s s' ∧
        Armv7em.Frame ((Armv7em.Sig32.spec σ T).perm a s) s.mem s'.mem) s

variable {prof c D entry T σ}

theorem Ends.mono {p q : ExitPolicy} (hpq : p ≤ q) {a s s'} (h : Ends T σ p a s s') :
    Ends T σ q a s s' :=
  h.imp_right fun ⟨hp, hx⟩ => ⟨hpq hp, hx⟩

/-- `Armv7em.Spec.Done` is `Ends .returns`. -/
theorem done_iff_ends {a s s'} :
    (Armv7em.Sig32.spec σ T).Done a s s' ↔ Ends T σ .returns a s s' := by
  simp only [Armv7em.Spec.Done, Ends, Returned, ExitPolicy.not_allows_returns, false_and,
    or_false]

theorem MeetsTotalWith.mono {p q : ExitPolicy} (hpq : p ≤ q)
    (h : MeetsTotalWith prof c D entry T σ p) : MeetsTotalWith prof c D entry T σ q :=
  fun a s he hp hc => Core.Exec.mono (fun _ hq => ⟨Ends.mono hpq hq.1, hq.2⟩) (h a s he hp hc)

theorem MeetsPartialWith.mono {p q : ExitPolicy} (hpq : p ≤ q)
    (h : MeetsPartialWith prof c D entry T σ p) : MeetsPartialWith prof c D entry T σ q :=
  fun a s he hp hc n =>
    Core.ReachP.mono (fun _ hq => ⟨hq.1, Ends.mono hpq hq.2.1, hq.2.2⟩) (h a s he hp hc n)

/-- What the checker proves, with the exit policy explicit: every run returns. -/
theorem MeetsTotal.returns (h : MeetsTotal prof c D entry T σ) :
    MeetsTotalWith prof c D entry T σ .returns :=
  fun a s he hp hc => Core.Exec.mono (fun _ hq => ⟨done_iff_ends.mp hq.1, hq.2⟩) (h a s he hp hc)

theorem MeetsPartial.returns (h : MeetsPartial prof c D entry T σ) :
    MeetsPartialWith prof c D entry T σ .returns :=
  fun a s he hp hc n =>
    Core.ReachP.mono (fun _ hq => ⟨hq.1, done_iff_ends.mp hq.2.1, hq.2.2⟩) (h a s he hp hc n)

/-- The statement shared with RV64 and AArch64: return, or end the process. -/
theorem MeetsTotal.ends (h : MeetsTotal prof c D entry T σ) :
    MeetsTotalWith prof c D entry T σ .mayExit :=
  (MeetsTotal.returns h).mono (ExitPolicy.le_mayExit _)

theorem MeetsPartial.ends (h : MeetsPartial prof c D entry T σ) :
    MeetsPartialWith prof c D entry T σ .mayExit :=
  (MeetsPartial.returns h).mono (ExitPolicy.le_mayExit _)

/-- Conversely, `Ends .returns` is `MeetsTotal`. -/
theorem MeetsTotalWith.meetsTotal (h : MeetsTotalWith prof c D entry T σ .returns) :
    MeetsTotal prof c D entry T σ :=
  fun a s he hp hc => Core.Exec.mono (fun _ hq => ⟨done_iff_ends.mpr hq.1, hq.2⟩) (h a s he hp hc)

end NoCompiler.ISA.Armv7EM.Typed
