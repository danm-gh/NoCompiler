import NoCompiler.ISA.RV64.Typed.Guarantees
import NoCompiler.Typed.ExitPolicy

/-!
# How a typed RV64 run ends, under an explicit exit policy

`Ends pol`: returned (`Returned`), or `pol` allows exiting and the process exited (`Exited`).
The same names in `ISA.AArch64.Typed` and `ISA.Armv7EM.Typed` (`NoCompiler/Typed/ExitPolicy.lean`).
`Sig.spec` (`onExit := σ.exits.Allows`) is `Ends σ.exits`: `MeetsTotal.returnsOrExits`;
every signature gives `Ends .mayExit` (`MeetsTotal.ends`), one without `exits` also `.returns`.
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

/-- `Sig.spec`'s `Done` is `Ends σ.exits`: the signature's own policy. -/
theorem done_iff_ends {a s s'} : (σ.spec T).Done a s s' ↔ Ends T σ σ.exits a s s' := by
  simp only [Spec.Done, Ends, Returned, Exited, NoCompiler.Typed.Sig.spec]
  constructor
  · rintro (h | ⟨h1, h2⟩)
    · exact .inl h
    · exact .inr ⟨h2, h1⟩
  · rintro (h | ⟨h1, h2⟩)
    · exact .inl h
    · exact .inr ⟨h2, h1⟩

theorem MeetsTotalWith.mono {p q : ExitPolicy} (hpq : p ≤ q)
    (h : MeetsTotalWith c D entry T σ p) : MeetsTotalWith c D entry T σ q :=
  fun a s he hp => Exec.mono (fun _ => Ends.mono hpq) (h a s he hp)

theorem MeetsPartialWith.mono {p q : ExitPolicy} (hpq : p ≤ q)
    (h : MeetsPartialWith c D entry T σ p) : MeetsPartialWith c D entry T σ q :=
  fun a s he hp n => ReachP.mono (fun _ hq => ⟨hq.1, Ends.mono hpq hq.2⟩) (h a s he hp n)

theorem MeetsTotalWith.toPartial {p : ExitPolicy} (h : MeetsTotalWith c D entry T σ p) :
    MeetsPartialWith c D entry T σ p :=
  fun a s he hp => ReachP.of_reach (h a s he hp)

/-- What the checker proves, with the exit policy explicit: the signature's own (`σ.exits`;
    `returns` unless the signature says `exits`). -/
theorem MeetsTotal.returnsOrExits (h : MeetsTotal c D entry T σ) :
    MeetsTotalWith c D entry T σ σ.exits :=
  fun a s he hp => Exec.mono (fun _ => done_iff_ends.mp) (h a s he hp)

/-- The statement shared by every signature: return, or end the process. -/
theorem MeetsTotal.ends (h : MeetsTotal c D entry T σ) : MeetsTotalWith c D entry T σ .mayExit :=
  (MeetsTotal.returnsOrExits h).mono (ExitPolicy.le_mayExit _)

/-- A signature without `exits`: every run returns. -/
theorem MeetsTotal.returns (h : MeetsTotal c D entry T σ) (hr : σ.exits = .returns) :
    MeetsTotalWith c D entry T σ .returns :=
  hr ▸ MeetsTotal.returnsOrExits h

theorem MeetsPartial.returnsOrExits (h : MeetsPartial c D entry T σ) :
    MeetsPartialWith c D entry T σ σ.exits :=
  fun a s he hp n => ReachP.mono (fun _ hq => ⟨hq.1, done_iff_ends.mp hq.2⟩) (h a s he hp n)

theorem MeetsPartial.ends (h : MeetsPartial c D entry T σ) :
    MeetsPartialWith c D entry T σ .mayExit :=
  (MeetsPartial.returnsOrExits h).mono (ExitPolicy.le_mayExit _)

/-- Conversely, `Ends σ.exits` is `MeetsTotal`. -/
theorem MeetsTotalWith.meetsTotal (h : MeetsTotalWith c D entry T σ σ.exits) :
    MeetsTotal c D entry T σ :=
  fun a s he hp => Exec.mono (fun _ => done_iff_ends.mpr) (h a s he hp)

end NoCompiler.ISA.RV64.Typed
