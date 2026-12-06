import NoCompiler.Typed.Sem
import NoCompiler.Core.Reach

/-
The partial meaning of a signature :
a `partial` function promises everything a total one does except termination. Every run
stays in the function and faults never, as long as it runs; if it ends (returns to `ra` or
ends the process), the exit conditions hold.

Step-indexed: `ReachP c P D Q n s` says the first `n` steps from `s` are safe and every state
among them where the run stops has `Q`. `ExecP` is that for every `n`. A total proof gives a
partial one (`ReachP.of_reach`, `Meets.toP`), so a partial function may call total ones, and
partial ones through `VerifiedImgP.call`.

Part of the trusted base: what a checked `partial` function guarantees is `MeetsP`.
-/
namespace NoCompiler

/-- A state can continue in the region only while the process is running. -/
def LiveIn (D : Dom) (s : State) : Prop := D.mem s.pc ∧ s.exit = none

theorem final_iff_not_liveIn {D : Dom} {s : State} : Final D s ↔ ¬ LiveIn D s := by
  by_cases hd : D.mem s.pc <;> simp [Final, LiveIn, hd]

theorem Step.liveIn {c : Code} {P : Perm} {D : Dom} {s s' : State}
    (h : Step c P s s') (hd : D.mem s.pc) : LiveIn D s := by
  obtain ⟨_, _, _, hx⟩ := h.instrOk
  exact ⟨hd, hx⟩

/-- The first `n` steps from `s` stay in `D`, take a step allowed by `P` whenever they have
    not stopped, and stop only where `Q` holds. -/
abbrev ReachP (c : Code) (P : Perm) (D : Dom) (Q : State → Prop) : Nat → State → Prop :=
  Core.ReachP (Step c P) (fun s => D.mem s.pc) Q

/-- Partial execution: every prefix of every run is safe, and where it leaves `D` (or ends
    the process) `Q` holds. -/
def ExecP (c : Code) (P : Perm) (D : Dom) (Q : State → Prop) (s : State) : Prop :=
  ∀ n, ReachP c P D (fun s => Final D s ∧ Q s) n s

/-- `VerifiedImg` without termination. -/
def VerifiedImgP {α : Type} (c : Code) (D : Dom) (entry : Word) (sp : Spec α) : Prop :=
  ∀ a s, Entry D entry s → sp.pre a s → ExecP c (sp.perm a s) D (sp.Done a s) s

namespace ReachP
variable {c : Code} {P : Perm} {D : Dom}

theorem toCore {Q : State → Prop} {n s} (h : ReachP c P D Q n s) :
    Core.ReachP (Step c P) (LiveIn D) Q n s := by
  induction h with
  | zero => exact .zero
  | done hq => exact .done hq
  | step hd hex _ ih =>
    obtain ⟨t, ht⟩ := hex
    exact .step (ht.liveIn hd) ⟨t, ht⟩ ih

theorem ofCore {Q : State → Prop} {n s} (h : Core.ReachP (Step c P) (LiveIn D) Q n s) :
    ReachP c P D Q n s := by
  induction h with
  | zero => exact .zero
  | done hq => exact .done hq
  | step hd hex _ ih => exact .step hd.1 hex ih

theorem iff_core {Q : State → Prop} {n s} :
    ReachP c P D Q n s ↔ Core.ReachP (Step c P) (LiveIn D) Q n s :=
  ⟨toCore, ofCore⟩

theorem mono {Q Q' : State → Prop} (hq : ∀ s, Q s → Q' s) {n s} (h : ReachP c P D Q n s) :
    ReachP c P D Q' n s :=
  ofCore (h.toCore.mono hq)

/-- A total run gives every prefix. -/
theorem of_reach {Q : State → Prop} {s} (h : Reach c P D Q s) : ∀ n, ReachP c P D Q n s := by
  induction h with
  | done hq => intro n; cases n with
    | zero => exact .zero
    | succ n => exact .done hq
  | step hd hex _ ih => intro n; cases n with
    | zero => exact .zero
    | succ n => exact .step hd hex (fun s' h' => ih s' h' n)

/-- Sequential composition into the caller, using at most the remaining fuel. -/
theorem bind_le {P₁ P₂ : Perm} {D₁ D₂ : Dom} {Q₁ Q₂ : State → Prop} {n s}
    (h : ReachP c P₁ D₁ Q₁ n s) (hP : P₁.le P₂) (hD : D₁.sub D₂)
    (k : ∀ m ≤ n, ∀ s', Q₁ s' → ReachP c P₂ D₂ Q₂ m s') : ReachP c P₂ D₂ Q₂ n s :=
  ofCore <| (Rel.rv64Target.liftPrefix hD hP h.toCore).bind
    fun m hm s' hq => (k m hm s' hq).toCore

/-- Sequential composition into a larger region and permission. -/
theorem bind {P₁ P₂ : Perm} {D₁ D₂ : Dom} {Q₁ Q₂ : State → Prop} {n s}
    (h : ReachP c P₁ D₁ Q₁ n s) (hP : P₁.le P₂) (hD : D₁.sub D₂)
    (k : ∀ m s', Q₁ s' → ReachP c P₂ D₂ Q₂ m s') : ReachP c P₂ D₂ Q₂ n s :=
  h.bind_le hP hD (fun m _ => k m)

/-- Carry an invariant of every step into the goal. -/
theorem inv {Q I : State → Prop} (hI : ∀ u u', I u → Step c P u u' → I u') {n s}
    (h : ReachP c P D Q n s) (hs : I s) : ReachP c P D (fun u => Q u ∧ I u) n s := by
  induction h with
  | zero => exact .zero
  | done hq => exact .done ⟨hq, hs⟩
  | step hd hex _ ih => exact .step hd hex (fun s' h' => ih s' h' (hI _ _ hs h'))

/-- Memory outside the writable bytes is unchanged where the run stops. -/
theorem frame {Q : State → Prop} {n s} (h : ReachP c P D Q n s) :
    ReachP c P D (fun u => Q u ∧ ∀ x, ¬ P.writable x → u.mem x = s.mem x) n s :=
  inv (I := fun u => ∀ x, ¬ P.writable x → u.mem x = s.mem x)
    (fun _ _ hu hs x hx => (hs.frame x hx).trans (hu x hx)) h (fun _ _ => rfl)

/-- Step over one instruction other than ECALL. -/
theorem exec_step {Q : State → Prop} {n : Nat} {s s₁ : State} {i : Instr}
    (hd : D.mem s.pc) (hx : s.exit = none) (hi : c.instr s.pc = some i) (hok : InstrOk P i s)
    (hs : exec i s = some s₁) (h : ReachP c P D Q n s₁) : ReachP c P D Q (n + 1) s := by
  refine .step hd ⟨s₁, .exec hx hi hok hs⟩ (fun s' h' => ?_)
  cases h' with
  | exec _ hi' _ hx' => rw [hi] at hi'; cases hi'; rw [hs] at hx'; cases hx'; exact h
  | sys _ hi' _ _ => rw [hi] at hi'; cases hi'; exact absurd hs (by simp [exec_ecall])

/-- Step over an ECALL: every outcome the environment allows has to continue. -/
theorem sys_step {Q : State → Prop} {n : Nat} {s : State}
    (hd : D.mem s.pc) (hx : s.exit = none) (hi : c.instr s.pc = some .ecall) (hok : SysOk P s)
    (hex : ∃ s', Sys s s') (h : ∀ s', Sys s s' → ReachP c P D Q n s') :
    ReachP c P D Q (n + 1) s := by
  obtain ⟨s₁, h₁⟩ := hex
  refine .step hd ⟨s₁, .sys hx hi hok h₁⟩ (fun s' h' => ?_)
  cases h' with
  | exec _ hi' _ hx' => rw [hi] at hi'; cases hi'; simp [exec_ecall] at hx'
  | sys _ _ _ hy => exact h _ hy

end ReachP

theorem ExecP.iff_core {c : Code} {P : Perm} {D : Dom} {Q : State → Prop} {s : State} :
    ExecP c P D Q s ↔ Core.ExecP (Step c P) (LiveIn D) Q s :=
  ⟨fun h n => (h n).toCore.mono (fun _ ⟨hf, hq⟩ => ⟨final_iff_not_liveIn.mp hf, hq⟩),
   fun h n => ReachP.ofCore ((h n).mono (fun _ ⟨hf, hq⟩ => ⟨final_iff_not_liveIn.mpr hf, hq⟩))⟩

section Adequacy
variable {c : Code} {P : Perm} {D : Dom} {Q : State → Prop}

/-- The partial guarantee and loaded image persist along each finite machine run. -/
theorem ExecP.hw_run {s t : State} (h : ExecP c P D Q s) (hl : c.Loaded s.mem)
    (hp : Protected c P) (hr : HwRun D s t) : ExecP c P D Q t ∧ c.Loaded t.mem := by
  induction hr with
  | refl => exact ⟨h, hl⟩
  | @step s s₁ t hd hs _ ih =>
    have advance (n : Nat) : Step c P s s₁ ∧ ReachP c P D (fun v => Final D v ∧ Q v) n s₁ := by
      cases h (n + 1) with
      | done hf =>
        rcases hf.1 with hf | hf
        · exact absurd hd hf
        · cases hs <;> contradiction
      | step _ hex hall =>
        obtain ⟨u, hu⟩ := hex
        have ht := hs.toStep hl hu
        exact ⟨ht, hall _ ht⟩
    exact ih (fun n => (advance n).2) ((advance 0).1.loaded hp hl)

/-- Every live state reached by the machine can step, and every machine step is permitted. -/
theorem ExecP.hw_safe {s t : State} (h : ExecP c P D Q s) (hl : c.Loaded s.mem)
    (hp : Protected c P) (hb : aligned c.base 4) (hr : HwRun D s t) (ht : LiveIn D t) :
    (∃ t', HwStep t t') ∧ ∀ t', HwStep t t' → Step c P t t' := by
  obtain ⟨h, hl⟩ := h.hw_run hl hp hr
  cases h 1 with
  | done hf => exact (final_iff_not_liveIn.mp hf.1 ht).elim
  | step _ hex _ =>
    obtain ⟨u, hu⟩ := hex
    exact ⟨⟨u, hu.toHw hl hb⟩, fun _ hs => hs.toStep hl hu⟩

/-- Every finite machine run that leaves the region or exits satisfies the postcondition. -/
theorem ExecP.hw_final {s t : State} (h : ExecP c P D Q s) (hl : c.Loaded s.mem)
    (hp : Protected c P) (hr : HwRun D s t) (hf : Final D t) : Q t := by
  cases (h.hw_run hl hp hr).1 1 with
  | done hq => exact hq.2
  | step hd hex _ =>
    obtain ⟨u, hu⟩ := hex
    exact (final_iff_not_liveIn.mp hf (hu.liveIn hd)).elim

end Adequacy

variable {c : Code} {α : Type}

/-- A total proof is a partial one. -/
theorem VerifiedImg.toP {D : Dom} {entry : Word} {sp : Spec α} (h : VerifiedImg c D entry sp) :
    VerifiedImgP c D entry sp :=
  fun a s he hpre => ReachP.of_reach (h a s he hpre)

/-- The partial signature's machine guarantee under the loaded-image assumptions. -/
theorem VerifiedImgP.hw {D : Dom} {entry : Word} {sp : Spec α} (h : VerifiedImgP c D entry sp)
    (a : α) (s : State) (he : Entry D entry s) (hpre : sp.pre a s) (hl : c.Loaded s.mem)
    (hp : Protected c (sp.perm a s)) (hb : aligned c.base 4) :
    (∀ t, HwRun D s t → LiveIn D t →
      (∃ t', HwStep t t') ∧ ∀ t', HwStep t t' → Step c (sp.perm a s) t t') ∧
    (∀ t, HwRun D s t → Final D t → sp.Done a s t) :=
  ⟨fun _ hr ht => (h a s he hpre).hw_safe hl hp hb hr ht,
   fun _ hr hf => (h a s he hpre).hw_final hl hp hr hf⟩

/-- The frame property of a partially verified function. -/
theorem VerifiedImgP.frame {D : Dom} {entry : Word} {sp : Spec α} (h : VerifiedImgP c D entry sp)
    (a : α) (s : State) (he : Entry D entry s) (hpre : sp.pre a s) (n : Nat) :
    ReachP c (sp.perm a s) D
      (fun s' => (Final D s' ∧ sp.Done a s s') ∧
        ∀ x, ¬ (sp.perm a s).writable x → s'.mem x = s.mem x) n s :=
  (h a s he hpre n).frame

/-- The call rule for partial callers: inside a caller with region `D` and permission `P`, a
    call to a (partially) verified function continues from every way the callee can end. -/
theorem VerifiedImgP.call {Dg D : Dom} {entry : Word} {sp : Spec α} {P : Perm}
    {Q : State → Prop} {s : State} (hg : VerifiedImgP c Dg entry sp) (a : α)
    (he : Entry Dg entry s) (hpre : sp.pre a s) (hD : Dg.sub D) (hP : (sp.perm a s).le P)
    (k : ∀ m s', sp.Done a s s' → (∀ x, ¬ (sp.perm a s).writable x → s'.mem x = s.mem x) →
      ReachP c P D Q m s') (n : Nat) : ReachP c P D Q n s :=
  ReachP.bind (hg.frame a s he hpre n) (sp.callContract_holds a he hP).loans hD
    (fun m s' ⟨⟨_, hd⟩, hm⟩ => k m s' hd hm)

namespace Typed

/-- ⟦σ⟧, partial: the function at `entry` meets its signature except for termination. -/
def MeetsP (c : Code) (D : Dom) (entry : Word) (T : TokEnv) (σ : Sig) : Prop :=
  VerifiedImgP c D entry (σ.spec T)

theorem Meets.toP {c : Code} {D : Dom} {entry : Word} {T : TokEnv} {σ : Sig}
    (h : Meets c D entry T σ) : MeetsP c D entry T σ := VerifiedImg.toP h

end Typed

end NoCompiler
