/-
The program logic over an arbitrary step relation: `Reach` and `Exec` of NoCompiler/Step.lean
with the machine abstracted away (docs/typed/decisions.md, A64-6). A machine gives a state type, a step
relation (which already says what accesses are allowed) and where the code region is; nothing
here mentions registers or instructions.

`Reach step inD Q s`: every run from `s` reaches a state satisfying `Q`, stepping only inside
the region (`inD`), never stuck there, and terminating (the relation is inductive).

Part of the trusted base of a result stated with it: `Reach` and `Exec` are definitions a
reader checks; the theorems are proved.
-/
namespace NoCompiler.Core

variable {σ : Type} (step : σ → σ → Prop) (inD : σ → Prop)

inductive Reach (Q : σ → Prop) : σ → Prop
  | done {s : σ} : Q s → Reach Q s
  | step {s : σ} : inD s → (∃ s', step s s') → (∀ s', step s s' → Reach Q s') → Reach Q s

/-- Run inside the region until the first state outside it; `Q` holds there. -/
def Exec (Q : σ → Prop) (s : σ) : Prop := Reach step inD (fun s => ¬ inD s ∧ Q s) s

namespace Reach
variable {step inD}

theorem mono {Q Q' : σ → Prop} (hq : ∀ s, Q s → Q' s) {s} (h : Reach step inD Q s) :
    Reach step inD Q' s := by
  induction h with
  | done hq' => exact .done (hq _ hq')
  | step hd hex _ ih => exact .step hd hex ih

theorem trans {Q₁ Q₂ : σ → Prop} {s} (h : Reach step inD Q₁ s)
    (k : ∀ s', Q₁ s' → Reach step inD Q₂ s') : Reach step inD Q₂ s := by
  induction h with
  | done hq => exact k _ hq
  | step hd hex _ ih => exact .step hd hex ih

/-- One step: the state is in the region, can step, and every successor reaches `Q`. -/
theorem one {Q : σ → Prop} {s} (hd : inD s) (hex : ∃ s', step s s')
    (h : ∀ s', step s s' → Q s') : Reach step inD Q s :=
  .step hd hex (fun s' h' => .done (h s' h'))

/-- The rank rule: states carrying data `a` with `G a s`, each of which reaches `Q` or a state
    `G a' s'` of smaller rank. Loops are the special case of a measure; the checker's ranks are
    lexicographic over the code's loop structure. -/
theorem wf {α : Type} {r : α → α → Prop} (hwf : WellFounded r) {Q : σ → Prop}
    (G : α → σ → Prop)
    (h : ∀ a s, G a s → Reach step inD (fun s' => Q s' ∨ ∃ a', G a' s' ∧ r a' a) s) :
    ∀ a s, G a s → Reach step inD Q s := by
  intro a
  induction a using hwf.induction with
  | _ a ih =>
    intro s hs
    refine trans (h a s hs) ?_
    rintro s' (hq | ⟨a', hg, hr⟩)
    · exact .done hq
    · exact ih a' hr s' hg

/-- A run seen from a bigger region under a bigger step relation: a callee's run, from its
    caller (whose domain holds the callee's and whose permission holds the callee's). Every
    successor under the bigger relation is one under the smaller where that one can step
    (`hdet`: a deterministic machine whose steps differ only in what they allow). -/
theorem lift {step' : σ → σ → Prop} {inD' : σ → Prop} {Q : σ → Prop} {s : σ}
    (h : Reach step inD Q s) (hD : ∀ s, inD s → inD' s) (hs : ∀ s s', step s s' → step' s s')
    (hdet : ∀ s s', inD s → (∃ s1, step s s1) → step' s s' → step s s') :
    Reach step' inD' Q s := by
  induction h with
  | done hq => exact .done hq
  | step hd hex _ ih =>
    obtain ⟨s1, h1⟩ := hex
    exact .step (hD _ hd) ⟨s1, hs _ _ h1⟩ (fun s' h' => ih s' (hdet _ _ hd ⟨s1, h1⟩ h'))

end Reach

namespace Exec
variable {step inD}

theorem mono {Q Q' : σ → Prop} (hq : ∀ s, Q s → Q' s) {s} (h : Exec step inD Q s) :
    Exec step inD Q' s := Reach.mono (fun _ ⟨hf, h⟩ => ⟨hf, hq _ h⟩) h

end Exec

/-! ### Without termination (`partial`) -/

/-- Step-indexed: the first `n` steps from `s` stay in the region, can always step, and stop
    only where `Q` holds. -/
inductive ReachP (Q : σ → Prop) : Nat → σ → Prop
  | zero {s : σ} : ReachP Q 0 s
  | done {n : Nat} {s : σ} : Q s → ReachP Q (n + 1) s
  | step {n : Nat} {s : σ} : inD s → (∃ s', step s s') → (∀ s', step s s' → ReachP Q n s') →
      ReachP Q (n + 1) s

/-- Every prefix of every run from `s` is safe, and where it leaves the region `Q` holds. -/
def ExecP (Q : σ → Prop) (s : σ) : Prop := ∀ n, ReachP step inD (fun s => ¬ inD s ∧ Q s) n s

namespace ReachP
variable {step inD}

theorem mono {Q Q' : σ → Prop} (hq : ∀ s, Q s → Q' s) {n : Nat} {s : σ}
    (h : ReachP step inD Q n s) : ReachP step inD Q' n s := by
  induction h with
  | zero => exact .zero
  | done h => exact .done (hq _ h)
  | step hd hex _ ih => exact .step hd hex ih

/-- A shorter prefix. -/
theorem le {Q : σ → Prop} {n : Nat} {s : σ} (h : ReachP step inD Q n s) :
    ∀ {m}, m ≤ n → ReachP step inD Q m s := by
  induction h with
  | zero => intro m hm; rw [Nat.le_zero.1 hm]; exact .zero
  | done h => intro m _; cases m with
    | zero => exact .zero
    | succ m => exact .done h
  | step hd hex _ ih => intro m hm; cases m with
    | zero => exact .zero
    | succ m => exact .step hd hex (fun s' h' => ih s' h' (by omega))

theorem of_reach {Q : σ → Prop} {s : σ} (h : Reach step inD Q s) : ∀ n, ReachP step inD Q n s := by
  induction h with
  | done hq => intro n; cases n with
    | zero => exact .zero
    | succ n => exact .done hq
  | step hd hex _ ih => intro n; cases n with
    | zero => exact .zero
    | succ n => exact .step hd hex (fun s' h' => ih s' h' n)

/-- `Q s` gives every prefix. -/
theorem of_done {Q : σ → Prop} {s : σ} (h : Q s) : ∀ n, ReachP step inD Q n s :=
  of_reach (.done h)

/-- Sequential composition: the rest of the prefix from where `Q₁` holds. -/
theorem bind {Q₁ Q₂ : σ → Prop} {n : Nat} {s : σ} (h : ReachP step inD Q₁ n s)
    (k : ∀ m ≤ n, ∀ s', Q₁ s' → ReachP step inD Q₂ m s') : ReachP step inD Q₂ n s := by
  induction h with
  | zero => exact .zero
  | @done n s hq => exact k _ (Nat.le_refl _) _ hq
  | @step n s hd hex _ ih =>
    exact .step hd hex (fun s' h' => ih s' h' (fun m hm => k m (by omega)))

/-- As `Reach.lift`. -/
theorem lift {step' : σ → σ → Prop} {inD' : σ → Prop} {Q : σ → Prop} {n : Nat} {s : σ}
    (h : ReachP step inD Q n s) (hD : ∀ s, inD s → inD' s) (hs : ∀ s s', step s s' → step' s s')
    (hdet : ∀ s s', inD s → (∃ s1, step s s1) → step' s s' → step s s') :
    ReachP step' inD' Q n s := by
  induction h with
  | zero => exact .zero
  | done hq => exact .done hq
  | step hd hex _ ih =>
    obtain ⟨s1, h1⟩ := hex
    exact .step (hD _ hd) ⟨s1, hs _ _ h1⟩ (fun s' h' => ih s' (hdet _ _ hd ⟨s1, h1⟩ h'))

/-- The invariant rule without a measure: states with `G`, each in the region, able to step,
    and every successor reaching `Q` or `G` (for every prefix), reach `Q` for every prefix. -/
theorem cycle {Q : σ → Prop} (G : σ → Prop)
    (h : ∀ s, G s → inD s ∧ (∃ s', step s s') ∧
      ∀ s', step s s' → ∀ m, ReachP step inD (fun u => Q u ∨ G u) m s') :
    ∀ n s, G s → ReachP step inD Q n s := by
  intro n
  induction n with
  | zero => intro s _; exact .zero
  | succ n ih =>
    intro s hs
    obtain ⟨hd, hex, hk⟩ := h s hs
    refine .step hd hex (fun s' h' => (hk s' h' n).bind (fun m hm u hu => ?_))
    rcases hu with hq | hg
    · exact of_done hq m
    · exact (ih u hg).le hm

end ReachP

end NoCompiler.Core
