/-
The program logic over an arbitrary step relation: `Reach` and `Exec` of NoCompiler/Step.lean
with the machine abstracted away (ARM_LOG.md, design 2). A machine gives a state type, a step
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

end NoCompiler.Core
