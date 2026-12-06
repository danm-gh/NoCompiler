import NoCompiler.Core.Reach

/-
Functional equivalence over an arbitrary step relation (docs/specification/equivalence.md, "AArch64"): the
ISA-independent form of NoCompiler/Rel/Spec.lean. A machine gives a state type, a step relation
and its code region; nothing here mentions registers or instructions.

`Run step inD s s'`: a finished execution from `s` that steps only while inside the region
(`inD`) and stops at `s'`, the first state outside it.

`PartialEquiv`: from an entry state `s` satisfying `pre`, the left function starts in
`enterL s` and the right one in `enterR s` (the same machine state, the pc at each entry);
any two finished runs are related by `obs s`. With `Exec` of both sides (each terminates and
meets its specification), this is total equivalence (`equiv_of_exec`).

Part of the trusted base of a result stated with it: `Run` and `PartialEquiv` are definitions a
reader checks; the theorems are proved.
-/
namespace NoCompiler.Core

variable {σ : Type}

/-- A finished execution: steps inside the region until the first state outside it. -/
inductive Run (step : σ → σ → Prop) (inD : σ → Prop) : σ → σ → Prop
  | done {s : σ} : ¬ inD s → Run step inD s s
  | step {s s₁ s' : σ} : inD s → step s s₁ → Run step inD s₁ s' → Run step inD s s'

/-- Partial equivalence of two functions: from an entry state satisfying `pre`, every pair of
    finished runs (the left from `enterL s`, the right from `enterR s`) is related by `obs s`. -/
def PartialEquiv (stepL : σ → σ → Prop) (inL : σ → Prop) (stepR : σ → σ → Prop)
    (inR : σ → Prop) (enterL enterR : σ → σ) (pre : σ → Prop) (obs : σ → σ → σ → Prop) : Prop :=
  ∀ s sL sR, pre s → Run stepL inL (enterL s) sL → Run stepR inR (enterR s) sR → obs s sL sR

/-- Reuse a checked common-entry theorem for independently initialized executions.
    Each transport must explain every finished concrete run. The entry witness
    and observation implication may depend on both concrete initial states. -/
theorem transportEquiv {L R : Type}
    {runL runR : σ → σ → Prop} {enterL enterR : σ → σ}
    {pre : σ → Prop} {obs : σ → σ → σ → Prop}
    {concreteL : L → L → Prop} {concreteR : R → R → Prop}
    {related : L → R → Prop} {result : L → R → L → R → Prop}
    (checked : ∀ s l r, pre s → runL (enterL s) l → runR (enterR s) r → obs s l r)
    (bridge : ∀ l₀ r₀, related l₀ r₀ → ∃ s, pre s ∧
      ∃ matchesL : L → σ → Prop, ∃ matchesR : R → σ → Prop,
        (∀ l, concreteL l₀ l → ∃ a, runL (enterL s) a ∧ matchesL l a) ∧
        (∀ r, concreteR r₀ r → ∃ b, runR (enterR s) b ∧ matchesR r b) ∧
        (∀ l r a b, matchesL l a → matchesR r b → obs s a b → result l₀ r₀ l r))
    {l₀ : L} {r₀ : R} {l : L} {r : R}
    (entry : related l₀ r₀) (left : concreteL l₀ l) (right : concreteR r₀ r) :
    result l₀ r₀ l r := by
  obtain ⟨s, hs, _, _, liftL, liftR, reflect⟩ := bridge l₀ r₀ entry
  obtain ⟨a, ha, ma⟩ := liftL l left
  obtain ⟨b, hb, mb⟩ := liftR r right
  exact reflect l r a b ma mb (checked s a b hs ha hb)

namespace Run
variable {step : σ → σ → Prop} {inD : σ → Prop}

/-- Lift every concrete finished run through a step simulation. The domain
    equivalence preserves the stopping boundary in both directions. -/
theorem simulate {τ : Type} {concreteStep : τ → τ → Prop} {concreteIn : τ → Prop}
    {stateRel : τ → σ → Prop}
    (domain : ∀ c a, stateRel c a → (concreteIn c ↔ inD a))
    (advance : ∀ c c' a, concreteIn c → concreteStep c c' → stateRel c a →
      ∃ a', step a a' ∧ stateRel c' a')
    {c c' : τ} (run : Run concreteStep concreteIn c c') :
    ∀ a, stateRel c a → ∃ a', Run step inD a a' ∧ stateRel c' a' := by
  induction run with
  | done hf =>
    intro a hm
    exact ⟨a, .done (fun hd => hf ((domain _ _ hm).mpr hd)), hm⟩
  | step hd hs _ ih =>
    intro a hm
    obtain ⟨b, hab, hb⟩ := advance _ _ _ hd hs hm
    obtain ⟨b', tail, hb'⟩ := ih b hb
    exact ⟨b', .step ((domain _ _ hm).mp hd) hab tail, hb'⟩

/-- `Run` with its number of steps. -/
inductive N (step : σ → σ → Prop) (inD : σ → Prop) : Nat → σ → σ → Prop
  | done {s : σ} : ¬ inD s → N step inD 0 s s
  | step {n : Nat} {s s₁ s' : σ} : inD s → step s s₁ → N step inD n s₁ s' →
      N step inD (n + 1) s s'

theorem toN {s s' : σ} (h : Run step inD s s') : ∃ n, N step inD n s s' := by
  induction h with
  | done hf => exact ⟨0, .done hf⟩
  | step hd hs _ ih => obtain ⟨n, hn⟩ := ih; exact ⟨n + 1, .step hd hs hn⟩

theorem ofN {n : Nat} {s s' : σ} (h : N step inD n s s') : Run step inD s s' := by
  induction h with
  | done hf => exact .done hf
  | step hd hs _ ih => exact .step hd hs ih

/-- A run from a state outside the region has ended there. -/
theorem N.final {n : Nat} {s s' : σ} (h : N step inD n s s') (hf : ¬ inD s) : s' = s := by
  cases h with
  | done _ => rfl
  | step hd _ _ => exact absurd hd hf

end Run

/-- Finitely many steps inside the region. -/
inductive Steps (step : σ → σ → Prop) (inD : σ → Prop) : σ → σ → Prop
  | refl (s : σ) : Steps step inD s s
  | step {s s₁ s' : σ} : inD s → step s s₁ → Steps step inD s₁ s' → Steps step inD s s'

theorem Steps.trans {step : σ → σ → Prop} {inD : σ → Prop} {s t u : σ}
    (h1 : Steps step inD s t) (h2 : Steps step inD t u) : Steps step inD s u := by
  induction h1 with
  | refl => exact h2
  | step hd hs _ ih => exact .step hd hs (ih h2)

/-! ## With the unary guarantees -/

section
variable {step step' : σ → σ → Prop} {inD : σ → Prop} {Q : σ → Prop}

/-- `Exec` under a smaller step relation (e.g. one that checks a permission) gives a finished
    run of the larger one. -/
theorem Exec.run_exists (mono : ∀ s s', step' s s' → step s s') {s : σ}
    (h : Exec step' inD Q s) : ∃ s', Run step inD s s' ∧ Q s' := by
  unfold Exec at h
  induction h with
  | done hq => exact ⟨_, .done hq.1, hq.2⟩
  | step hd hex _ ih =>
    obtain ⟨s₁, h₁⟩ := hex
    obtain ⟨s', hr, hq⟩ := ih s₁ h₁
    exact ⟨s', .step hd (mono _ _ h₁) hr, hq⟩

/-- Every finished run of the larger relation ends where `Exec` promises, when a state that can
    take a smaller step takes only smaller steps (`restrict`; e.g. a deterministic machine whose
    smaller relation only adds a check on the state). -/
theorem Exec.run_all (restrict : ∀ s s₁ s', step' s s₁ → step s s' → step' s s') {s : σ}
    (h : Exec step' inD Q s) : ∀ s', Run step inD s s' → Q s' := by
  unfold Exec at h
  induction h with
  | done hq =>
    intro s' hr
    cases hr with
    | done _ => exact hq.2
    | step hd _ _ => exact absurd hd hq.1
  | step hd hex _ ih =>
    intro s' hr
    cases hr with
    | done hf => exact absurd hd hf
    | step _ hs hr' =>
      obtain ⟨s₁, h₁⟩ := hex
      exact ih _ (restrict _ _ _ h₁ hs) _ hr'

/-- **Total equivalence**, ISA-independently: two functions that terminate and meet their
    specifications (`Exec` of the smaller step relations, from the entry states), partially
    equivalent: from a state that enters both, both runs finish, meet their specifications, and
    every pair of finished runs is related by `obs`. -/
theorem equiv_of_exec {stepL stepL' stepR stepR' : σ → σ → Prop} {inL inR : σ → Prop}
    {enterL enterR : σ → σ} {pre : σ → Prop} {obs : σ → σ → σ → Prop}
    {QL QR : σ → σ → Prop}
    (monoL : ∀ s s', stepL' s s' → stepL s s') (restrictL : ∀ s s₁ s', stepL' s s₁ → stepL s s' → stepL' s s')
    (monoR : ∀ s s', stepR' s s' → stepR s s') (restrictR : ∀ s s₁ s', stepR' s s₁ → stepR s s' → stepR' s s')
    (hpe : PartialEquiv stepL inL stepR inR enterL enterR pre obs) (s : σ)
    (eL : Exec stepL' inL (QL s) (enterL s)) (eR : Exec stepR' inR (QR s) (enterR s)) (hpre : pre s) :
    (∃ sL sR, Run stepL inL (enterL s) sL ∧ Run stepR inR (enterR s) sR) ∧
    (∀ sL, Run stepL inL (enterL s) sL → QL s sL) ∧
    (∀ sR, Run stepR inR (enterR s) sR → QR s sR) ∧
    (∀ sL sR, Run stepL inL (enterL s) sL → Run stepR inR (enterR s) sR → obs s sL sR) := by
  obtain ⟨sL, hsL, _⟩ := Exec.run_exists monoL eL
  obtain ⟨sR, hsR, _⟩ := Exec.run_exists monoR eR
  exact ⟨⟨sL, sR, hsL, hsR⟩, Exec.run_all restrictL eL, Exec.run_all restrictR eR,
    fun _ _ h1 h2 => hpe s _ _ hpre h1 h2⟩

end

end NoCompiler.Core
