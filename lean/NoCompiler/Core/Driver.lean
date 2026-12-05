import NoCompiler.Core.Reach
import NoCompiler.Core.Rank

/-
The program-point driver shared by the typed checkers of every ISA.

A checker annotates program points; a point `b` holds at a state `s` (`At b s`) when `s` is at
that point with the point's annotation true. Soundness of the whole function is then one rule:
if from every point the run reaches the goal or another point of smaller rank (`Core.Rank`: loops
by their measures, then the distance to the end), every point reaches the goal. Without
termination (`partial`), no rank is needed: every prefix from a point is safe (`ReachP`).

Generic over the step relation, the region and what holds at a point; nothing here mentions
instructions, registers or capabilities.
-/
namespace NoCompiler.Core

variable {σ : Type} {step : σ → σ → Prop} {inD : σ → Prop}

/-- The total driver: points ranked by `rk`, each reaching `Q` or a point of smaller rank. -/
theorem Reach.points {β : Type} (rk : β → List Nat) (At : β → σ → Prop) {Q : σ → Prop}
    (h : ∀ b s, At b s →
      Reach step inD (fun s' => Q s' ∨ ∃ b', At b' s' ∧ RankLt (rk b') (rk b)) s) :
    ∀ b s, At b s → Reach step inD Q s :=
  Reach.wf (InvImage.wf rk rankLt_wf) At h

/-- The partial driver: from every point, one step inside the region, and every prefix after it
    reaches `Q` or a point. -/
theorem ReachP.points {β : Type} (At : β → σ → Prop) {Q : σ → Prop}
    (h : ∀ b s, At b s → inD s ∧ (∃ s', step s s') ∧
      ∀ s', step s s' → ∀ m, ReachP step inD (fun u => Q u ∨ ∃ b', At b' u) m s') :
    ∀ n b s, At b s → ReachP step inD Q n s := fun n b s hs =>
  ReachP.cycle (fun s => ∃ b, At b s) (fun s ⟨b, hb⟩ => h b s hb) n s ⟨b, hs⟩

end NoCompiler.Core
