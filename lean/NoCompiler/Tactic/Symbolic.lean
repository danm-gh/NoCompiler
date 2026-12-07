import NoCompiler.Rel.Symbolic.HandGoal
import NoCompiler.Tactic.Safe

/-!
# Tactics for residual goals

The goals `nocompiler_safe … assuming` and `nocompiler_equiv … assuming` leave, and the
tactics that close them:

* typed residuals (`Query.Valid`, named `residual_i`): integer arithmetic over the valuation
  `ι : Var → Int` after `nocompiler_residual_norm`; `omega` closes the linear ones; others need a
  lemma (`Int.emod_emod_of_dvd`, …) or a proof by hand.
* relational residuals (`Rel.HandGoal`, named `residual_i`): `goal_unfold` introduces the
  environment `ρ` and the literals `h` as facts about machine words; then `bv_omega`
  (kernel), `bv_decide` (native: `Lean.ofReduceBool`), or a proof by hand.
-/
