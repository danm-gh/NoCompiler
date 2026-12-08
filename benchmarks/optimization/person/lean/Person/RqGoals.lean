import Person.RqFastL4Defs
import Person.RqBv

/-!
# person requant, fast candidate: the path checker's goals, by `bv_decide`

`nocompiler equiv prove requant_orig.s:rq requant_fast.s:rq` (person's GCC requant against the fast
candidate, signature ranges `-2^31 ≤ x, m < 2^31`, `-31 ≤ s ≤ 31`) leaves twelve goals the path
checker does not decide (`hg_slow_1`, `hg_goal_2` … `hg_goal_12`, generated in
`Person.RqFastL4Defs`). Each is a `HandGoal`: no environment satisfies the path's literals
together with the negated equality of the two results. All twelve go through one tactic,
`rq_bv` (`Person.RqBv`): no case split on the shift amount, no per-goal proof.

Axioms: besides the standard ones, `bv_decide`'s native axioms (`<theorem>._native.bv_decide.ax_…`:
the SAT certificate is checked by compiled code, i.e. the Lean compiler is trusted).
-/

open NoCompiler NoCompiler.Rel Person.RqFastL4

set_option maxRecDepth 100000

namespace Person.RqGoals

theorem slow_1 : HandGoal hg_slow_1 := by unfold hg_slow_1; rq_bv
theorem goal_2 : HandGoal hg_goal_2 := by unfold hg_goal_2; rq_bv
theorem goal_3 : HandGoal hg_goal_3 := by unfold hg_goal_3; rq_bv
theorem goal_4 : HandGoal hg_goal_4 := by unfold hg_goal_4; rq_bv
theorem goal_5 : HandGoal hg_goal_5 := by unfold hg_goal_5; rq_bv
theorem goal_6 : HandGoal hg_goal_6 := by unfold hg_goal_6; rq_bv
theorem goal_7 : HandGoal hg_goal_7 := by unfold hg_goal_7; rq_bv
theorem goal_8 : HandGoal hg_goal_8 := by unfold hg_goal_8; rq_bv
theorem goal_9 : HandGoal hg_goal_9 := by unfold hg_goal_9; rq_bv
theorem goal_10 : HandGoal hg_goal_10 := by unfold hg_goal_10; rq_bv
theorem goal_11 : HandGoal hg_goal_11 := by unfold hg_goal_11; rq_bv
theorem goal_12 : HandGoal hg_goal_12 := by unfold hg_goal_12; rq_bv

end Person.RqGoals
