/-
Lean proofs of the goals in `requant_fast.lem` (person's requant against the fast candidate),
named there with `(proof lean requant_fast.lean NAME)`. The proofs are in `lean/RelTests`
(`PersonRqGoals`, `PersonRqGoal3*`, `PersonRqSlow1*`, toolkit `PersonRqTk`); standard axioms only,
so they serve `--kernel`.
-/
import RelTests.PersonRqGoals
import RelTests.PersonRqGoals2
import RelTests.PersonRqGoal3
import RelTests.PersonRqSlow1

open NoCompiler NoCompiler.Rel

theorem slow_1 : type_of% @RelTests.PersonRqGoals.slow_1 := @RelTests.PersonRqGoals.slow_1
theorem goal_2 : type_of% @RelTests.PersonRqGoals.goal_2 := @RelTests.PersonRqGoals.goal_2
theorem goal_3 : type_of% @RelTests.PersonRqGoals.goal_3 := @RelTests.PersonRqGoals.goal_3
theorem goal_4 : type_of% @RelTests.PersonRqGoals.goal_4 := @RelTests.PersonRqGoals.goal_4
theorem goal_5 : type_of% @RelTests.PersonRqGoals.goal_5 := @RelTests.PersonRqGoals.goal_5
theorem goal_6 : type_of% @RelTests.PersonRqGoals.goal_6 := @RelTests.PersonRqGoals.goal_6
theorem goal_7 : type_of% @RelTests.PersonRqGoals.goal_7 := @RelTests.PersonRqGoals.goal_7
theorem goal_8 : type_of% @RelTests.PersonRqGoals.goal_8 := @RelTests.PersonRqGoals.goal_8
theorem goal_9 : type_of% @RelTests.PersonRqGoals.goal_9 := @RelTests.PersonRqGoals.goal_9
theorem goal_10 : type_of% @RelTests.PersonRqGoals.goal_10 := @RelTests.PersonRqGoals.goal_10
theorem goal_11 : type_of% @RelTests.PersonRqGoals.goal_11 := @RelTests.PersonRqGoals.goal_11
theorem goal_12 : type_of% @RelTests.PersonRqGoals.goal_12 := @RelTests.PersonRqGoals.goal_12
