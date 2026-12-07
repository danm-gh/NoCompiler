/-
Lean proofs of the goals in `requant_fast.lem` (person's requant against the fast candidate),
named there with `(proof lean requant_fast.lean NAME)`. The proofs are in the `PersonProof`
library (benchmarks/optimization/person/lean; not a default target: run `lake build PersonProof`,
or just `lake build Person.RqGoals Person.RqGoals2 Person.RqGoal3 Person.RqSlow1`, before
`--lean-check`) (`Person.RqGoals`, `Person.RqGoal3*`, `Person.RqSlow1*`, toolkit `Person.RqTk`); standard axioms only,
so they serve `--kernel`.
-/
import Person.RqGoals
import Person.RqGoals2
import Person.RqGoal3
import Person.RqSlow1

open NoCompiler NoCompiler.Rel

theorem slow_1 : type_of% @Person.RqGoals.slow_1 := @Person.RqGoals.slow_1
theorem goal_2 : type_of% @Person.RqGoals.goal_2 := @Person.RqGoals.goal_2
theorem goal_3 : type_of% @Person.RqGoals.goal_3 := @Person.RqGoals.goal_3
theorem goal_4 : type_of% @Person.RqGoals.goal_4 := @Person.RqGoals.goal_4
theorem goal_5 : type_of% @Person.RqGoals.goal_5 := @Person.RqGoals.goal_5
theorem goal_6 : type_of% @Person.RqGoals.goal_6 := @Person.RqGoals.goal_6
theorem goal_7 : type_of% @Person.RqGoals.goal_7 := @Person.RqGoals.goal_7
theorem goal_8 : type_of% @Person.RqGoals.goal_8 := @Person.RqGoals.goal_8
theorem goal_9 : type_of% @Person.RqGoals.goal_9 := @Person.RqGoals.goal_9
theorem goal_10 : type_of% @Person.RqGoals.goal_10 := @Person.RqGoals.goal_10
theorem goal_11 : type_of% @Person.RqGoals.goal_11 := @Person.RqGoals.goal_11
theorem goal_12 : type_of% @Person.RqGoals.goal_12 := @Person.RqGoals.goal_12
