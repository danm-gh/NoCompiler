import NoCompiler.Generic.Rel

open NoCompiler.Generic.Rel NoCompiler.Shared

private def symbolic : Symbolic 4 Unit Empty Bool Nat where
  step q
    | .setReg _ (.lit word) => some (q + word.toNat)
    | _ => none
  cond _
    | .tt => some (.known true)
    | .flag .z => some (.term true)
    | _ => none

private def one (v : Nat) : MOp 4 Unit Empty := .setReg () (.lit (BitVec.ofNat 4 v))

example : symbolic.run 5 true [.ite .tt [one 1] [], one 4] 0 = .next 5 := rfl
example : symbolic.run 5 true [.ite (.flag .z) [one 1] [one 2], one 4] 0 = .fork true 5 6 := rfl
example : symbolic.run 5 true [.ite (.flag .z) [one 1] [.sys], one 4] 0 = .stuck := rfl
example : symbolic.run 5 true [.ite (.flag .z) [.ite .tt [one 1] []] [], one 4] 0 =
    .fork true 5 4 := rfl
example : symbolic.run 5 true [.ite (.flag .z) [.ite (.flag .z) [] []] [], one 4] 0 =
    .stuck := rfl
example : symbolic.run 1 true [.ite .tt [one 1] [], one 4] 0 = .stuck := rfl

private def select (test : Bool) (yes no : Nat) : Option Nat :=
  some (if test then yes else no)

private def nested : List (MOp 4 Unit Empty) :=
  [.ite (.flag .z) [.ite (.flag .z) [one 1] [one 2]] [one 3], one 4]

example : symbolic.runWithin select 5 2 true nested 0 = .fork true 5 7 := rfl
example : symbolic.runWithin select 5 1 true nested 0 = .stuck := rfl
example : symbolic.runWithin (fun _ _ _ => none) 5 2 true nested 0 = .stuck := rfl

#print axioms NoCompiler.Generic.Rel.Symbolic.runWithin_sound
#print axioms NoCompiler.Generic.Rel.symWithin_sound
