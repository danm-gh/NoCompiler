import NoCompiler.Generic.Rel.Expr

namespace RelTests.MOpExprTerms

open NoCompiler NoCompiler.Generic.Rel NoCompiler.Rel NoCompiler.Shared

private def evalWord {w : Nat} (e : VExp w Unit) : Option (BitVec w) :=
  (word (fun _ => some (.var 0)) none e).map fun t =>
    (t.W { Env.zero with w := fun _ => 0x123456789abcdef0 }).setWidth w

example : evalWord (.sext 8 (.reg ()) : VExp 64 Unit) = some 0xfffffffffffffff0 :=
  by decide +kernel

example : evalWord (.zext 8 (.reg ()) : VExp 64 Unit) = some 0xf0 :=
  by decide +kernel

example : evalWord (.sext 0 (.reg ()) : VExp 32 Unit) = some 0 :=
  by decide +kernel

example : evalWord (.zext 0 (.reg ()) : VExp 32 Unit) = some 0 :=
  by decide +kernel

example : evalWord (.sext 40 (.reg ()) : VExp 32 Unit) = some 0x9abcdef0 :=
  by decide +kernel

example : evalWord (.zext 40 (.reg ()) : VExp 32 Unit) = some 0x9abcdef0 :=
  by decide +kernel

example : evalWord (.sext 1 (.lit 1) : VExp 32 Unit) = some 0xffffffff :=
  by decide +kernel

#print axioms NoCompiler.Generic.Rel.word_sound
#print axioms NoCompiler.Generic.Rel.condition_sound

end RelTests.MOpExprTerms
