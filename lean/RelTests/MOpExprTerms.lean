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

private def compareSigned (w : Nat) (a b : BitVec w) : Option Bool :=
  (condition (fun _ : Unit => none) none (fun _ => none) (.slt (.lit a) (.lit b))).map
    (·.B Env.zero)

example : compareSigned 32 0x80000000 0x7fffffff = some true := by decide +kernel
example : compareSigned 32 0x7fffffff 0xffffffff = some false := by decide +kernel
example : compareSigned 64 0xffffffffffffffff 0 = some true := by decide +kernel
example : compareSigned 0 0 0 = some false := by decide +kernel

private def carryTerms (carry : Bool) : FlagBit → Option Tm
  | .c => some (.blit carry)
  | _ => none

example : (wordUsing (fun _ => none) none (carryTerms true)
    (.bin .add (.lit 0xffffffff) (.flag .c) : VExp 32 Unit)).map
      (fun t => (t.W Env.zero).setWidth 32) = some 0 := by decide +kernel

example : (condition (fun _ => none) none (carryTerms false)
    (.eq (.flag .c) (.lit 0) : CExp 32 Unit)).map (·.B Env.zero) = some true :=
  by decide +kernel

example : word (fun _ => none) none (.flag .c : VExp 32 Unit) = none := by decide +kernel

private def shiftTerm (w : Nat) (op : Shared.BinOp) (value count : Word) : Option (BitVec w) :=
  let env := { Env.zero with w := fun n => if n = 0 then value else count }
  (word (fun r : Nat => some (.var r)) none
    (.bin op (.reg 0) (.reg 1) : VExp w Nat)).map fun t => (t.W env).setWidth w

example : shiftTerm 64 .shl 1 65 = some 0 := by decide +kernel
example : shiftTerm 64 .shl 1 63 = some 0x8000000000000000 := by decide +kernel
example : shiftTerm 32 .lshr 0xfedcba9880000000 31 = some 1 := by decide +kernel
example : shiftTerm 32 .lshr 0xfedcba9880000000 32 = some 0 := by decide +kernel
example : shiftTerm 32 .ashr 0x80000000 128 = some 0xffffffff := by decide +kernel
example : shiftTerm 32 .ashr 0x80000000 1 = some 0xc0000000 := by decide +kernel
example : shiftTerm 8 .ashr 0x80 4 = some 0xf8 := by decide +kernel

example : evalWord (.bin .udiv (.lit 255) (.lit 2) : VExp 8 Unit) = some 127 :=
  by decide +kernel

example : evalWord (.bin .udiv (.lit 255) (.lit 0) : VExp 8 Unit) = some 0 :=
  by decide +kernel

example : evalWord (.bin .sdiv (.lit 0xffffffff) (.lit 2) : VExp 32 Unit) = some 0 :=
  by decide +kernel

example : evalWord (.bin .sdiv (.lit 0x80000000) (.lit 0xffffffff) : VExp 32 Unit) =
    some 0x80000000 := by decide +kernel

example : evalWord (.bin .sdiv (.lit 0xffffffffffffffec) (.lit 3) : VExp 64 Unit) =
    some 0xfffffffffffffffa := by decide +kernel

example : evalWord (.bin .sdiv (.lit 14) (.lit 0) : VExp 64 Unit) = some 0 :=
  by decide +kernel

#print axioms NoCompiler.Generic.Rel.wordUsing_sound
#print axioms NoCompiler.Generic.Rel.word_sound
#print axioms NoCompiler.Generic.Rel.condition_sound

example : condition (fun _ : Unit => none) none (fun _ => none)
    (.slt (.lit 0xffffffff) (.lit 0) : CExp 32 Unit) = some (.blit true) := by decide +kernel

example : condition (fun _ : Unit => none) none (fun _ => none)
    (.slt (.lit 0x00000000ffffffff) (.lit 0) : CExp 64 Unit) = some (.blit false) :=
  by decide +kernel

end RelTests.MOpExprTerms
