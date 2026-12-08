import NoCompiler.Rel.Checker.SigPre
import NoCompiler.ISA.AArch64.Rel.SigPre

open NoCompiler NoCompiler.Typed

private def left : Sig :=
  { params := [0], inRegs := [(⟨10, by decide⟩, .var 0)], stack := 16
    pre := .le (.lit 8) (.var 0), take := [{ kind := .token "Heap" }] }

private def weaker : Sig :=
  { left with inRegs := [], stack := 8, pre := .le (.lit 0) (.var 0) }

private abbrev compares (left right : Sig) (expected : Bool) : Prop :=
  Rel.sigWeaker left right = expected ∧ A64.Rel.sigWeaker left right = expected

example : compares left weaker true := by decide +kernel
example : compares left { left with stack := 17 } false := by decide +kernel
example : compares left { left with take := [] } false := by decide +kernel
example : compares left { left with pre := .le (.lit 9) (.var 0) } false := by decide +kernel
example : compares left { left with inRegs := [(⟨10, by decide⟩, .lit 8)] } false := by
  decide +kernel
