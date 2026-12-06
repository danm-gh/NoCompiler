import NoCompiler.Shared.MOp

open NoCompiler.Shared

private def nestedGuard (reg : Bool) (width : Nat) : CExp 32 Bool :=
  .and (.eq (.zext width (.reg reg)) (.lit 1)) (.not (.flag .z))

example : nestedGuard false 8 = nestedGuard false 8 := by decide +kernel
example : nestedGuard false 8 ≠ nestedGuard true 8 := by decide +kernel
example : nestedGuard false 8 ≠ nestedGuard false 16 := by decide +kernel
example : (VExp.sext 8 (.reg false) : VExp 32 Bool) ≠ .zext 8 (.reg false) :=
  by decide +kernel
