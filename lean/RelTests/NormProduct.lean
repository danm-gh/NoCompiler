import NoCompiler.Rel.NormSound

/-! The normaliser distributes a product of linear forms: a strength-reduced step `(i + 1)·k`
meets `i·k + k`, and a hoisted `a·a + 1` times a load meets the product recomputed in the loop. -/

open NoCompiler NoCompiler.Rel

private def i : Tm := .var 40
private def k : Tm := .var 11
private def a : Tm := .var 12
private def l : Tm := .ld .ld (.mvar 1) (.var 10)

example : norm (.rop .mul (.rop .add i (.lit 1)) k) = norm (.rop .add (.rop .mul i k) k) := by
  decide +kernel
example : norm (.rop .sub (.rop .mul (.rop .add i (.lit 1)) k) k) = norm (.rop .mul k i) := by
  decide +kernel
example : norm (.rop .mul l (.rop .add (.rop .mul a a) (.lit 1)))
    = norm (.rop .add (.rop .mul (.rop .mul a a) l) l) := by
  decide +kernel
-- a product of two atoms is the ordered product, as before
example : norm (.rop .mul k i) = norm (.rop .mul i k) := by decide +kernel
