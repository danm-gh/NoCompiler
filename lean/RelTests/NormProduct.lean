import NoCompiler.Rel.Symbolic.NormSound
import NoCompiler.Rel.Symbolic.Arith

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

/-! A mask within the low word reads its operand's low 32 bits: nested 32-bit pointer
    arithmetic `((v − 4) & 0xffffffff) + 4` under the mask meets `v` under the mask (Thumb). -/
private def v : Tm := .var 40
private def m32 : Tm := .lit 0xffffffff
example : norm (.rop .and (.rop .add (.rop .and (.rop .add v (.lit (-4))) m32) (.lit 4)) m32)
    = norm (.rop .and v m32) := by
  decide +kernel

/-! The shift-amount case split reduces in the kernel (it sorted with `List.mergeSort`, which
    `decide +kernel` cannot unfold; person's B2 requant region got stuck there). -/
example : (NoCompiler.Rel.isort (fun a b => a ≤ b) [3, -1, 2]) = [-1, 2, 3] := by decide +kernel
