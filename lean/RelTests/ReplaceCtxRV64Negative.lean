import RelTests.ReplaceRV64Ctx

/-!
Kernel rejections of the RV64 context certificate (`Rel.ReplaceCtxRV64`) on the program of
`RelTests/ReplaceRV64Ctx`, whose table `C` is accepted (the positive control). Each `example`
changes one thing and states that the check fails. Listed in tests/negative/cases.toml.
-/
namespace RelTests.ReplaceCtxRV64Negative
open NoCompiler NoCompiler.Rel NoCompiler.Rel.ReplaceCtxRV64 RelTests.ReplaceLoop
open RelTests.ReplaceRV64Facts (cL cR)
open RelTests.ReplaceRV64Ctx (C)

/-- The image with word `k` replaced. -/
def setWord (c : Code) (k : Nat) (w : BitVec 32) : Code := ⟨c.base, c.words.set! k w⟩

/-- A changed instruction in unchanged code: the candidate's `main` starts `s1 := 3`. -/
example : ctxOk C cL (setWord cR 0 0x00300493) = false := by decide +kernel

/-- A register read where the table does not make it agree: `s1` at the decrement. -/
example : ctxOk { C with agr := fun p r => !(p == 0x1112c && r == 9) } cL cR = false := by
  decide +kernel

/-- An indirect jump in shared code (`jalr zero, 0(s1)` in place of the loop branch, in both). -/
example : ctxOk C (setWord cL 4 0x00048067) (setWord cR 4 0x00048067) = false := by decide +kernel

/-- A region entry whose return address the table does not know. -/
example : regionFits { C with ra := fun _ => none } F.fnL F.fnR F.cert = false := by decide +kernel

/-- A region entry not marked as one: the shared `jal` would jump to an unchecked pc. -/
example : ctxOk { C with entry := fun p => p == RelTests.ReplaceRV64Facts.eG } cL cR = false := by
  decide +kernel

end RelTests.ReplaceCtxRV64Negative
