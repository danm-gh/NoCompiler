import RelTests.ReplaceMainCtx

/-!
Kernel rejections of the RV64 whole-program check (`Rel.ReplaceCtxRV64`: the shared context rows
of `Rel.ReplaceCtx` over `RV64.Lower.isa`, and the typed `mainOk`) on the program of
`RelTests/ReplaceMainCtx` (accepted there: the positive control). Each `example` changes one thing
and states that the check fails. Listed in tests/negative/cases.toml.
-/
namespace RelTests.ReplaceMainCtxNegative
open NoCompiler NoCompiler.Rel NoCompiler.Rel.ReplaceCtxRV64 RelTests.ReplaceMainCtx
open RelTests.ReplaceMain

/-- The image with word `k` replaced. -/
def setWord (c : Code) (k : Nat) (w : BitVec 32) : Code := ⟨c.base, c.words.set! k w⟩

/-! The shared rows -/

/-- A changed instruction in unchanged code: the candidate's `main` starts its loop with
    `s1 := 3` (0x1112c). -/
example : ctxOk C rets cL (setWord cR 3 0x00300493) = false := by decide +kernel

/-- A register read where the table does not make it agree: `s1` at the decrement (0x11138). -/
example : ctxOk { C with agr := fun p r => !(p == 0x11138 && r == 9) } rets cL cR = false := by
  decide +kernel

/-- An indirect jump in shared code (`jalr zero, 0(s1)` in place of the loop branch, in both). -/
example : ctxOk C rets (setWord cL 7 0x00048067) (setWord cR 7 0x00048067) = false := by
  decide +kernel

/-- A known return address the code does not establish: `ra` at `f`'s entry claimed to be the
    return point of the call of `g`. -/
example : ctxOk { C with ra := fun q => if q == eF then some 0x11138 else C.ra q } rets cL cR =
    false := by decide +kernel

/-- A region entry not marked as one: the shared `jal f` would jump to an unchecked pc. -/
example : ctxOk { C with entry := fun p => p == eG } rets cL cR = false := by decide +kernel

/-- A `ret` the table does not declare: the return to the caller is unjustified. -/
example : ctxOk C [] cL cR = false := by decide +kernel

/-! The typed original -/

/-- A region entry whose return address the table does not know. -/
example : mainOk { C with ra := fun _ => none } cL cR rs [] [] 16 0 Left.fn_main rets = false := by
  decide +kernel

/-- A declared return where `ra` is not the entry `ra` (the loop head, after the calls). -/
example : mainOk C cL cR rs [] [] 16 0 Left.fn_main [0x11130] = false := by decide +kernel

/-- A region missing: `main`'s call of `g` is not to a replaced region. -/
example : mainOk C cL cR [(F.fnL, F.fnR, F.cert)] [] [] 16 0 Left.fn_main rets = false := by decide +kernel

/-- A region certificate with an unobserved stack zone (the generator's default from `main`'s
    frame): its fit in the context requires the zone `0` declared. -/
example : regionFitsZ C 0 F.fnL F.fnR { F.cert with zone := 16 } = false := by decide +kernel

end RelTests.ReplaceMainCtxNegative
