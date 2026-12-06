import RelTests.ReplaceMainCtx

/-!
Kernel rejections of the typed whole-program check (`Rel.ReplaceCtxTypedRV64`) on the program of
`RelTests/ReplaceMainCtx` (accepted there: the positive control). Listed in tests/negative/cases.toml.
-/
namespace RelTests.ReplaceMainCtxNegative
open NoCompiler NoCompiler.Rel NoCompiler.Rel.ReplaceCtxRV64 RelTests.ReplaceMainCtx
open RelTests.ReplaceMain

/-- A `ret` the table does not declare: the return to the caller is unjustified. -/
example : ctxOkT C (fun _ => true) [] cL cR = false := by decide +kernel

/-- A declared return where `ra` is not the entry `ra` (the loop head, after the calls). -/
example : mainOk C cL cR rs [] 16 0 Left.fn_main [0x11130] = false := by decide +kernel

/-- A region missing: `main`'s call of `g` is not to a replaced region. -/
example : mainOk C cL cR [(F.fnL, F.fnR, F.cert)] [] 16 0 Left.fn_main rets = false := by decide +kernel

/-- A region certificate with an unobserved stack zone (the generator's default from `main`'s
    frame): its fit in the context requires `zone = 0`. -/
example : regionFits C F.fnL F.fnR { F.cert with zone := 16 } = false := by decide +kernel

end RelTests.ReplaceMainCtxNegative
