import NoCompiler.ISA.RV64.Typed.Guarantees
import NoCompiler.ISA.RV64.Typed.Exit
import NoCompiler.ISA.RV64.Typed.Interface
import NoCompiler.Typed.Checker.Soundness

/-!
The RV64 typed checker under `ISA.RV64.Typed` (aliases; the declarations stay in
`NoCompiler.Typed`): `Fn`, `Fn.check`, and its soundness theorems, which conclude
`MeetsTotal` (= `Typed.Meets`) or `MeetsPartial` (= `Typed.MeetsP`).
-/
namespace NoCompiler.ISA.RV64.Typed
export NoCompiler.Typed (Fn Sig TokEnv)
end NoCompiler.ISA.RV64.Typed

namespace NoCompiler.ISA.RV64.Typed.Fn
export NoCompiler.Typed.Fn (check check_sound check_sound_leaf check_soundP check_soundP_leaf)
end NoCompiler.ISA.RV64.Typed.Fn
