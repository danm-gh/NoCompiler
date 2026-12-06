import NoCompiler.ISA.AArch64.Typed.Guarantees
import NoCompiler.ISA.AArch64.Typed.Exit
import NoCompiler.ISA.AArch64.Typed.Interface
import NoCompiler.ISA.AArch64.Typed.Checker.Soundness

/-!
The AArch64 typed checker under `ISA.AArch64.Typed` (aliases; the declarations stay in
`NoCompiler.A64`): `Fn`, `Fn.check`, and its soundness theorems. `check_soundIn`/`check_soundF`
conclude `MeetsTotal` (= `A64.MeetsF`), `check_soundP`/`check_soundP0` `MeetsPartial`
(= `A64.MeetsFP`).
-/
namespace NoCompiler.ISA.AArch64.Typed
export NoCompiler.A64 (Fn Lib)
end NoCompiler.ISA.AArch64.Typed

namespace NoCompiler.ISA.AArch64.Typed.Fn
export NoCompiler.A64.Fn (check check_sound check_soundIn check_soundF check_soundP check_soundP0
  check_soundA)
end NoCompiler.ISA.AArch64.Typed.Fn
