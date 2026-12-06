import NoCompiler.ISA.Armv7EM.Typed.Guarantees
import NoCompiler.ISA.Armv7EM.Typed.Exit
import NoCompiler.ISA.Armv7EM.Typed.Interface
import NoCompiler.ISA.Armv7EM.Typed.Checker.Soundness

/-!
The ARMv7E-M typed checker under `ISA.Armv7EM.Typed` (aliases; the declarations stay in
`NoCompiler.Armv7em`): `Fn`, `Fn.check`, `Prog.check`, and their soundness theorems.
`check_soundIn`/`check_soundF` conclude `MeetsTotal` (= `Armv7em.MeetsF`).
-/
namespace NoCompiler.ISA.Armv7EM.Typed
export NoCompiler.Armv7em (Fn Lib)
end NoCompiler.ISA.Armv7EM.Typed

namespace NoCompiler.ISA.Armv7EM.Typed.Fn
export NoCompiler.Armv7em.Fn (check check_sound check_soundIn check_soundF check_sound_hw)
end NoCompiler.ISA.Armv7EM.Typed.Fn

namespace NoCompiler.ISA.Armv7EM.Typed.Prog
export NoCompiler.Armv7em.Prog (check check_sound meets_of_mem)
end NoCompiler.ISA.Armv7EM.Typed.Prog
