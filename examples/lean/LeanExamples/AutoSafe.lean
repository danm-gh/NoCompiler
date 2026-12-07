import NoCompiler.Tactic
import Examples.SumCorrect

/-!
# Safety, fully automatic

**Proves**: `sum` (examples/typed/sum.s; `Examples.SumCorrect.code`) meets its signature: every run
from an entry the signature admits is memory safe, terminates, and returns with the callee-saved
registers (`Typed.Meets`, total), for every meaning of tokens; and the partial form (`MeetsP`).

**Certificate**: `Examples.SumCorrect.fn`, the per-point types the Rust checker infers
(`nocompiler-typed check sum.s --image sum.elf --export-lean OUT.lean` writes such a `Fn`). It
is untrusted: `nocompiler_safe` re-checks it point by point in the kernel (one small kernel
check per instruction, no `native_decide`), and the soundness theorem `Fn.check_sound_leaf` turns
the check into the statement.
-/
namespace LeanExamples.AutoSafe
open NoCompiler NoCompiler.Typed Examples.SumCorrect

theorem sum_meets (T : TokEnv) : Meets code [(0x1000#64, 36)] 0x1000#64 T sig := by
  nocompiler_safe fn

theorem sum_meets_partial (T : TokEnv) : MeetsP code [(0x1000#64, 36)] 0x1000#64 T sig := by
  nocompiler_safe fn

end LeanExamples.AutoSafe
