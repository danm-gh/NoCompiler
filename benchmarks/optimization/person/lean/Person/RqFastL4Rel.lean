import Person.RqFastL4Defs

/-! person requant, fast candidate at 0x8dbf4: the path check (`checkVH`, the table and the hand
goals) by `native_decide` (`nocompiler.native`; native axioms `rel_ok._native.native_decide.ax_…`:
the Lean compiler is trusted). In the kernel (`nocompiler.split`, part by part) it took ~25 min. `Person.NativeGuard`
checks that nothing it runs has an `implemented_by`/`extern` outside Lean's core. See
`Person.RqFastL4Defs`. -/

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Person.RqFastL4
open NoCompiler NoCompiler.Rel

set_option nocompiler.native true in
theorem rel_ok : checkVH codeL DL eL codeR DR eR cert hand = true := by nocompiler_kernel

end Person.RqFastL4
