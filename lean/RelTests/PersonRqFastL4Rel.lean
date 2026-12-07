import RelTests.PersonRqFastL4Defs

/-! person requant, fast candidate at 0x8dbf4: the path check (`checkVH`, the table and the hand
goals) in the kernel, part by part (`nocompiler.split`, Rel/Checker/Split.lean): one kernel check
of the whole needs more than 8 GB. See `PersonRqFastL4Defs`. -/

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace RelTests.PersonRqFastL4
open NoCompiler NoCompiler.Rel

set_option nocompiler.split true in
theorem rel_ok : checkVH codeL DL eL codeR DR eR cert hand = true := by nocompiler_kernel

end RelTests.PersonRqFastL4
