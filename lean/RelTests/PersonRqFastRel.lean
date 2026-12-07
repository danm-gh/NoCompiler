import RelTests.PersonRqFastDefs

/-! person requant, fast candidate: the path check (`checkVH`, the table and the hand goals) in
the kernel, part by part (`nocompiler.split`: per left path, per right path, per compared
register, `eqUnder` at its `ite`; Rel/Checker/Split.lean): one kernel check of the whole needs
more than 8 GB. See `PersonRqFastDefs`. -/

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace RelTests.PersonRqFast
open NoCompiler NoCompiler.Rel

set_option nocompiler.split true in
theorem rel_ok : checkVH codeL DL eL codeR DR eR cert hand = true := by nocompiler_kernel

end RelTests.PersonRqFast
