import RelTests.PersonRqFastDefs

/-! person requant, fast candidate: the table's 86 refutation certificates, each its own kernel
check (`nocompiler_table`). See `PersonRqFastDefs`. -/

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace RelTests.PersonRqFast
open NoCompiler NoCompiler.Rel

theorem tab_ok : TableOk cert.table := by nocompiler_table

end RelTests.PersonRqFast
