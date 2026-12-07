import RelTests.PersonRqFastL4Defs

/-! person requant, fast candidate at 0x8dbf4: the table's 86 refutation certificates, each its
own kernel check (`nocompiler_table`). See `PersonRqFastL4Defs`. -/

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace RelTests.PersonRqFastL4
open NoCompiler NoCompiler.Rel

theorem tab_ok : TableOk cert.table := by nocompiler_table

end RelTests.PersonRqFastL4
