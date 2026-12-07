import Person.RqFastL4Defs

/-! person requant, fast candidate at 0x8dbf4: the table's 86 refutation certificates, each its
own kernel check (`nocompiler_table`). See `Person.RqFastL4Defs`. -/

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Person.RqFastL4
open NoCompiler NoCompiler.Rel

theorem tab_ok : TableOk cert.table := by nocompiler_table

end Person.RqFastL4
