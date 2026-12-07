import Person.RqFastL4Defs

/-! person requant, fast candidate at 0x8dbf4: the table's 86 refutation certificates, each its
own check by `native_decide` (`nocompiler_table` under `nocompiler.native`; native
axioms). See `Person.RqFastL4Defs`. -/

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Person.RqFastL4
open NoCompiler NoCompiler.Rel

set_option nocompiler.native true in
theorem tab_ok : TableOk cert.table := by nocompiler_table

end Person.RqFastL4
