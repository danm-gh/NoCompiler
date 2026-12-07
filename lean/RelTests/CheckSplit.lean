import RelTests.SumTotal
import RelTests.EntryZone
import NoCompiler.Tactic

/-!
`nocompiler_kernel` with `nocompiler.split`: the path check part by part
(Rel/Checker/Split.lean) proves the same `checkV … = true` as one kernel check. `SumTotal` has a
loop (a cut: the cut's segment is one part), `EntryZone` a stack zone. Standard axioms only.
-/

open NoCompiler NoCompiler.Rel

set_option nocompiler.split true in
theorem RelTests.CheckSplit.sum_total :
    checkV RelTests.SumTotal.codeL RelTests.SumTotal.DL RelTests.SumTotal.eL
      RelTests.SumTotal.codeR RelTests.SumTotal.DR RelTests.SumTotal.eR RelTests.SumTotal.cert =
      true := by
  nocompiler_kernel

set_option nocompiler.split true in
theorem RelTests.CheckSplit.entry_zone :
    checkV RelTests.EntryZone.codeL RelTests.EntryZone.DL RelTests.EntryZone.eL
      RelTests.EntryZone.codeR RelTests.EntryZone.DR RelTests.EntryZone.eR RelTests.EntryZone.cert =
      true := by
  nocompiler_kernel

#print axioms RelTests.CheckSplit.sum_total
#print axioms RelTests.CheckSplit.entry_zone
