import Person.L4FastFull
import PersonScan.Checks

/-!
# The stronger option: person's image scans by the kernel

The default theorem (`Person.L4FastFull.person_l4_fast_full`, library `PersonProof`) takes the
scans of the two images as hypotheses checked by the tool, for a dead map `K`, jumps `J` and call
sites `C`. This target (`lake build PersonScan`, ~10 min: the CFI scan walks the whole text, the
dead map's scan follows ~1,100 pcs) checks them in the kernel for person's `deadK`, `jumpsX` and
`callSites`, and gives the theorem without them.
-/

namespace PersonScan.Final
open NoCompiler NoCompiler.Rel NoCompiler.Rel.ReplaceCtxRV64 NoCompiler.Rel.ReplaceMixed
open NoCompiler.Rel.ReplaceMixedElf
open Person.Orig (imgL)
open Person.L4Fast (imgR)
open Person.RqFastL4 (fnL obsV)
open PersonScan.Dead (deadK jumpsX)
open PersonScan.Hyps (callSites)

theorem hexits : ∀ pc, (regionDL fnL []).mem pc → (pc - fnL.entry).toNat % 4 = 0 →
    exitOk imgL.fetch (regionDL fnL []) deadK obsV pc = true := by
  intro pc hD ha
  have hm := (Person.L4Fast.region_mem pc).mp hD
  rw [show fnL.entry = 0x8dbf4 from rfl] at ha
  rw [show regionDL fnL [] = [(0x8dbf4, 140)] from Person.L4Fast.region_eq, Person.Orig.fetchL]
  exact scan4_sound PersonScan.Checks.exit_scan pc (by omega) ha

theorem hdeadEc : deadK.all (fun p => noEcall imgL.fetch p.1) = true := by
  rw [Person.Orig.fetchL]; exact PersonScan.Checks.ec_all

theorem dead_ok : deadOkXE imgL.fetch (regionDL fnL []) deadK jumpsX = true := by
  rw [Person.Orig.fetchL, show regionDL fnL [] = [(0x8dbf4, 140)] from Person.L4Fast.region_eq]
  exact PersonScan.Dead.dead_scan

theorem in_ok : regionInOk imgR.fetch (regionDL fnL []) deadK obsV = true := by
  rw [Person.L4Fast.fetchR, show regionDL fnL [] = [(0x8dbf4, 140)] from Person.L4Fast.region_eq]
  exact PersonScan.Dead.in_scan

/-- `person_l4_fast_full` for person's dead map, jumps and call sites, its tool-checked scans
    checked by the kernel. -/
theorem person_l4_fast_full_kernel :
    type_of% (Person.L4FastFull.person_l4_fast_full deadK jumpsX callSites
      PersonScan.Cfi.scan_strict PersonScan.Hyps.region_ok' PersonScan.Hyps.calls_ok
      PersonScan.Hyps.noEcall_ok hexits PersonScan.Checks.ret_ok hdeadEc dead_ok in_ok) :=
  Person.L4FastFull.person_l4_fast_full deadK jumpsX callSites
    PersonScan.Cfi.scan_strict PersonScan.Hyps.region_ok' PersonScan.Hyps.calls_ok
    PersonScan.Hyps.noEcall_ok hexits PersonScan.Checks.ret_ok hdeadEc dead_ok in_ok

end PersonScan.Final

#print axioms PersonScan.Final.person_l4_fast_full_kernel
