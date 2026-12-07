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

theorem scan2_all {f : Word → Bool} (h : ∀ x, f x = true) : ∀ (pc : Word) (n : Nat), scan2 f pc n = true
  | _, 0 => rfl
  | pc, n + 1 => by simp only [scan2, h, scan2_all h, Bool.and_self]

theorem D_eq : regionDL fnL [] = [(0x8dbf4, 140)] := Person.L4Fast.region_eq

theorem hscan : scan2 (cfiOk imgL.fetch (regionDL fnL []) 0) 0x8341c 0x2cba6 = true :=
  scan2_all PersonScan.Cfi.scan_strict _ _

theorem hreg : scan4 (regionOk imgL.fetch (regionDL fnL []) fnL.entry) fnL.entry 35 = true := by
  rw [Person.Orig.fetchL, D_eq]; exact PersonScan.Hyps.region_scan

theorem hcalls : callSites.all (callOk imgL.fetch (regionDL fnL [])) = true := by
  rw [Person.Orig.fetchL, D_eq]; exact PersonScan.Hyps.calls_all

theorem hnoEcall : scan2 (noEcall imgL.fetch) fnL.entry 70 = true := by
  rw [Person.Orig.fetchL]; exact PersonScan.Hyps.noEcall_scan

theorem hexits : scan4 (exitOk imgL.fetch (regionDL fnL []) deadK obsV) fnL.entry 35 = true := by
  rw [Person.Orig.fetchL, D_eq]; exact PersonScan.Checks.exit_scan

theorem hdeadEc : deadK.all (fun p => noEcall imgL.fetch p.1) = true := by
  rw [Person.Orig.fetchL]; exact PersonScan.Checks.ec_all

theorem dead_ok : deadOkXE imgL.fetch (regionDL fnL []) deadK jumpsX = true := by
  rw [Person.Orig.fetchL, D_eq]
  exact PersonScan.Dead.dead_scan

theorem in_ok : regionInOk imgR.fetch (regionDL fnL []) deadK obsV = true := by
  rw [Person.L4Fast.fetchR, D_eq]
  exact PersonScan.Dead.in_scan

/-- `person_l4_fast_full` for person's dead map, jumps and call sites, its tool-checked scans
    checked by the kernel. -/
theorem person_l4_fast_full_kernel :
    type_of% (Person.L4FastFull.person_l4_fast_full deadK jumpsX callSites
      hscan hreg hcalls hnoEcall hexits PersonScan.Checks.ret_ok hdeadEc dead_ok in_ok) :=
  Person.L4FastFull.person_l4_fast_full deadK jumpsX callSites
    hscan hreg hcalls hnoEcall hexits PersonScan.Checks.ret_ok hdeadEc dead_ok in_ok

end PersonScan.Final

#print axioms PersonScan.Final.person_l4_fast_full_kernel
