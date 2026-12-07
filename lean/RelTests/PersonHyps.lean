import RelTests.PersonCfi
import NoCompiler.Rel.ReplaceMixedSys

/-!
# person: the checks over person-orig's image for H-entry and H-sys

Decided by the kernel through the tree reader, for requant's region (140 bytes at `0x8dbf4`):
- requant's 35 words (`regionOk`), its 18 call sites (`callOk`: each `jalr ra, …(ra)` after an
  `auipc ra`, return address 4-aligned and outside the region), the entry in the region, the
  initial pc outside it, no halfword of the region an `ecall` (`noEcall`).
With the strict control-flow scan (`PersonCfi.scan_strict`) they give H-entry
(`entryHyp_of_scanP`) under the input contracts H-call (`CallHyp`: a dynamic jump into requant
comes from one of the 18 call sites; supported by the address-taken scan, `PersonAddr`), H-callsp
(`CallSpHyp`) and H-pre, and H-sys (`sysHyp_of_local`) under environment locality and H-sysmiss
(`PersonL4FastFull`).
-/
set_option maxRecDepth 100000

namespace RelTests.PersonHyps
open NoCompiler NoCompiler.Deployment NoCompiler.Rel NoCompiler.Rel.ReplaceCtxRV64
open NoCompiler.Rel.ReplaceMixed NoCompiler.Rel.ReplaceMixedElf
open RelTests.PersonL4
open RelTests.PersonRqFastL4 (fnL)

/-- requant's call sites in person-orig: the `jalr ra, off(ra)` of every `auipc ra` + `jalr ra`
    pair whose target is `0x8dbf4`, at any 2-aligned pc of the text (found by the generator's scan,
    crates/nocompiler-rel/src/l4gen.rs; a list of 12 read off llvm-objdump missed six, which the
    address-taken scan `RelTests.PersonAddr` exposed). -/
def callSites : List Word :=
  [0x8c798, 0x8c964, 0x8ca1c, 0x8cafc, 0x8cb98, 0x8cc3c, 0x8d628, 0x8d808, 0x8d8cc, 0x8d9b8,
    0x8da60, 0x8db10, 0x8f468, 0x8f614, 0x8f71c, 0x8f80c, 0x8f8e8, 0x931c0]

theorem region_eq : regionDL fnL [] = [(0x8dbf4, 140)] := by decide +kernel

theorem fnL_entry : fnL.entry = 0x8dbf4 := rfl

theorem region_mem (pc : Word) : (regionDL fnL []).mem pc ↔ (pc - 0x8dbf4).toNat < 140 := by
  rw [region_eq]; simp [Shared.Dom.mem]

/-- The call-site check as one `List.all` (a `decide` of `∀ pc ∈ callSites, …` exceeds 8 GB:
    v4/oom-log.md 18:35). -/
theorem calls_all : callSites.all (callOk (fetchG getL 0x8341c) [(0x8dbf4, 140)]) = true := by
  decide +kernel

theorem calls_ok : ∀ pc ∈ callSites, callOk imgL.fetch (regionDL fnL []) pc = true := by
  rw [region_eq, fetchL]; exact List.all_eq_true.mp calls_all

theorem region_scan : scan4 (regionOk (fetchG getL 0x8341c) [(0x8dbf4, 140)] 0x8dbf4) 0x8dbf4 35 = true := by
  decide +kernel

theorem region_ok' : ∀ pc, (regionDL fnL []).mem pc → (pc - fnL.entry).toNat % 4 = 0 →
    regionOk imgL.fetch (regionDL fnL []) fnL.entry pc = true := by
  intro pc hD ha
  have hm := (region_mem pc).mp hD
  rw [region_eq, fetchL, fnL_entry] at *
  exact scan4_sound region_scan pc (by omega) ha

theorem entry_mem : (regionDL fnL []).mem fnL.entry := by rw [region_eq]; decide

theorem zero_out : ¬ (regionDL fnL []).mem 0 := by rw [region_eq]; decide

theorem init_out {inL : Linux.Input} {chL : LinuxRV64.Choice} {fp : NoCompiler.Reg → Word} :
    EntInv (regionDL fnL []) fnL.entry (initM elfL inL chL fp) := by
  intro _ hD
  have : (initM elfL inL chL fp).integer.pc = 0x8341c := rfl
  rw [this, region_eq] at hD
  exact absurd hD (by decide)

theorem noEcall_scan : scan2 (noEcall (fetchG getL 0x8341c)) 0x8dbf4 70 = true := by
  decide +kernel

theorem noEcall_ok : ∀ pc, (regionDL fnL []).mem pc → noEcall imgL.fetch pc = true := by
  intro pc hD
  have hm := (region_mem pc).mp hD
  rw [fetchL]
  by_cases ha : aligned pc 2
  · refine scan2_sound noEcall_scan pc (by omega) ?_
    simp only [aligned] at ha; bv_omega
  · simp [noEcall, fetchG, ha]

/-! Negatives -/

/-- A call site off by one word is not a `jalr ra`. -/
example : callOk imgL.fetch (regionDL fnL []) 0x8c794 = false := by
  rw [region_eq, fetchL]; decide +kernel

/-- A `ret` (`jalr x0`, at `0x8dbf0`, just before requant) is not a call site. -/
example : callOk imgL.fetch (regionDL fnL []) 0x8dbf0 = false := by
  rw [region_eq, fetchL]; decide +kernel

/-- A call (`jalr ra`) writes `ra`: it fails the region check. -/
example : regionOk imgL.fetch [(0x8c798, 4)] 0x8c798 0x8c798 = false := by
  rw [fetchL]; decide +kernel

end RelTests.PersonHyps
