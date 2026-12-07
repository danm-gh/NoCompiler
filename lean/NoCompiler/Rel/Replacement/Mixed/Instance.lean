import NoCompiler.Rel.Replacement.Mixed.Dead

/-!
Generic lemmas the generated L4 modules (`nocompiler-rel l4`, `crates/nocompiler-rel/src/l4gen`)
apply to their instance data, instead of re-proving them per instance: membership in a one-range
domain, the lift of a kernel scan of the region's words to every pc of the region, and the
invariants that hold when the process starts outside the region.
-/
namespace NoCompiler.Rel.ReplaceMixed
open NoCompiler NoCompiler.Shared NoCompiler.Rel NoCompiler.Deployment
open NoCompiler.Rel.ReplaceMixedElf (fetchG initM)

/-- Membership in a one-range domain. -/
theorem dom_mem_single {lo x : Word} {n : Nat} :
    Dom.mem ([(lo, n)] : Shared.Dom 64) x ↔ (x - lo).toNat < n := by
  simp [Dom.mem]

/-- An address in the zone `[lo, hi)` is below `hi`. -/
theorem inRegion_lt {lo hi a : Nat} (h : Deployment.inRegion lo hi a = true) : a < hi := by
  simp only [Deployment.inRegion, decide_eq_true_eq] at h; exact h.2

/-- **A scan of the region's words** (`scan4 f lo n`, `len ≤ 4 n`) **holds at each word-aligned pc
    of the region `[(lo, len)]`.** -/
theorem scan4_region {f : Word → Bool} {lo : Word} {n len : Nat} (h : scan4 f lo n = true)
    (hn : len ≤ 4 * n) :
    ∀ pc, Dom.mem ([(lo, len)] : Shared.Dom 64) pc → (pc - lo).toNat % 4 = 0 → f pc = true :=
  fun pc hm ha => scan4_sound h pc (by have := dom_mem_single.mp hm; omega) ha

/-- **A scan of the region's halfwords** (`scan2 f lo n`, `len ≤ 2 n`, `lo` 2-aligned) **holds at
    each pc of the region `[(lo, len)]`**, given that it holds at odd pcs. -/
theorem scan2_region {f : Word → Bool} {lo : Word} {n len : Nat} (h : scan2 f lo n = true)
    (hn : len ≤ 2 * n) (hlo : aligned lo 2) (hodd : ∀ pc, ¬ aligned pc 2 → f pc = true) :
    ∀ pc, Dom.mem ([(lo, len)] : Shared.Dom 64) pc → f pc = true := by
  intro pc hm
  by_cases ha : aligned pc 2
  · refine scan2_sound h pc (by have := dom_mem_single.mp hm; omega) ?_
    simp only [aligned] at ha hlo; bv_omega
  · exact hodd pc ha

/-- No `ecall` is fetched at an odd pc. -/
theorem noEcall_fetchG_odd {g : Nat → Option Byte} {base pc : Word} (ha : ¬ aligned pc 2) :
    noEcall (fetchG g base) pc = true := by
  simp [noEcall, fetchG, ha]

/-- The Linux loader starts the process at the ELF's entry. -/
theorem initM_pc {elf : Elf} {input : Linux.Input} {ch : LinuxRV64.Choice}
    {fp : NoCompiler.Reg → Word} : (initM elf input ch fp).integer.pc = elf.entry := rfl

/-- A state outside the region satisfies the region's entry invariant. -/
theorem entInv_of_out {D : Dom} {e : Word} {s : RV64Mixed.State} (h : ¬ D.mem s.integer.pc) :
    EntInv D e s := fun _ hD => absurd hD h

/-- A state outside the region satisfies the return-address invariant. -/
theorem raInv_of_out {D : Dom} {S : List Word} {s : RV64Mixed.State} (h : ¬ D.mem s.integer.pc) :
    RaInv D S s := fun _ hD => absurd hD h

/-- A state outside the region is at the entry whenever it is in the region. -/
theorem atEntry_of_out {D : Dom} {e : Word} {s : RV64Mixed.State} (h : ¬ D.mem s.integer.pc) :
    AtEntry D e s := fun _ hD => absurd hD h

end NoCompiler.Rel.ReplaceMixed
