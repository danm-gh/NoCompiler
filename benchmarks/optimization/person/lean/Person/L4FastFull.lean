import Person.L4Fast
import NoCompiler.Rel.ReplaceMixedCfi
import NoCompiler.Rel.ReplaceMixedSys
import NoCompiler.Rel.ReplaceMixedMiss

/-!
# person L4, fast candidate, with the image checks as tool-checked hypotheses

`person_l4_fast` (`Person.L4Fast`) with H-cfi, H-entry, H-miss, H-exit and H-sys reduced, by the
generic lemmas of `Rel/Replacement/Mixed`, to what scans of the two images establish
(docs/implementation/replacement-notes.md §10, §13–16). The scans are hypotheses **checked by the
tool** (`nocompiler equiv l4`'s Rust precheck, like H-bind in benchmarks/optimization/unzip): the
same trust as the tool that produced the dead map `K`, the jumps `J` and the call sites `C` they
are stated for. The opt-in library `PersonScan` checks all of them in the kernel for person's `K`,
`J`, `C` and instantiates the theorem (`PersonScan.Final.person_l4_fast_full_kernel`).

The scans are closed Boolean checks `… = true` over finite ranges (`scan2`, `scan4`, `List.all`),
what the tool runs (all over person-orig's image `imgL` but `hin`, over the candidate's `imgR`):
- `hscan`: no static successor of any 2-aligned pc of the text lies in requant's region (CFI;
  every other pc fetches nothing, `fetch_none`);
- `hreg`: requant's own words (its region's static successors, its return);
- `hcalls`: every pc of `C` is an `auipc ra`+`jalr ra` call of requant's entry;
- `hnoEcall`: no `ecall` in the region;
- `hexits`: the region's static exits keep the registers the certificate observes;
- `hret`: the return sites of `C` keep them;
- `hdeadEc`: no pc of `K` is an `ecall`;
- `hdead`, `hin`: `K`'s scans outside the region and in the candidate's region (`Person.L4Fast`).

What remains, by class:
- original-program obligations: H-safe, H-term, H-dyn, H-call, H-callsp, H-sp, H-miss-rest,
  H-sysmiss, H-deadjump (at `J`);
- input precondition: H-pre (`x`, `m` in int32, `s` in [−31, 31] at every entry of requant);
- environment: `EnvLocal E linuxFoot`.
-/

namespace Person.L4FastFull
open NoCompiler NoCompiler.Deployment NoCompiler.Rel NoCompiler.Rel.ReplaceCtxRV64
open NoCompiler.Rel.ReplaceMixed NoCompiler.Rel.ReplaceMixedElf
open NoCompiler.Rel.Replace.Safe (FaultFreeS TermS)
open Person.Orig (elfL imgL)
open Person.RqFastL4 (fnL obsV)
open Person.L4Fast (elfR imgR Z)

theorem region_eq : regionDL fnL [] = [(0x8dbf4, 140)] := Person.L4Fast.region_eq

theorem zone_below (x : Word) (h : Z x) : x.toNat < 0x8dc80 := by
  simp only [Z, inRegion, decide_eq_true_eq] at h
  omega

theorem init_pc {inL : Linux.Input} {chL : LinuxRV64.Choice} {fp : NoCompiler.Reg → Word} :
    ¬ (regionDL fnL []).mem (initM elfL inL chL fp).integer.pc := by
  have : (initM elfL inL chL fp).integer.pc = 0x8341c := rfl
  rw [this, Person.L4Fast.region_mem]
  decide

theorem hzero : ¬ (regionDL fnL []).mem 0 := by rw [region_eq]; decide

theorem hent : (regionDL fnL []).mem fnL.entry := by rw [region_eq]; decide

theorem atEntry0 (inL : Linux.Input) (chL : LinuxRV64.Choice) (fp : NoCompiler.Reg → Word) :
    AtEntry (regionDL fnL []) fnL.entry (initM elfL inL chL fp) :=
  fun _ h => absurd h init_pc

theorem h0 {inL : Linux.Input} {chL : LinuxRV64.Choice} (fp : NoCompiler.Reg → Word) :
    EntInv (regionDL fnL []) fnL.entry (initM elfL inL chL fp) :=
  fun _ hD => absurd hD init_pc

theorem h0r {inL : Linux.Input} {chL : LinuxRV64.Choice} (fp : NoCompiler.Reg → Word)
    (C : List Word) : RaInv (regionDL fnL []) C (initM elfL inL chL fp) :=
  fun _ hD => absurd hD init_pc

/-- Outside its text the original's image fetches nothing. -/
theorem fetch_none (pc : Word) (h : ¬ (pc - 0x8341c).toNat < 0x5974c) : imgL.fetch pc = none := by
  rw [Person.Orig.fetchL]
  unfold fetchG
  have hg : Person.Orig.getL (pc - 0x8341c).toNat = none := by
    unfold Person.Orig.getL; simp only [h, ↓reduceIte]
  split
  · rfl
  · simp only [hg, Option.bind_eq_bind, Option.bind_none]

/-- The CFI scan of the text, for every pc. -/
theorem cfi_all (hscan : scan2 (cfiOk imgL.fetch (regionDL fnL []) 0) 0x8341c 0x2cba6 = true)
    (pc : Word) : cfiOk imgL.fetch (regionDL fnL []) 0 pc = true := by
  by_cases hin : (pc - 0x8341c).toNat < 0x5974c
  · by_cases ha : aligned pc 2
    · refine scan2_sound hscan pc (by omega) ?_
      simp only [aligned] at ha; bv_omega
    · have hf : imgL.fetch pc = none := by
        rw [Person.Orig.fetchL]; simp [fetchG, ha]
      simp [cfiOk, hf]
  · simp [cfiOk, fetch_none pc hin]

theorem reg_all (hreg : scan4 (regionOk imgL.fetch (regionDL fnL []) fnL.entry) fnL.entry 35 = true) :
    ∀ pc, (regionDL fnL []).mem pc → (pc - fnL.entry).toNat % 4 = 0 →
      regionOk imgL.fetch (regionDL fnL []) fnL.entry pc = true := by
  intro pc hD ha
  have hm := (Person.L4Fast.region_mem pc).mp hD
  rw [show fnL.entry = 0x8dbf4 from rfl] at *
  exact scan4_sound hreg pc (by omega) ha

theorem noEcall_all (hno : scan2 (noEcall imgL.fetch) fnL.entry 70 = true) :
    ∀ pc, (regionDL fnL []).mem pc → noEcall imgL.fetch pc = true := by
  intro pc hD
  have hm := (Person.L4Fast.region_mem pc).mp hD
  rw [show fnL.entry = 0x8dbf4 from rfl] at hno
  by_cases ha : aligned pc 2
  · refine scan2_sound hno pc (by omega) ?_
    simp only [aligned] at ha; bv_omega
  · rw [Person.Orig.fetchL]; simp [noEcall, fetchG, ha]

theorem exits_all {K : DeadMap}
    (hex : scan4 (exitOk imgL.fetch (regionDL fnL []) K obsV) fnL.entry 35 = true) :
    ∀ pc, (regionDL fnL []).mem pc → (pc - fnL.entry).toNat % 4 = 0 →
      exitOk imgL.fetch (regionDL fnL []) K obsV pc = true := by
  intro pc hD ha
  have hm := (Person.L4Fast.region_mem pc).mp hD
  rw [show fnL.entry = 0x8dbf4 from rfl] at *
  exact scan4_sound hex pc (by omega) ha

theorem noEcall_of_all {K : DeadMap} (h : K.all (fun p => noEcall imgL.fetch p.1) = true) :
    ∀ p ∈ K, imgL.fetch p.1 ≠ some (.ordinary, 0x00000073) := by
  intro p hp
  have := List.all_eq_true.mp h p hp
  simpa [noEcall] using this

/-- **person L4, in place, the fast requant candidate, with the image checks as tool-checked
    hypotheses.** For coupled Linux handoffs of person-orig and person-fast with the same
    auxiliary vector and floating-point registers, system calls answered by a fixed environment
    `E`, and a dead map `K`, jumps `J` and call sites `C` that pass the tool's scans: both code
    images are loaded, and every run of the original from its initial state is matched by the
    candidate's from its own, the results equal but for memory in the 140 replaced bytes and the
    registers still dead (`K`). Hypotheses: see the module's doc. -/
theorem person_l4_fast_full (K : DeadMap) (J C : List Word)
    -- checked by the tool: no static successor of any 2-aligned pc of the original's text
    -- (0x5974c bytes at 0x8341c) lies in the region
    (hscan : scan2 (cfiOk imgL.fetch (regionDL fnL []) 0) 0x8341c 0x2cba6 = true)
    -- checked by the tool: requant's 35 words
    (hreg : scan4 (regionOk imgL.fetch (regionDL fnL []) fnL.entry) fnL.entry 35 = true)
    -- checked by the tool: the call sites `C`
    (hcalls : C.all (callOk imgL.fetch (regionDL fnL [])) = true)
    -- checked by the tool: no `ecall` in the region
    (hnoEcall : scan2 (noEcall imgL.fetch) fnL.entry 70 = true)
    -- checked by the tool: the region's static exits keep the observed registers
    (hexits : scan4 (exitOk imgL.fetch (regionDL fnL []) K obsV) fnL.entry 35 = true)
    -- checked by the tool: the return sites of `C` keep them
    (hret : retOk K obsV C = true)
    -- checked by the tool: no pc of the dead map is an `ecall`
    (hdeadEc : K.all (fun p => noEcall imgL.fetch p.1) = true)
    -- checked by the tool: the dead map's scans (original outside the region, candidate's region)
    (hdead : deadOkXE imgL.fetch (regionDL fnL []) K J = true)
    (hin : regionInOk imgR.fetch (regionDL fnL []) K obsV = true)
    (E : SysEnv) {inL inR : Linux.Input} {chL chR : LinuxRV64.Choice}
    (h : Linux.Coupled inL inR chL chR) (aux : chL.auxiliary = chR.auxiliary)
    (fp : NoCompiler.Reg → Word) (T : Typed.TokEnv)
    -- environment: the environment's answer depends only on the call's footprint
    (hloc : EnvLocal E linuxFoot)
    -- original-program obligation: the original never faults
    (hsafe : FaultFreeS (stepM E imgL) (inP fullDom) (initM elfL inL chL fp))
    -- original-program obligation: the original terminates
    (hterm : TermS (stepM E imgL) (inP fullDom) (initM elfL inL chL fp))
    -- original-program obligation: the original never enters requant partway (after a jalr or
    -- an ecall)
    (hdyn : DynHyp E imgL fullDom (initM elfL inL chL fp) (regionDL fnL []) fnL.entry)
    -- original-program obligation: the original enters requant dynamically only from `C`
    (hcall : CallHyp E imgL fullDom (initM elfL inL chL fp) (regionDL fnL []) fnL.entry C)
    -- original-program obligation: `sp` is 16-aligned at those call sites
    (hcallsp : CallSpHyp E imgL fullDom (initM elfL inL chL fp) C)
    -- input precondition (H-pre): at every entry of requant, `x`, `m` in int32, `s` in [−31, 31]
    (hpre : PreHyp E imgL fullDom (initM elfL inL chL fp) fnL T)
    -- original-program obligation: the original's stack stays above requant's code
    (hsp : SpHypM E imgL fullDom (initM elfL inL chL fp) (regionDL fnL []) 0x8dc80)
    -- original-program obligation: the original never reads requant's code as data (bases
    -- other than `sp`)
    (hrest : MissRestM E imgL fullDom (initM elfL inL chL fp) (regionDL fnL []) Z)
    -- original-program obligation: no system call of the original reads requant's code
    (hsysmiss : SysMissHyp E imgL fullDom (initM elfL inL chL fp) linuxFoot Z)
    -- original-program obligation: at the pcs of `J`, the jump's target keeps the registers dead
    (hjump : DeadJumpHyp E imgL fullDom (initM elfL inL chL fp) K J) :
    ImageLoaded imgL (initM elfL inL chL fp) ∧ ImageLoaded imgR (initM elfR inR chR fp) ∧
    Core.TotalRefine (stepM E imgL) (stepM E imgR) (inP fullDom) (inP fullDom)
      (InvV E imgL fullDom (initM elfL inL chL fp) (regionDL fnL []) fnL.entry Z K)
      (initM elfL inL chL fp) (initM elfR inR chR fp) :=
  have hscan := cfi_all hscan
  have hreg := reg_all hreg
  have hcalls : ∀ pc ∈ C, callOk imgL.fetch (regionDL fnL []) pc = true :=
    List.all_eq_true.mp hcalls
  have hcfi : CfiHyp E imgL fullDom (initM elfL inL chL fp) (regionDL fnL []) fnL.entry :=
    cfiHyp_of_scan (fun pc => cfiOk_strict _ hzero (hscan pc)) (atEntry0 inL chL fp) hdyn
  Person.L4Fast.person_l4_fast E h aux fp T K J hdead hin hsafe hterm hcfi
    (entryHyp_of_scanP T hcfi hscan hzero hreg hcalls hpre hent (h0 fp) hcall hcallsp)
    (missHypM_of_sp zone_below hsp hrest) hjump
    (exitHyp_of_scan hcfi hscan hzero hreg hcalls (h0 fp) (h0r fp C) hcall hcallsp
      (exits_all hexits) hret)
    (sysHypV_of_sysHypM (noEcall_of_all hdeadEc)
      (sysHyp_of_local hloc hsysmiss (noEcall_all hnoEcall) Person.L4Fast.hfetch))

end Person.L4FastFull

#print axioms Person.L4FastFull.person_l4_fast_full
