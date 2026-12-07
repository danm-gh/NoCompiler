import RelTests.PersonL4Fast
import RelTests.PersonL4FastChecks
import NoCompiler.Rel.ReplaceMixedMiss

/-!
# person L4, fast candidate, with the hypotheses the image checks discharge

`person_l4_fast` (`PersonL4Fast`) with H-cfi, H-entry, H-miss, H-exit and H-sys reduced, as for
candidate B2 (`PersonL4Full`), to what the checks over person-orig's image leave
(docs/implementation/replacement-notes.md §10, §13–16). The original's requant region, entry,
call sites and image are those of B2's theorem, so B2's checks serve (`regEq`, `entEq`):
- H-cfi: the strict image scan (`PersonCfi.scan_strict`, `cfiHyp_of_scan`) leaves H-dyn;
- H-entry: requant's words, its 18 call sites, the strict scan (`PersonHyps`,
  `entryHyp_of_scanP`) leave H-call, H-callsp and H-pre (the fast candidate's signature has
  argument ranges, so the precondition is not free as B2's);
- H-miss: H-sp (the stack stays above requant's code) and H-miss-rest (`missHypM_of_sp`);
- H-exit: the region's static exits and the return sites of the call sites checked against the
  certificate's observation (`exit_scan`, `ret_ok`, `exitHyp_of_scan`), with H-call and H-callsp;
- H-sys with dead registers: no pc of the dead map is an `ecall` (`deadK_noEcall`), so it follows
  from H-sys (`sysHypV_of_sysHypM`), which follows from the environment's locality and
  H-sysmiss (`sysHyp_of_local`).

What remains, by class:
- original-program obligations: H-safe, H-term, H-dyn, H-call, H-callsp, H-sp, H-miss-rest,
  H-sysmiss, H-deadjump (22 pcs);
- input precondition: H-pre (`x`, `m` in int32, `s` in [−31, 31] at every entry of requant);
- environment: `EnvLocal E linuxFoot`.
-/

namespace RelTests.PersonL4FastFull
open NoCompiler NoCompiler.Deployment NoCompiler.Rel NoCompiler.Rel.ReplaceCtxRV64
open NoCompiler.Rel.ReplaceMixed NoCompiler.Rel.ReplaceMixedElf
open NoCompiler.Rel.Replace.Safe (FaultFreeS TermS)
open RelTests.PersonL4 (elfL imgL)
open RelTests.PersonRqFastL4 (fnL obsV)
open RelTests.PersonL4Fast (elfR imgR deadK jumpsX Z)

/-- The fast candidate's region is B2's: requant's 140 bytes. -/
theorem regEq : regionDL fnL [] = regionDL RelTests.Requant.R.fnL [] :=
  RelTests.PersonL4Fast.region_eq.trans RelTests.PersonHyps.region_eq.symm

theorem entEq : fnL.entry = RelTests.Requant.R.fnL.entry := rfl

theorem zone_below (x : Word) (h : Z x) : x.toNat < 0x8dc80 := by
  simp only [Z, inRegion, decide_eq_true_eq] at h
  omega

theorem init_pc {inL : Linux.Input} {chL : LinuxRV64.Choice} {fp : NoCompiler.Reg → Word} :
    ¬ (regionDL fnL []).mem (initM elfL inL chL fp).integer.pc := by
  have : (initM elfL inL chL fp).integer.pc = 0x8341c := rfl
  rw [this, RelTests.PersonL4Fast.region_mem]
  decide

section
variable (E : SysEnv) {inL : Linux.Input} {chL : LinuxRV64.Choice} (fp : NoCompiler.Reg → Word)

theorem hcfi_of (hdyn : DynHyp E imgL fullDom (initM elfL inL chL fp) (regionDL fnL []) fnL.entry) :
    CfiHyp E imgL fullDom (initM elfL inL chL fp) (regionDL fnL []) fnL.entry := by
  rw [regEq, entEq] at hdyn ⊢
  exact cfiHyp_of_scan RelTests.PersonCfi.scan (RelTests.PersonCfi.atEntry0 inL chL fp) hdyn

theorem hscan (pc : Word) : cfiOk imgL.fetch (regionDL fnL []) 0 pc = true := by
  rw [regEq]; exact RelTests.PersonCfi.scan_strict pc

theorem hzero : ¬ (regionDL fnL []).mem 0 := by rw [regEq]; exact RelTests.PersonHyps.zero_out

theorem hreg : ∀ pc, (regionDL fnL []).mem pc → (pc - fnL.entry).toNat % 4 = 0 →
    regionOk imgL.fetch (regionDL fnL []) fnL.entry pc = true := by
  rw [regEq, entEq]; exact RelTests.PersonHyps.region_ok'

theorem hcalls : ∀ pc ∈ RelTests.PersonHyps.callSites,
    callOk imgL.fetch (regionDL fnL []) pc = true := by
  rw [regEq]; exact RelTests.PersonHyps.calls_ok

theorem hent : (regionDL fnL []).mem fnL.entry := by
  rw [regEq, entEq]; exact RelTests.PersonHyps.entry_mem

theorem h0 : EntInv (regionDL fnL []) fnL.entry (initM elfL inL chL fp) :=
  fun _ hD => absurd hD init_pc

theorem h0r : RaInv (regionDL fnL []) RelTests.PersonHyps.callSites (initM elfL inL chL fp) :=
  fun _ hD => absurd hD init_pc

theorem hexits : ∀ pc, (regionDL fnL []).mem pc → (pc - fnL.entry).toNat % 4 = 0 →
    exitOk imgL.fetch (regionDL fnL []) deadK obsV pc = true := by
  intro pc hD ha
  have hm := (RelTests.PersonL4Fast.region_mem pc).mp hD
  rw [show fnL.entry = 0x8dbf4 from rfl] at ha
  rw [show regionDL fnL [] = [(0x8dbf4, 140)] from RelTests.PersonL4Fast.region_eq,
    RelTests.PersonL4.fetchL]
  exact scan4_sound RelTests.PersonL4Fast.exit_scan pc (by omega) ha

theorem hnoEcall : ∀ pc, (regionDL fnL []).mem pc → noEcall imgL.fetch pc = true := by
  rw [regEq]; exact RelTests.PersonHyps.noEcall_ok

end

/-- **person L4, in place, the fast requant candidate, with the hypotheses the image checks
    discharge.** `person_l4_fast` with H-cfi, H-entry, H-miss, H-exit and H-sys from the checks
    and the remaining hypotheses (module doc). For coupled Linux handoffs of person-orig and
    person-fast with the same auxiliary vector and floating-point registers, system calls
    answered by a fixed environment `E`: both code images are loaded, and every run of the
    original from its initial state is matched by the candidate's from its own, the results equal
    but for memory in the 140 replaced bytes and the registers still dead (`deadK`). -/
theorem person_l4_fast_full (E : SysEnv) {inL inR : Linux.Input} {chL chR : LinuxRV64.Choice}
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
    -- original-program obligation: the original enters requant dynamically only from its 18
    -- call sites
    (hcall : CallHyp E imgL fullDom (initM elfL inL chL fp) (regionDL fnL []) fnL.entry
      RelTests.PersonHyps.callSites)
    -- original-program obligation: `sp` is 16-aligned at those call sites
    (hcallsp : CallSpHyp E imgL fullDom (initM elfL inL chL fp) RelTests.PersonHyps.callSites)
    -- input precondition (H-pre): at every entry of requant, `x`, `m` in int32, `s` in [−31, 31]
    (hpre : PreHyp E imgL fullDom (initM elfL inL chL fp) fnL T)
    -- original-program obligation: the original's stack stays above requant's code
    (hsp : SpHypM E imgL fullDom (initM elfL inL chL fp) (regionDL fnL []) 0x8dc80)
    -- original-program obligation: the original never reads requant's code as data (bases
    -- other than `sp`)
    (hrest : MissRestM E imgL fullDom (initM elfL inL chL fp) (regionDL fnL []) Z)
    -- original-program obligation: no system call of the original reads requant's code
    (hsysmiss : SysMissHyp E imgL fullDom (initM elfL inL chL fp) linuxFoot Z)
    -- original-program obligation: at the 22 pcs of `jumpsX`, the jump's target keeps the
    -- registers dead
    (hjump : DeadJumpHyp E imgL fullDom (initM elfL inL chL fp) deadK jumpsX) :
    ImageLoaded imgL (initM elfL inL chL fp) ∧ ImageLoaded imgR (initM elfR inR chR fp) ∧
    Core.TotalRefine (stepM E imgL) (stepM E imgR) (inP fullDom) (inP fullDom)
      (InvV E imgL fullDom (initM elfL inL chL fp) (regionDL fnL []) fnL.entry Z deadK)
      (initM elfL inL chL fp) (initM elfR inR chR fp) :=
  have hcfi := hcfi_of E fp hdyn
  RelTests.PersonL4Fast.person_l4_fast E h aux fp T hsafe hterm hcfi
    (entryHyp_of_scanP T hcfi hscan hzero hreg hcalls hpre hent (h0 fp) hcall hcallsp)
    (missHypM_of_sp zone_below hsp hrest) hjump
    (exitHyp_of_scan hcfi hscan hzero hreg hcalls (h0 fp) (h0r fp) hcall hcallsp hexits
      RelTests.PersonL4Fast.ret_ok)
    (sysHypV_of_sysHypM RelTests.PersonL4Fast.deadK_noEcall
      (sysHyp_of_local hloc hsysmiss hnoEcall RelTests.PersonL4Fast.hfetch))

end RelTests.PersonL4FastFull

#print axioms RelTests.PersonL4FastFull.person_l4_fast_full
