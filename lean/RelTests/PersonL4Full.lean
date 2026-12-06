import RelTests.PersonL4Hyps
import RelTests.PersonHyps

/-!
**person L4, candidate B2**, with every hypothesis discharged that the image checks discharge
(docs/implementation/replacement-notes.md §13–16). What remains is stated in the theorem, by category (§10):
- input contract (properties of the original that the user asserts): H-safe, H-term, H-dyn
  (`DynHyp`), H-call and H-callsp (`CallHyp`, `CallSpHyp`: requant is entered dynamically only from
  its 12 call sites, with `sp` 16-aligned), H-sp (`SpHypM`), H-miss-rest (`MissRestM`: **the original never reads requant's code as
  data** through a base other than `sp`) and
  H-sysmiss (`SysMissHyp`);
- explicit environment assumption: `EnvLocal E linuxFoot`.
H-cfi comes from the strict image scan (`PersonCfi.scan_strict`) and H-dyn, H-entry from J's
checks (`PersonHyps.person_entry`), H-miss from H-sp and H-miss-rest, H-sys from the environment's
locality and H-sysmiss (`PersonHyps.person_sys`). `elfL` is the parse of the file
(`PersonParsed.elfL_parsed`).
-/
namespace RelTests.PersonL4Full
open NoCompiler NoCompiler.Deployment NoCompiler.Rel NoCompiler.Rel.ReplaceCtxRV64
open NoCompiler.Rel.ReplaceMixed NoCompiler.Rel.ReplaceMixedElf RelTests.PersonL4 RelTests.PersonCfi
open NoCompiler.Rel.Replace.Safe (FaultFreeS TermS)
open RelTests.Requant.R

theorem person_l4_full (E : SysEnv) {inL inR : Linux.Input} {chL chR : LinuxRV64.Choice}
    (h : Linux.Coupled inL inR chL chR) (aux : chL.auxiliary = chR.auxiliary)
    (fp : NoCompiler.Reg → Word) (T : Typed.TokEnv)
    -- environment assumption: the environment's answer depends only on the call's footprint
    (hloc : EnvLocal E linuxFoot)
    -- input contract: the original never faults
    (hsafe : FaultFreeS (stepM E imgL) (inP fullDom) (initM elfL inL chL fp))
    -- input contract: the original terminates
    (hterm : TermS (stepM E imgL) (inP fullDom) (initM elfL inL chL fp))
    -- input contract: the original never enters requant partway (after a jalr or an ecall)
    (hdyn : DynHyp E imgL fullDom (initM elfL inL chL fp) (regionDL fnL []) fnL.entry)
    -- input contract: the original enters requant dynamically only from its 12 call sites
    (hcall : CallHyp E imgL fullDom (initM elfL inL chL fp) (regionDL fnL []) fnL.entry
      PersonHyps.callSites)
    -- input contract: `sp` is 16-aligned at those call sites
    (hcallsp : CallSpHyp E imgL fullDom (initM elfL inL chL fp) PersonHyps.callSites)
    -- input contract: the original's stack stays above requant's code
    (hsp : SpHypM E imgL fullDom (initM elfL inL chL fp) (regionDL fnL []) 0x8dc80)
    -- input contract: the original never reads requant's code as data
    (hrest : MissRestM E imgL fullDom (initM elfL inL chL fp) (regionDL fnL []) Z)
    -- input contract: no system call of the original reads requant's code
    (hsysmiss : SysMissHyp E imgL fullDom (initM elfL inL chL fp) linuxFoot Z) :
    Loaded imgL (initM elfL inL chL fp) ∧ Loaded imgR (initM elfR inR chR fp) ∧
    Core.TotalRefine (stepM E imgL) (stepM E imgR) (inP fullDom) (inP fullDom)
      (InvM E imgL fullDom (initM elfL inL chL fp) (regionDL fnL []) fnL.entry Z)
      (initM elfL inL chL fp) (initM elfR inR chR fp) :=
  PersonL4Hyps.person_l4_hyps E h aux fp T hsafe hterm hdyn
    (PersonHyps.person_entry E fp T scan_strict
      (cfiHyp_of_scan scan (atEntry0 inL chL fp) hdyn) hcall hcallsp)
    hsp hrest (PersonHyps.person_sys E fp hloc hsysmiss)

theorem person_prefix_full (E : SysEnv) {inL inR : Linux.Input} {chL chR : LinuxRV64.Choice}
    (h : Linux.Coupled inL inR chL chR) (aux : chL.auxiliary = chR.auxiliary)
    (fp : NoCompiler.Reg → Word) (T : Typed.TokEnv)
    -- environment assumption: the environment's answer depends only on the call's footprint
    (hloc : EnvLocal E linuxFoot)
    -- input contract: the original never faults
    (hsafe : FaultFreeS (stepM E imgL) (inP fullDom) (initM elfL inL chL fp))
    -- input contract: the original never enters requant partway (after a jalr or an ecall)
    (hdyn : DynHyp E imgL fullDom (initM elfL inL chL fp) (regionDL fnL []) fnL.entry)
    -- input contract: the original enters requant dynamically only from its 12 call sites
    (hcall : CallHyp E imgL fullDom (initM elfL inL chL fp) (regionDL fnL []) fnL.entry
      PersonHyps.callSites)
    -- input contract: `sp` is 16-aligned at those call sites
    (hcallsp : CallSpHyp E imgL fullDom (initM elfL inL chL fp) PersonHyps.callSites)
    -- input contract: the original's stack stays above requant's code
    (hsp : SpHypM E imgL fullDom (initM elfL inL chL fp) (regionDL fnL []) 0x8dc80)
    -- input contract: the original never reads requant's code as data
    (hrest : MissRestM E imgL fullDom (initM elfL inL chL fp) (regionDL fnL []) Z)
    -- input contract: no system call of the original reads requant's code
    (hsysmiss : SysMissHyp E imgL fullDom (initM elfL inL chL fp) linuxFoot Z)
    {x : RV64Mixed.State} (hx : Core.Steps (stepM E imgR) (inP fullDom) (initM elfR inR chR fp) x) :
    ∃ l r, ReachedM E imgL fullDom (initM elfL inL chL fp) l ∧
      Core.Steps (stepM E imgR) (inP fullDom) x r ∧ AgM Z l r :=
  PersonL4Hyps.person_prefix_hyps E h aux fp T hsafe hdyn
    (PersonHyps.person_entry E fp T scan_strict
      (cfiHyp_of_scan scan (atEntry0 inL chL fp) hdyn) hcall hcallsp)
    hsp hrest (PersonHyps.person_sys E fp hloc hsysmiss) hx

#print axioms person_l4_full
#print axioms person_prefix_full

end RelTests.PersonL4Full
