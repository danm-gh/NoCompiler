import RelTests.PersonHyps
import RelTests.PersonL4Hyps

/-!
# person L4 under its input contracts

`person_l4_contracts` is `person_l4` (candidate B2, mixed-width RV64, the real ELF) with every
hypothesis that a check discharges removed (docs/rel/replacement.md §14–16). What remains is
- **input contracts** of the original program (asserted by the user, docs/rel/replacement.md §10):
  H-safe and H-term (`FaultFreeS`, `TermS`), H-dyn (`DynHyp`), H-call (`CallHyp`, supported by the
  address-taken scan `RelTests.PersonAddr`), H-callsp (`CallSpHyp`), H-sp (`SpHypM`), H-miss-rest
  (`MissRestM`) and H-sysmiss (`SysMissHyp`);
- the **environment assumption** `EnvLocal E linuxFoot` (with the coupling of the two processes).
-/
namespace RelTests.PersonL4Contracts
open NoCompiler NoCompiler.Deployment NoCompiler.Rel NoCompiler.Rel.ReplaceCtxRV64
open NoCompiler.Rel.ReplaceMixed NoCompiler.Rel.ReplaceMixedElf RelTests.PersonL4
open NoCompiler.Rel.Replace.Safe (FaultFreeS TermS)
open RelTests.Requant.R RelTests.PersonHyps

/-- **person L4, candidate B2, under its input contracts and environment locality.** -/
theorem person_l4_contracts (E : SysEnv) {inL inR : Linux.Input} {chL chR : LinuxRV64.Choice}
    (h : Linux.Coupled inL inR chL chR) (aux : chL.auxiliary = chR.auxiliary)
    (fp : NoCompiler.Reg → Word) (T : Typed.TokEnv)
    (hsafe : FaultFreeS (stepM E imgL) (inP fullDom) (initM elfL inL chL fp))
    (hterm : TermS (stepM E imgL) (inP fullDom) (initM elfL inL chL fp))
    (hdyn : DynHyp E imgL fullDom (initM elfL inL chL fp) (regionDL fnL []) fnL.entry)
    (hcall : CallHyp E imgL fullDom (initM elfL inL chL fp) (regionDL fnL []) fnL.entry callSites)
    (hcallsp : CallSpHyp E imgL fullDom (initM elfL inL chL fp) callSites)
    (hsp : SpHypM E imgL fullDom (initM elfL inL chL fp) (regionDL fnL []) 0x8dc80)
    (hrest : MissRestM E imgL fullDom (initM elfL inL chL fp) (regionDL fnL []) Z)
    (hloc : EnvLocal E linuxFoot)
    (hsysmiss : SysMissHyp E imgL fullDom (initM elfL inL chL fp) linuxFoot Z) :
    Loaded imgL (initM elfL inL chL fp) ∧ Loaded imgR (initM elfR inR chR fp) ∧
    Core.TotalRefine (stepM E imgL) (stepM E imgR) (inP fullDom) (inP fullDom)
      (InvM E imgL fullDom (initM elfL inL chL fp) (regionDL fnL []) fnL.entry Z)
      (initM elfL inL chL fp) (initM elfR inR chR fp) :=
  RelTests.PersonL4Hyps.person_l4_hyps E h aux fp T hsafe hterm hdyn
    (person_entry E fp T hdyn hcall hcallsp) hsp hrest (person_sys E fp hloc hsysmiss)

#print axioms person_l4_contracts

end RelTests.PersonL4Contracts
