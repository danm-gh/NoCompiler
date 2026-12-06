import RelTests.PersonCfi
import NoCompiler.Rel.ReplaceMixedMiss

/-!
person L4 (candidate B2) with the hypotheses discharged so far (docs/implementation/replacement-notes.md §14–15):
- H-cfi, by the image scan of `RelTests/PersonCfi`; H-dyn remains;
- H-miss, for `sp`-based loads, by H-sp: the stack stays at least 2048 bytes above requant's code,
  which ends at 0x8dc80. H-miss-rest remains, for loads with another base.

Remaining hypotheses: H-safe and H-term (input contract), H-dyn, H-entry, H-sp, H-miss-rest and
H-sys.
-/
namespace RelTests.PersonL4Hyps
open NoCompiler NoCompiler.Deployment NoCompiler.Rel NoCompiler.Rel.ReplaceCtxRV64
open NoCompiler.Rel.ReplaceMixed NoCompiler.Rel.ReplaceMixedElf RelTests.PersonL4 RelTests.PersonCfi
open NoCompiler.Rel.Replace.Safe (FaultFreeS TermS)
open RelTests.Requant.R

theorem zone_below (x : Word) (h : Z x) : x.toNat < 0x8dc80 := by
  simp only [Z, inRegion, decide_eq_true_eq] at h
  omega

/-- **person L4, candidate B2**: H-cfi discharged but for H-dyn, H-miss but for H-sp and
    H-miss-rest. -/
theorem person_l4_hyps (E : SysEnv) {inL inR : Linux.Input} {chL chR : LinuxRV64.Choice}
    (h : Linux.Coupled inL inR chL chR) (aux : chL.auxiliary = chR.auxiliary)
    (fp : NoCompiler.Reg → Word) (T : Typed.TokEnv)
    (hsafe : FaultFreeS (stepM E imgL) (inP fullDom) (initM elfL inL chL fp))
    (hterm : TermS (stepM E imgL) (inP fullDom) (initM elfL inL chL fp))
    (hdyn : DynHyp E imgL fullDom (initM elfL inL chL fp) (regionDL fnL []) fnL.entry)
    (hentry : EntryHypM E imgL fullDom (initM elfL inL chL fp) fnL T)
    (hsp : SpHypM E imgL fullDom (initM elfL inL chL fp) (regionDL fnL []) 0x8dc80)
    (hrest : MissRestM E imgL fullDom (initM elfL inL chL fp) (regionDL fnL []) Z)
    (hsys : SysHypM E imgL imgR fullDom (initM elfL inL chL fp) Z) :
    Loaded imgL (initM elfL inL chL fp) ∧ Loaded imgR (initM elfR inR chR fp) ∧
    Core.TotalRefine (stepM E imgL) (stepM E imgR) (inP fullDom) (inP fullDom)
      (InvM E imgL fullDom (initM elfL inL chL fp) (regionDL fnL []) fnL.entry Z)
      (initM elfL inL chL fp) (initM elfR inR chR fp) :=
  person_l4_dyn E h aux fp T hsafe hterm hdyn hentry (missHypM_of_sp zone_below hsp hrest) hsys

/-- **person, prefixes, candidate B2**, with the same hypotheses but H-term. -/
theorem person_prefix_hyps (E : SysEnv) {inL inR : Linux.Input} {chL chR : LinuxRV64.Choice}
    (h : Linux.Coupled inL inR chL chR) (aux : chL.auxiliary = chR.auxiliary)
    (fp : NoCompiler.Reg → Word) (T : Typed.TokEnv)
    (hsafe : FaultFreeS (stepM E imgL) (inP fullDom) (initM elfL inL chL fp))
    (hdyn : DynHyp E imgL fullDom (initM elfL inL chL fp) (regionDL fnL []) fnL.entry)
    (hentry : EntryHypM E imgL fullDom (initM elfL inL chL fp) fnL T)
    (hsp : SpHypM E imgL fullDom (initM elfL inL chL fp) (regionDL fnL []) 0x8dc80)
    (hrest : MissRestM E imgL fullDom (initM elfL inL chL fp) (regionDL fnL []) Z)
    (hsys : SysHypM E imgL imgR fullDom (initM elfL inL chL fp) Z)
    {x : RV64Mixed.State} (hx : Core.Steps (stepM E imgR) (inP fullDom) (initM elfR inR chR fp) x) :
    ∃ l r, ReachedM E imgL fullDom (initM elfL inL chL fp) l ∧
      Core.Steps (stepM E imgR) (inP fullDom) x r ∧ AgM Z l r :=
  person_prefix_dyn E h aux fp T hsafe hdyn hentry (missHypM_of_sp zone_below hsp hrest) hsys hx

#print axioms person_l4_hyps
#print axioms person_prefix_hyps

end RelTests.PersonL4Hyps
