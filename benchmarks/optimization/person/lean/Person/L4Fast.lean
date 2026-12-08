import Person.L4FastImg
import Person.RqFastL4Region
import NoCompiler.Rel.Replacement.Mixed.DeadEntry

/-!
# person L4: requant replaced in place by the fast candidate (mixed-width RV64, Linux handoff)

The original is `examples/deploy/person-orig.elf` (TFLM person detection, static RV64GC
`ET_EXEC`); the candidate is the same file with the 140 bytes of
`tflite::micro::MultiplyByQuantizedMultiplier` at `0x8dbf4` replaced by the fast 76-byte requant
candidate padded with `nop`s (`examples/rel/requant_fast_pad.s`; `Person.L4FastImg`).

Composed, checked by the kernel; axioms: the standard ones, `bv_decide`'s native axioms (the
region's 12 goals) and `native_decide`'s (the region's checks; benchmarks/optimization/person/README.md):
- the region (`Person.RqFastL4.region_equiv`): the original's requant and the candidate agree on
  every register but a1–a7 and on memory, from the original's signature (its argument ranges);
  path check `checkVH` with the 12 goals proved by `bv_decide` (`Person.RqGoals`);
- the registers a1–a7 that the two leave different are dead: a dead map `K` (the tool's, from
  `nocompiler equiv l4 … --dead-regs a1,…,a7`), scanned in the original outside the region
  (`deadOkXE`, with H-deadjump at the pcs `J` of the indirect jumps and returns the scan does not
  follow) and in the candidate's region from its entry (`regionInOk`: callers call requant again
  before overwriting a3–a7, so these may differ when the region is entered again;
  `Rel/Replacement/Mixed/DeadEntry`). Both scans are hypotheses **checked by the tool** (l4gen's
  precheck); `PersonScan.Dead` checks them in the kernel for person's map (opt-in);
- the images, the fetches outside the region, the initial states (`Person.L4FastImg`, as
  `Person.Orig`).

Hypotheses (docs/implementation/replacement-notes.md §10, §14), all on the original's run from its
initial state `s0`:
- the two dead-map scans (`hdead`, `hin`): checked by the tool;
- H-safe, H-term (`hsafe`, `hterm`): original-program obligations;
- H-cfi (`hcfi`): the region is entered only at its entry, left only by its return;
  original-program obligation;
- H-entry (`hentry`): at every entry of requant, the calling convention and the signature's
  precondition (H-pre: `x`, `m` in int32, `s` in [−31, 31]); input precondition / original-program
  obligation;
- H-miss (`hmiss`): no code outside the region reads the replaced bytes; original-program
  obligation;
- H-deadjump (`hjump`): at the pcs of `J`, the jump's target keeps the registers dead;
  original-program obligation;
- H-exit (`hexit`): the region is left only to a pc whose dead set the certificate's
  observation covers; original-program obligation;
- H-sys with dead registers (`hsys`): the environment answers system calls from agreeing states
  with agreeing states; environment.
-/

set_option maxRecDepth 100000

namespace Person.L4Fast
open NoCompiler NoCompiler.Deployment NoCompiler.Rel NoCompiler.Rel.ReplaceCtxRV64
open NoCompiler.Rel.ReplaceMixed NoCompiler.Rel.ReplaceMixedElf
open NoCompiler.Rel.Replace.Safe (FaultFreeS TermS)
open Person.Orig (elfL imgL fetchL byteL imgL_size)
open Person.RqFastL4 (fnL fnR obsV region_equiv)

/-- **person L4, in place, the fast requant candidate.** For coupled Linux handoffs of person-orig
    and person-fast (person-orig with requant's 140 bytes replaced by the fast candidate) with
    the same auxiliary vector, the same floating-point registers and system calls answered by a
    fixed environment `E`: both code images are loaded, and every run of the original from its
    initial state is matched by the candidate's from its own, the results equal but for memory in
    the 140 replaced bytes and the registers still dead (`K`; a finished process is observed
    by its trace, exit and memory). Hypotheses: see the module's doc. -/
theorem person_l4_fast (E : SysEnv) {inL inR : Linux.Input} {chL chR : LinuxRV64.Choice}
    (h : Linux.Coupled inL inR chL chR) (aux : chL.auxiliary = chR.auxiliary)
    (fp : NoCompiler.Reg → Word) (T : Typed.TokEnv) (K : DeadMap) (J : List Word)
    -- checked by the tool: the dead map's scan of the original outside the region
    (hdead : deadOkXE imgL.fetch (regionDL fnL []) K J = true)
    -- checked by the tool: the dead map's scan of the candidate's region from its entry
    (hin : regionInOk imgR.fetch (regionDL fnL []) K obsV = true)
    (hsafe : FaultFreeS (stepM E imgL) (inP fullDom) (initM elfL inL chL fp))
    (hterm : TermS (stepM E imgL) (inP fullDom) (initM elfL inL chL fp))
    (hcfi : CfiHyp E imgL fullDom (initM elfL inL chL fp) (regionDL fnL []) fnL.entry)
    (hentry : EntryHypM E imgL fullDom (initM elfL inL chL fp) fnL T)
    (hmiss : MissHypM E imgL fullDom (initM elfL inL chL fp) (regionDL fnL []) Z)
    (hjump : DeadJumpHyp E imgL fullDom (initM elfL inL chL fp) K J)
    (hexit : ExitHyp E imgL fullDom (initM elfL inL chL fp) (regionDL fnL []) K obsV)
    (hsys : SysHypV E imgL imgR fullDom (initM elfL inL chL fp) Z K) :
    ImageLoaded imgL (initM elfL inL chL fp) ∧ ImageLoaded imgR (initM elfR inR chR fp) ∧
    Core.TotalRefine (stepM E imgL) (stepM E imgR) (inP fullDom) (inP fullDom)
      (InvV E imgL fullDom (initM elfL inL chL fp) (regionDL fnL []) fnL.entry Z K)
      (initM elfL inL chL fp) (initM elfR inR chR fp) :=
  ⟨imageLoaded_of (img := imgL) fun i hi => byteL i (imgL_size ▸ hi),
    imageLoaded_of (img := imgR) fun i hi => byteR i (imgR_size ▸ hi),
    refineVSE (region_equiv T) bindL bindR hfetch (fun _ _ => fullDom_mem _) hin
      (agm_initial h aux entry_eq same_bytes fp) hsafe hterm hcfi
      (entryHypE_typed hentry (rdHyp_of_noFp _ _ _ _ noFp_ok)) hmiss
      (deadStepHypOut_of_scanXE hdead hmiss hjump) hexit hsys⟩

end Person.L4Fast

#print axioms Person.L4Fast.person_l4_fast
