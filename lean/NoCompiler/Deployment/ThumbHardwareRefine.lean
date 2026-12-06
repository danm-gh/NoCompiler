import NoCompiler.ISA.Armv7EM.Adequacy
import NoCompiler.ISA.Armv7EM.Rel.Main
import NoCompiler.Generic.Rel.Entries
import NoCompiler.Core.Refine

namespace NoCompiler.Armv7em

private theorem le_top (P : Perm32) : P.le Perm32.top :=
  ⟨fun _ _ => Perm32.top_readable _, fun _ _ => Perm32.top_writable _⟩

/-- Transfer any finished hardware run to the machine used by the relational checker. -/
theorem HwRun.toProofRun {prof : Profile} {c : Code} {P : Perm32} {D : Dom32}
    {Q : State → Prop} {s t : State} (run : HwRun prof D s t) (final : ¬ InD D t)
    (typed : Exec prof c P D Q s) (load : c.Loaded s.mem) (protect : Protected c P) :
    Core.Run (Step prof c Perm32.top) (InD D) s t := by
  induction run with
  | refl => exact .done final
  | step inside step _ ih =>
    cases typed with
    | done stop => exact False.elim (stop.1 inside)
    | step _ next tail =>
      obtain ⟨_, witness⟩ := next
      have checked := HwStep.toStep load witness step
      exact .step inside (checked.mono (le_top P))
        (ih final (tail _ checked) (Loaded.of_step load protect checked))

/-- A finished relational proof run of a typed program is realized by
hardware steps from its own loaded memory. -/
theorem proofRun_toHw {prof : Profile} {c : Code} {P : Perm32} {D : Dom32}
    {Q : State → Prop} {s t : State} (run : Core.Run (Step prof c Perm32.top) (InD D) s t)
    (typed : Exec prof c P D Q s) (load : c.Loaded s.mem) (protect : Protected c P) :
    HwRun prof D s t ∧ ¬ InD D t := by
  induction run with
  | done stop => exact ⟨.refl _, stop⟩
  | step inside step _ ih =>
    cases typed with
    | done stop => exact False.elim (stop.1 inside)
    | step _ next tail =>
      obtain ⟨_, witness⟩ := next
      have checked := Step.restrict witness step
      obtain ⟨hardwareTail, outside⟩ := ih (tail _ checked) (Loaded.of_step load protect checked)
      exact ⟨.step inside (checked.toHw load) hardwareTail, outside⟩

/-- A checked typed execution has a finished hardware run from its loaded image. -/
theorem Exec.finishesHardware {prof : Profile} {c : Code} {P : Perm32} {D : Dom32}
    {Q : State → Prop} {s : State} (typed : Exec prof c P D Q s)
    (loaded : c.Loaded s.mem) (protect : Protected c P) :
    ∃ t, HwRun prof D s t ∧ ¬ InD D t ∧ Q t := by
  obtain ⟨t, run, post⟩ := Core.Exec.run_exists (fun _ _ h => Step.mono (le_top P) h) typed
  obtain ⟨hardware, outside⟩ := proofRun_toHw run typed loaded protect
  exact ⟨t, hardware, outside, post⟩

/-- Refinement between two separately loaded programs on their finished
hardware executions. The left witness comes from the checked replacement
result, and both directions preserve the actual exit states. -/
theorem partialRefine_hardware {prof : Profile} {cL cR : Code} {PL PR : Perm32} {DL DR : Dom32}
    {QL QR : State → Prop} {obs : State → State → Prop} {s t : State}
    (replacement : Core.PartialRefine (Step prof cL Perm32.top) (Step prof cR Perm32.top)
      (InD DL) (InD DR) obs s t)
    (typedL : Exec prof cL PL DL QL s) (typedR : Exec prof cR PR DR QR t)
    (loadedL : cL.Loaded s.mem) (loadedR : cR.Loaded t.mem)
    (protectedL : Protected cL PL) (protectedR : Protected cR PR)
    {r : State} (right : HwRun prof DR t r) (final : ¬ InD DR r) :
    ∃ l, HwRun prof DL s l ∧ ¬ InD DL l ∧ obs l r := by
  obtain ⟨l, proofL, observed⟩ := replacement r
    (right.toProofRun final typedR loadedR protectedR)
  obtain ⟨hardwareL, outside⟩ := proofRun_toHw proofL typedL loadedL protectedL
  exact ⟨l, hardwareL, outside, observed⟩

open NoCompiler.Rel NoCompiler.Generic.Rel in
/-- A shared related-entry certificate compares the exits of the real Thumb
programs without requiring equal Flash bytes at the two entries. -/
theorem checked_related_hardware {prof : Profile} {cL cR : Code} {PL PR : Perm32}
    {DL DR : Dom32} {QL QR : State → Prop} {eL eR : NoCompiler.Word}
    {X : Cert} {shared : List Nat} {s t r : State}
    (checked : checkRelated (Rel.isa prof) (decArithWith (refutesT X.table X.search))
      Rel.keepRegs cL DL eL cR DR eR X shared = true)
    (pc : (Rel.mach prof).pc s = eL) (live : (Rel.mach prof).live s)
    (it : (Rel.mach prof).xinit s)
    (entries : RelatedEntry (M := Rel.mach prof) X shared eR s t)
    (retL : ¬ (Rel.mach prof).inDom DL ((Rel.mach prof).retPc
      ((Rel.mach prof).reg s (Rel.isa prof).ra)))
    (retR : ¬ (Rel.mach prof).inDom DR ((Rel.mach prof).retPc
      ((Rel.mach prof).reg s (Rel.isa prof).ra)))
    (link : (Rel.mach prof).retOk ((Rel.mach prof).reg s (Rel.isa prof).ra))
    (pre : ∀ fact ∈ X.pre, fact.B (relatedEnv (M := Rel.mach prof) X s t) = true)
    (typedL : Exec prof cL PL DL QL s) (typedR : Exec prof cR PR DR QR t)
    (loadedL : cL.Loaded s.mem) (loadedR : cR.Loaded t.mem)
    (protectedL : Protected cL PL) (protectedR : Protected cR PR)
    (right : HwRun prof DR t r) (final : ¬ InD DR r) :
    ∃ l, HwRun prof DL s l ∧ ¬ InD DL l ∧
      NoCompiler.Rel.Gen.FinalFrom (M := Rel.mach prof) Rel.keepRegs (Rel.isa prof) X.outs X.zone s l r
        ((Rel.mach prof).mem t) := by
  apply partialRefine_hardware _ typedL typedR loadedL loadedR protectedL protectedR right final
  intro r proofR
  obtain ⟨l, proofL, _⟩ := Core.Exec.run_exists (fun _ _ h => Step.mono (le_top PL) h) typedL
  have leftRun : Core.Run ((Rel.mach prof).step cL) ((Rel.mach prof).inD DL) s l := by
    rw [← Rel.inD_eq_mach]
    exact proofL
  have rightRun : Core.Run ((Rel.mach prof).step cR) ((Rel.mach prof).inD DR) t r := by
    rw [← Rel.inD_eq_mach]
    exact proofR
  exact ⟨l, proofL, checkRelated_sound (Rel.sym_sound prof)
    (decArithWith_sound (refutesT_sound X.table X.search)) checked
    pc live it entries retL retR link pre leftRun rightRun⟩

end NoCompiler.Armv7em
