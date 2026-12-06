import NoCompiler.Rel.Replacement.Composition.Safe
import NoCompiler.Rel.Replacement.Context.RV64
import NoCompiler.Typed.Checker.Soundness.Prog

/-!
Safety beside equivalence for an RV64 whole-program replacement (P1-E 1, docs/implementation/replacement-notes.md
§6): the candidate's memory safety and fault freedom on the same machine, permission and
contract as the refinement of `Rel/ReplaceCtxRV64.wholeRefine`.

- The machine: `stepOf c = Step c Perm.top` (the hardware: every instruction, `ecall` with any
  kernel answer `Sys`); the permission-checked machine `Step c P`; the domain `inDom D`. Safety is
  `Safe.SafeS`/`Safe.FaultFreeS` of this pair: RV64 is an instance of the generic judgements
  (`Rel/ReplaceSafe`), with permission locality `Step.restrict`.
- The permission and the contract: `main`'s signature (`Sig.spec`, `Spec.perm`), the same as the
  precondition of the refinement.
- `safe_of_meets`: a function meeting its signature is safe, fault free and total on the hardware
  machine from every admitted entry.
- The candidate's typed check reuses the original's: `Fn.check` reads the image only at the
  function's points (`Fn.check_congr`), and `Prog.check` is the per-function checks plus a cheap
  environment part (`Prog.check_iff`). An unchanged function's check on the original image is its
  check on the candidate when the candidate decodes the same at its points (no re-typing).
- `safe_equiv`: **the joint theorem**: total refinement of the original by the candidate
  (`wholeRefine`) and the candidate memory safe under `main`'s permission, fault free and total
  inside the candidate's domain.
-/
namespace NoCompiler.Typed

/-! ## The typed check reads the image only at the function's points -/

theorem Fn.instr_congr (f : Fn) {c c' : Code} {k : Nat}
    (h : c.instr (f.pcOf k) = c'.instr (f.pcOf k)) : f.instr c k = f.instr c' k := by
  unfold Fn.instr
  rw [Code.instrK_eq, Code.instrK_eq, h]

theorem Fn.check_congr (f : Fn) {c c' : Code}
    (h : ∀ k < f.size, c.instr (f.pcOf k) = c'.instr (f.pcOf k)) : f.check c = f.check c' := by
  have e : (List.range f.size).all (f.instr c) = (List.range f.size).all (f.instr c') := by
    apply Bool.eq_iff_iff.2
    simp only [List.all_eq_true, List.mem_range]
    exact ⟨fun H k hk => (f.instr_congr (h k hk)) ▸ H k hk,
      fun H k hk => (f.instr_congr (h k hk)).symm ▸ H k hk⟩
  unfold Fn.check; rw [e]

/-- The same decoded instructions at the function's points, as a `Bool` (one decode per point,
    no typing). -/
def Fn.sameAt (f : Fn) (c c' : Code) : Bool :=
  (List.range f.size).all fun k => c.instr (f.pcOf k) == c'.instr (f.pcOf k)

theorem Fn.sameAt_sound {f : Fn} {c c' : Code} (h : f.sameAt c c' = true) :
    ∀ k < f.size, c.instr (f.pcOf k) = c'.instr (f.pcOf k) := by
  intro k hk
  unfold Fn.sameAt at h
  simpa using List.all_eq_true.1 h k (List.mem_range.2 hk)

/-- An unchanged function's check carries over to an image that decodes the same at its points. -/
theorem Fn.check_of_same {f : Fn} {c c' : Code} (h : f.check c = true) (hs : f.sameAt c c' = true) :
    f.check c' = true := by
  rw [← f.check_congr (Fn.sameAt_sound hs)]; exact h

namespace Prog

/-- `Prog.check` without the per-function checks: the signatures, the call environment and the
    callees' domains (arithmetic only). -/
def checkEnv : Env → List Fn → Bool
  | _, [] => true
  | E, f :: fs => !f.sig.isPartial && f.callsOk E && checkEnv ((f.entry, f.sig, f.domIn E) :: E) fs

/-- `Prog.check` is every function's own check and the environment part. -/
theorem check_iff {c : Code} : ∀ {E : Env} {fs : List Fn},
    Prog.check c E fs = true ↔ (∀ f ∈ fs, f.check c = true) ∧ checkEnv E fs = true
  | _, [] => by simp [Prog.check, Generic.Typed.checkProgram, checkEnv]
  | E, f :: fs => by
    change (f.check c && !f.sig.isPartial && f.callsOk E &&
      Prog.check c ((f.entry, f.sig, f.domIn E) :: E) fs) = true ↔ _
    simp only [checkEnv, Bool.and_eq_true, List.mem_cons, forall_eq_or_imp]
    rw [check_iff]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4, h5⟩; exact ⟨⟨h1, h4⟩, ⟨h2, h3⟩, h5⟩
    · rintro ⟨⟨h1, h4⟩, ⟨h2, h3⟩, h5⟩; exact ⟨⟨⟨h1, h2⟩, h3⟩, h4, h5⟩

theorem check_fn {c : Code} {E : Env} {fs : List Fn} (h : Prog.check c E fs = true) :
    ∀ f ∈ fs, f.check c = true := (check_iff.1 h).1

end Prog

end NoCompiler.Typed

namespace NoCompiler.Rel.ReplaceSafeRV64
open NoCompiler NoCompiler.Rel NoCompiler.Rel.ReplaceCtxRV64 NoCompiler.Rel.Replace.Safe

/-- **A function meeting its signature is safe on the hardware machine**: from every admitted
    entry, every step `stepOf c` takes inside `D` is allowed by the signature's permission
    (`SafeS`), no reached state is stuck (`FaultFreeS`), and every run leaves `D` (or exits) where
    the signature's `Done` holds. -/
theorem safe_of_meets {c : Code} {D : Dom} {entry : Word} {T : Typed.TokEnv} {σ : Typed.Sig}
    (hM : Typed.Meets c D entry T σ) {a : Typed.Val × Typed.TokFp} {s0 : State}
    (he : Entry D entry s0) (hpre : (σ.spec T).pre a s0) :
    SafeS (stepOf c) (Step c ((σ.spec T).perm a s0)) (inDom D) s0 ∧
      FaultFreeS (stepOf c) (inDom D) s0 ∧
      Core.Exec (stepOf c) (inDom D) ((σ.spec T).Done a s0) s0 :=
  safe_of_reach (fun _ _ _ _ h1 h2 => h1.restrict h2)
    (fun _ _ h => h.mono (Shared.Perm.le_top _)) (fun _ hq => hq.1)
    (exec_iff_core_live.mp (hM a s0 he hpre))

section
variable {C : CtxCert} {rets : List Word} {cL cR : Code} {rs : List (Typed.Fn × Typed.Fn × Cert)}
  {hs sh : List Typed.Fn} {fM : Typed.Fn} {T : Typed.TokEnv} {A N : Nat}

/-- **Safety and total equivalence of the candidate.** From the certificates of `wholeRefine`
    and the candidate's whole-program typed check `fs` (closed, `main` in its environment with
    the candidate's domain `C.domR`): from every entry `main`'s signature admits,
    - the candidate totally refines the original (`wholeRefine`);
    - every step the candidate takes inside its domain is allowed by `main`'s permission;
    - no reached state of the candidate is stuck, and every run of it ends (leaving the domain or
      exiting) where `main`'s signature holds. -/
theorem safe_equiv (hok : ctxOk C rets cL cR = true) (hm : mainOk C cL cR rs hs sh A N fM rets = true)
    (ht : ∀ x ∈ rs, TableOk x.2.2.table) (hdet : Core.Det (stepOf cR) (inDom C.domR))
    {fs : List Typed.Fn} (hP : Typed.Prog.check cR [] fs = true)
    (hmain : (fM.entry, fM.sig, C.domR) ∈ Typed.Prog.env [] fs)
    {a : Typed.Val × Typed.TokFp} {s0 : State} (he : Entry C.domL fM.entry s0)
    (hR0 : ¬ C.domR.mem (s0.reg 1)) (hpre : (fM.sig.spec T).pre a s0) :
    Core.TotalRefine (stepOf cL) (stepOf cR) (inDom C.domL) (inDom C.domR)
      (InvT C rets (deadZ A N s0) (JT C cL rs hs sh A fM T a s0)) s0 s0 ∧
    SafeS (stepOf cR) (Step cR ((fM.sig.spec T).perm a s0)) (inDom C.domR) s0 ∧
    FaultFreeS (stepOf cR) (inDom C.domR) s0 ∧
    Core.Exec (stepOf cR) (inDom C.domR) ((fM.sig.spec T).Done a s0) s0 := by
  have hM : Typed.Meets cR C.domR fM.entry T fM.sig :=
    Typed.Prog.check_sound_closed hP _ hmain
  have heR : Entry C.domR fM.entry s0 := ⟨he.pc, he.live, hR0, he.retAligned, he.sp⟩
  exact ⟨wholeRefine hok hm ht hdet he hR0 hpre, safe_of_meets hM heR hpre⟩

end

end NoCompiler.Rel.ReplaceSafeRV64
