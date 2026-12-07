import RelTests.Requant
import NoCompiler.Rel.ReplaceCtxRV64
import NoCompiler.Tactic

/-!
The requant region of person (`0x8dbf4`, 140 bytes) replaced by candidate B2: the region checks
of the whole-program replacement (`regionChecks`: both sides typed, the left total, the rel
certificate on the region's domain, the right signature weaker and memory-free), by
`decide +kernel`, and what they give (`regionChecks_sound`): the original's totality and the
region refinement under its typed contract. Candidate used: **B2** (`examples/rel/requant_b2.s`),
not the fast 76 B one (`requant_fast.s`, kernel route pending).
-/
namespace RelTests.RequantRegion
open NoCompiler NoCompiler.Rel NoCompiler.Rel.ReplaceCtxRV64
open RelTests.Requant.R

/-! The conjuncts of `regionChecks` are checked one kernel `decide` each: in one `decide` the
original's typed check and the candidate's together exceed 8 GB (v4/oom-log.md, 16:29). The
original's typed check alone, as one `decide +kernel`, peaked at 8.5 GB (and failed `rel-tests`
beside a second module under CI's 13 GB cap); `nocompiler_check` checks it one point at a time. -/

theorem left_ok : fnL.check codeL = true := by nocompiler_check

theorem left_leaf : (fnL.check codeL && fnL.callees.isEmpty && !fnL.sig.isPartial &&
    (cert.uniOkL fnL || (fnR.callees.isEmpty && cert.uniOkWith fnL fnR))) = true := by
  rw [left_ok]; decide +kernel

theorem right_check : fnR.check codeR = true := by nocompiler_check

theorem right_ok : Typed.Prog.check codeR [] ([] ++ [fnR]) = true := by
  -- the candidate's typed check by `right_check`; the rest (not partial, no callees) by the kernel
  show Generic.Typed.checkProgram _ _ [] [fnR] = true
  simp only [Generic.Typed.checkProgram, right_check, Bool.true_and, Bool.and_true]
  decide +kernel

theorem rel_ok : checkV codeL (regionDL fnL []) fnL.entry codeR (regionDR fnR []) fnR.entry cert =
    true := by
  decide +kernel

theorem sig_ok : sigPreOk2 fnL.sig fnR.sig cert.pre = true ∧ sigWeaker fnL.sig fnR.sig = true ∧
    fnR.sig.memFree = true := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

theorem region_ok : regionChecks codeL codeR fnL fnR cert = true := by
  unfold regionChecks
  rw [left_leaf, Bool.true_or, right_ok, rel_ok, sig_ok.1, sig_ok.2.1, sig_ok.2.2]
  rfl

/-- **The requant region, B2 for GCC's code**: the original's run from a typed entry meets its
    signature, and the candidate refines it under the typed region contract. -/
theorem requant_region (T : Typed.TokEnv) :
    Typed.Meets codeL (regionDL fnL []) fnL.entry T fnL.sig ∧
    Core.RegionRefines (Step codeL Perm.top) (Step codeR Perm.top)
      (inDom (regionDL fnL [])) (inDom (regionDR fnR []))
      (typedZContractC fnL fnR (regionDL fnL []) (regionDR fnR []) cert T) :=
  regionChecks_sound region_ok tab_ok T

#print axioms requant_region

/-! Negatives -/

/-- B2 with `addi a1, zero, 1` for `addi a1, zero, 0` at the shift-amount join (`s > 0`): the
    rel certificate fails. -/
def codeRbad : Code :=
  ⟨codeR.base, codeR.words.set! 20 0x00100593⟩

example : checkV codeL (regionDL fnL []) fnL.entry codeRbad (regionDR fnR []) fnR.entry cert = false := by
  decide +kernel

end RelTests.RequantRegion
