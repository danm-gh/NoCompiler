import NoCompiler.Tactic
import RelTests.SumTotal

/-!
# Composing theorems: total equivalence from three checks

**Proves**: `sum` (index loop) and `sum_endptr` (end-pointer loop), linked at 0x11120, both
finish, meet their signatures, and return the same `a0` with the same memory from every pair of
states their signatures admit (`total_equiv`).

It is assembled from separately proved theorems:
* `left_safe`, `right_safe`: each function's typed check (`nocompiler_check`, point by point);
* `rel`: the relational certificate (`nocompiler_equiv`: the path check and each refutation
  table entry, separate kernel checks), a *partial* equivalence;
* `pre_ok`, `uni_ok`: the certificate's entry facts follow from the signatures;
* the glue theorem `Rel.equiv_of_typed`: typed safety gives termination, so partial equivalence
  becomes total.

The certificates (`fnL`, `fnR`, `cert`) are those of RelTests/SumTotal.lean, as the CLI
exports them.
-/
namespace LeanExamples.Compose
open NoCompiler NoCompiler.Rel RelTests.SumTotal

theorem left_safe : fnL.check codeL = true := by nocompiler_check
theorem right_safe : fnR.check codeR = true := by nocompiler_check

theorem rel : PartialEquiv codeL DL eL codeR DR eR
    (fun s => cert.Pre s ∧ cert.Uni codeL DL codeR DR eR s) cert.obs := by
  nocompiler_equiv cert

theorem pre_ok : sigPreOk2 fnL.sig fnR.sig cert.pre = true := by nocompiler_kernel
theorem uni_ok : cert.uniOkWith fnL fnR = true := by nocompiler_kernel

theorem total_equiv (T : Typed.TokEnv) (s : State) (a b : Typed.Val × Typed.TokFp)
    (heL : Entry DL eL s) (hpL : fnL.sig.Pre T a.1 a.2 s)
    (heR : Entry DR eR (s.setPc eR)) (hpR : fnR.sig.Pre T b.1 b.2 (s.setPc eR)) :
    (∃ sL sR, Run codeL DL s sL ∧ Run codeR DR (s.setPc eR) sR) ∧
    (∀ sL, Run codeL DL s sL → (fnL.sig.spec T).Done a s sL) ∧
    (∀ sR, Run codeR DR (s.setPc eR) sR → (fnR.sig.spec T).Done b (s.setPc eR) sR) ∧
    (∀ sL sR, Run codeL DL s sL → Run codeR DR (s.setPc eR) sR → cert.obs.Eq s sL sR) :=
  equiv_of_typed left_safe right_safe rfl rfl (by decide) (by decide) rel pre_ok uni_ok
    s a b heL hpL heR hpR

end LeanExamples.Compose
