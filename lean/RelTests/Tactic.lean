import NoCompiler.Tactic
import RelTests.SumTotal

/-! Tests of `nocompiler_equiv` (NoCompiler/Tactic/Equiv.lean) on `RelTests.SumTotal`'s
certificate: the path check and each table entry as separate kernel checks; with hand goals
(none needed here: `assuming []`); and the total equivalence assembled with `nocompiler_check`. -/
namespace RelTests.Tactic
open NoCompiler NoCompiler.Rel RelTests.SumTotal

theorem sum_equiv : PartialEquiv codeL DL eL codeR DR eR
    (fun s => cert.Pre s ∧ cert.Uni codeL DL codeR DR eR s) cert.obs := by
  nocompiler_equiv cert

theorem sum_equiv_hand : PartialEquiv codeL DL eL codeR DR eR
    (fun s => cert.Pre s ∧ cert.Uni codeL DL codeR DR eR s) cert.obs := by
  nocompiler_equiv cert assuming []

/-- Total equivalence, every part by the tactics. -/
theorem sum_total (T : Typed.TokEnv) (s : State) (a b : Typed.Val × Typed.TokFp)
    (heL : Entry DL eL s) (hpL : fnL.sig.Pre T a.1 a.2 s)
    (heR : Entry DR eR (s.setPc eR)) (hpR : fnR.sig.Pre T b.1 b.2 (s.setPc eR)) :
    (∃ sL sR, Run codeL DL s sL ∧ Run codeR DR (s.setPc eR) sR) ∧
    (∀ sL, Run codeL DL s sL → (fnL.sig.spec T).Done a s sL) ∧
    (∀ sR, Run codeR DR (s.setPc eR) sR → (fnR.sig.spec T).Done b (s.setPc eR) sR) ∧
    (∀ sL sR, Run codeL DL s sL → Run codeR DR (s.setPc eR) sR → cert.obs.Eq s sL sR) :=
  equiv_of_typed (by nocompiler_check) (by nocompiler_check) rfl rfl (by decide) (by decide)
    sum_equiv (by nocompiler_kernel) (by nocompiler_kernel) s a b heL hpL heR hpR

end RelTests.Tactic
