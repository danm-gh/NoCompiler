import NoCompiler.Tactic
import Examples.SumCorrect

/-!
# Functional correctness on top of the typed proof

**Proves**: `sum` meets its signature *and* returns `Σ_{i<n} mem[ρ + 8i] mod 2^64` in `a0`, on
every run from an entry its signature admits.

The typed part is the tactic (`nocompiler_safe`, inside `Examples.SumCorrect.sum_safe`); the
value is a hand proof (`Examples.SumCorrect.sum_correct_nat`: an invariant carried along every
step of the run the typed theorem gives). It is about the machine code itself; no specification
replaces the program.
-/
namespace LeanExamples.Functional
open NoCompiler NoCompiler.Typed Examples.SumCorrect

theorem sum_safe_and_correct (T : TokEnv) :
    Meets code D fn.entry T sig ∧
    ∀ (a : Val × TokFp) (s0 : State), Entry D fn.entry s0 → (sig.spec T).pre a s0 →
      Exec code ((sig.spec T).perm a s0) D
        (fun s => (s.reg 10).toNat = ((List.range (s0.reg 11).toNat).map fun i =>
          (read64 s0.mem (s0.reg 10 + BitVec.ofNat 64 (8 * i))).toNat).sum % 2 ^ 64) s0 :=
  ⟨by nocompiler_safe fn, fun a s0 he hpre => sum_correct_nat T a s0 he hpre⟩

end LeanExamples.Functional
