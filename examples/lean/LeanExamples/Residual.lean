import NoCompiler.Tactic
import Examples.SumCorrect

/-!
# Safety with residual goals closed by hand

**Proves**: the same statement as `AutoSafe.sum_meets` (`sum` meets its signature), from a
certificate the checker accepts only with one entailment assumed, which is then proved in Lean.

**The workflow** (an agent or a person):
1. Run the Rust checker and export the certificate (`--export-lean`): a `Fn` record.
2. Edit it if needed. Here point 6 (`bnez a1, loop`, the loop's back edge) is told to do no
   search: `.table [] [] oks6` decides only the listed goals, so the loop guard `1 ≤ m − 1` on the
   edge back to the head is no longer entailed. Without residuals the check fails (`fn6_rejected`).
3. State that entailment as a residual `Query` (hypotheses ⊢ goal over the checker's integer
   variables: `m` is variable 2) and call `nocompiler_safe fn6 assuming residuals`.
4. The tactic leaves it as goal `residual_0`, in integer arithmetic over `ι : Var → Int`:
   `∀ ι, 1 ≤ ι 2 ∧ ¬(ι 2 - 1) % 2^64 = 0 → 1 ≤ ι 2 - 1`. With `nocompiler.autoResidual` (default)
   `omega` closes it; here it is off and the goal is closed by hand.

Soundness: `Fn.check_sound_leaf_assuming`; each residual is a hypothesis of the theorem until
proved, so nothing is assumed in the result (standard axioms only).
-/
namespace LeanExamples.Residual
open NoCompiler NoCompiler.Typed Examples.SumCorrect

/-- What point 6 still decides without search (the record's facts give these). -/
def oks6 : List Constr := [.dvd 8 ⟨0, [(1, 1)]⟩, .le ⟨-1, [(1, 2)]⟩ ⟨0, [(1, 0)]⟩,
  .eq ⟨0, [(1, 1)]⟩ ⟨0, [(1, 1)]⟩, .eq ⟨0, [(8, 0)]⟩ ⟨0, [(8, 0)]⟩, .le ⟨0, []⟩ ⟨0, [(1, 2)]⟩,
  .le ⟨0, [(1, 2)]⟩ ⟨0, [(1, 2)]⟩]

/-- The certificate, edited: no search at point 6. -/
def fn6 : Fn :=
  { fn with types := fn.types.map fun p =>
      (p.1, if p.1 = 6 then { p.2 with certs := .table [] [] oks6 } else p.2) }

theorem fn6_rejected : fn6.check code = false := by decide +kernel

/-- The residual: `1 ≤ m` and the branch's fact on the word `a1 = m − 1` (`2^64 ∤ m − 1`, it is
    not zero) give `1 ≤ m − 1`. -/
def residuals : List Query :=
  [⟨[.le (.lit 1) m, .not (.dvd (2 ^ 64) (m.sub (.lit 1)))], .le (.lit 1) (m.sub (.lit 1))⟩]

set_option nocompiler.autoResidual false in
theorem sum_meets (T : TokEnv) : Meets code [(0x1000#64, 36)] 0x1000#64 T sig := by
  nocompiler_safe fn6 assuming residuals
  case residual_0 =>
    intro ι ⟨h1, h2⟩
    have : ι 2 - 1 ≠ 0 := fun h => h2 (by rw [h]; rfl)
    omega

end LeanExamples.Residual
