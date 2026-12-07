import NoCompiler.Tactic
import Examples.SumCorrect

/-! Tests of `nocompiler_safe` (NoCompiler/Tactic/Safe.lean): the whole check by parts in the
kernel, the `MeetsTotal` alias form, and residual obligations named `residual_i`. -/
namespace TypedTests.Tactic
open NoCompiler NoCompiler.Typed Examples.SumCorrect

/-- Total, on the `Meets` form. -/
theorem sum_meets (T : TokEnv) : Meets code D fn.entry T sig := by
  nocompiler_safe fn

/-- The same goal through the RV64 API alias. -/
theorem sum_meetsTotal (T : TokEnv) :
    ISA.RV64.Typed.MeetsTotal code [(0x1000#64, 36)] 0x1000#64 T sig := by
  nocompiler_safe fn

/-- Partial, from the same record. -/
theorem sum_meetsP (T : TokEnv) : MeetsP code D fn.entry T sig := by
  nocompiler_safe fn

/-- `nocompiler_check` alone. -/
theorem sum_check : fn.check code = true := by nocompiler_check

/-! ## Residual obligations

The record with no search at point 6 (`bnez a1, loop`, the loop's back edge): only the
listed goals are entailed there (`.table` with no certificates), so the loop guard `1 ≤ m − 1`
on the edge back to the head is not; it is given as a residual and proved in Lean. -/

/-- The goals point 6 still decides by the record's facts (no search). -/
def oks6 : List Constr := [.dvd 8 ⟨0, [(1, 1)]⟩, .le ⟨-1, [(1, 2)]⟩ ⟨0, [(1, 0)]⟩,
  .eq ⟨0, [(1, 1)]⟩ ⟨0, [(1, 1)]⟩, .eq ⟨0, [(8, 0)]⟩ ⟨0, [(8, 0)]⟩, .le ⟨0, []⟩ ⟨0, [(1, 2)]⟩,
  .le ⟨0, [(1, 2)]⟩ ⟨0, [(1, 2)]⟩]

/-- The certificate, edited: no search at point 6. -/
def fn6 : Fn :=
  { fn with types := fn.types.map fun p =>
      (p.1, if p.1 = 6 then { p.2 with certs := .table [] [] oks6 } else p.2) }

/-- Without residuals the checker rejects it. -/
example : fn6.check code = false := by decide +kernel

/-- The residual: on the edge back to the loop head, `1 ≤ m` and the branch's fact on the word
    `a1 = m − 1` (`2^64 ∤ m − 1`: it is not zero) give `1 ≤ m − 1`. -/
def residuals : List Query :=
  [⟨[.le (.lit 1) m, .not (.dvd (2 ^ 64) (m.sub (.lit 1)))], .le (.lit 1) (m.sub (.lit 1))⟩]

/-- `omega` closes it (inside the tactic). -/
theorem sum6_meets (T : TokEnv) : Meets code D fn.entry T sig := by
  nocompiler_safe fn6 assuming residuals

set_option nocompiler.autoResidual false in
/-- The same, the named goal left to the user (`autoResidual` off) and closed by hand. -/
theorem sum6_meets_hand (T : TokEnv) : Meets code D fn.entry T sig := by
  nocompiler_safe fn6 assuming residuals
  case residual_0 =>
    intro ι ⟨h1, h2⟩
    -- h2 : ¬ (ι 2 - 1) % 2^64 = 0, so ι 2 - 1 ≠ 0
    have : ι 2 - 1 ≠ 0 := fun h => h2 (by rw [h]; rfl)
    omega

/-- The opt-in native mode: each part by `native_decide` (adds `Lean.ofReduceBool`). -/
set_option nocompiler.native true in
theorem sum_meets_native (T : TokEnv) : Meets code D fn.entry T sig := by
  nocompiler_safe fn

end TypedTests.Tactic
