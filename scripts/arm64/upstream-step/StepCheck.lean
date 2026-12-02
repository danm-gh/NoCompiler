import Arm64.Trusted.ISA.Semantics

/-
B-13 (docs/typed/decisions.md, A64-T3): nocompiler's AArch64 machine (`NoCompiler.A64.HwStepUp` and `fetchMem`,
lean/NoCompiler/A64/Adequacy.lean) is upstream's `Arm64.Step` for a program without hooks,
with the program's supervisor-call handler. Checked against the pinned upstream checkout by
check.sh, which pastes the definitions between the BEGIN/END markers of Adequacy.lean at
DEFINITIONS below (with `Word` as `BitVec 64`). Not part of nocompiler's build.
-/
namespace Check
open Arm64

-- DEFINITIONS

theorem fetchMem_eq (prog : Program) (hno : ∀ pc, prog.externAt? pc = none) (m : Memory)
    (pc : BitVec 64) : prog.fetchMem m pc = fetchMem m pc := by
  unfold Program.fetchMem fetchMem
  simp [hno]

/-- Upstream's step is the restated one, for a program without hooks. -/
theorem step_iff (prog : Program) (hno : ∀ pc, prog.externAt? pc = none) (s s' : State) :
    Arm64.Step prog s s' ↔ HwStepUp (evalSvc prog.svc) s s' := by
  constructor
  · intro h
    cases h with
    | exec hr hf => rw [fetchMem_eq prog hno] at hf; exact .exec hr hf
    | halt_unmapped hr hf _ => rw [fetchMem_eq prog hno] at hf; exact .halt hr hf
    | extern _ he _ _ => rw [hno] at he; cases he
    | extern_fault _ he _ => rw [hno] at he; cases he
  · intro h
    cases h with
    | exec hr hf => rw [← fetchMem_eq prog hno] at hf; exact .exec hr hf
    | halt hr hf => rw [← fetchMem_eq prog hno] at hf; exact .halt_unmapped hr hf (hno _)

/-- info: 'Check.step_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms step_iff

end Check
