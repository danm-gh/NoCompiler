import NoCompiler.ISA.AArch64.Ext.Lemmas
import NoCompiler.Core.RelComposition

/-!
Segments of a run, for the hand-written cut-point simulation (`Core.RelSim`) of
`Unzip.Equiv`.

A segment starts at a state `l` and runs while the pc is *inside* it (`Seg l I`: `l` itself, or a
running state whose pc satisfies `I`). A finished run of the segment is taken apart one step at a
time (`Run.first`, `Run.last`); a run of the other side is built one step at a time with
`Run.step` and `Run.done`.

On AArch64 a step from a state whose instruction is known (and is not `svc`) is that
instruction's `exec`, under the conditions of `A64.Step` (`step_iff`).
-/
namespace NoCompiler.Unzip
open NoCompiler NoCompiler.Core

/-- The domain of a segment from `l`: `l` itself, or a running state with an interior pc. -/
def Seg (l : Arm64.State) (I : Word → Prop) (u : Arm64.State) : Prop :=
  u = l ∨ (I u.pc ∧ u.status = .Running)

theorem Seg.start {l : Arm64.State} {I : Word → Prop} : Seg l I l := Or.inl rfl

theorem Seg.inner {l u : Arm64.State} {I : Word → Prop} (h : I u.pc) (hs : u.status = .Running) :
    Seg l I u := Or.inr ⟨h, hs⟩

/-- Not in the segment: not `l`, and the pc is not interior. -/
theorem Seg.out {l u : Arm64.State} {I : Word → Prop} (hne : u ≠ l) (h : ¬ I u.pc) :
    ¬ Seg l I u := by
  rintro (e | ⟨hi, _⟩)
  · exact hne e
  · exact h hi

section
variable {σ : Type} {step : σ → σ → Prop} {D : σ → Prop}

/-- The first step of a finished run from a state inside the domain. -/
theorem Run.first {u g : σ} (h : Run step D u g) (hu : D u) : ∃ u', step u u' ∧ Run step D u' g := by
  cases h with
  | done hn => exact absurd hu hn
  | step _ st rest => exact ⟨_, st, rest⟩

/-- A finished run from a state outside the domain ends there. -/
theorem Run.last {u g : σ} (h : Run step D u g) (hu : ¬ D u) : g = u := by
  cases h with
  | done _ => rfl
  | step hin _ _ => exact absurd hin hu
end

/-! ## AArch64 steps -/

/-- A step from a state whose instruction is `i` (not `svc #0`), every access allowed. -/
theorem step_iff {c : Code} {s t : Arm64.State} {i : Arm64.Instr} (hi : A64.instrAt c s.pc = some i)
    (hsvc : i ≠ .system false 0#16) :
    A64.Step c (Shared.Perm.top 64) s t ↔
      s.status = .Running ∧ A64.InstrOk (Shared.Perm.top 64) i s ∧
        (A64.exec i s).status = .Running ∧ t = A64.exec i s := by
  constructor
  · intro h
    cases h with
    | exec hs hi' hok hr => rw [hi] at hi'; cases hi'; exact ⟨hs, hok, hr, rfl⟩
    | ext _ he _ _ => rw [A64.extAt_none_of_instrAt hi] at he; cases he
    | svc _ hi' _ _ => rw [hi] at hi'; cases hi'; exact absurd rfl hsvc
  · rintro ⟨hs, hok, hr, rfl⟩
    exact .exec hs hi hok hr

/-- Every instruction the profile calls `pure`, or that reads or writes, is allowed by `top`. -/
theorem instrOk_top {i : Arm64.Instr} {s : Arm64.State} (h : A64.access i s ≠ .none) :
    A64.InstrOk (Shared.Perm.top 64) i s := by
  unfold A64.InstrOk
  split
  · contradiction
  · trivial
  · exact Shared.Perm.top_canRead _ _
  · exact Shared.Perm.top_canWrite _ _

end NoCompiler.Unzip
