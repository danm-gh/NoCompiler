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

/-! ## A segment interpreter

`runSeg c I n l` runs the code `c` from `l` (one step, then while the pc satisfies `I`), at most
`n + 1` steps. Its result is what every finished run of the segment does: `ok f` (every finished
run ends at `f`, and one exists: `runSeg_left`, `runSeg_right`), `stuck` (a step from a running
state is impossible: there is no finished run), or `unknown`/`fuel` (no claim). A segment proof
evaluates it symbolically with the step lemmas. -/

/-- The outcome of one step or of a segment. -/
inductive Res where
  | ok (s : Arm64.State)
  | stuck
  | unknown
  | fuel

/-- Continue with `f` after an `ok`. -/
def Res.bind : Res → (Arm64.State → Res) → Res
  | .ok s, f => f s
  | r, _ => r

@[simp] theorem Res.ok_bind (s : Arm64.State) (f : Arm64.State → Res) : (Res.ok s).bind f = f s := rfl
@[simp] theorem Res.stuck_bind (f : Arm64.State → Res) : Res.stuck.bind f = .stuck := rfl
theorem Res.ite_bind (c : Prop) [Decidable c] (a b : Res) (f : Arm64.State → Res) :
    (if c then a else b).bind f = if c then a.bind f else b.bind f := by
  split <;> rfl

def accessNone : A64.Access → Bool
  | .none => true
  | _ => false

/-- One step: the instruction's `exec` where it is allowed and does not fault. -/
def stepF (c : Code) (s : Arm64.State) : Res :=
  match A64.instrAt c s.pc with
  | none => .unknown
  | some i =>
    if i = .system false 0#16 then .unknown
    else if s.status = .Running ∧ accessNone (A64.access i s) = false ∧
        (A64.exec i s).status = .Running then .ok (A64.exec i s)
    else .stuck

/-- Steps while the pc is interior. -/
def go (c : Code) (I : Word → Prop) [DecidablePred I] : Nat → Arm64.State → Res
  | 0, _ => .fuel
  | n + 1, s =>
    if I s.pc then (stepF c s).bind (go c I n) else .ok s

/-- The segment from `l`: one step, then `go`. -/
def runSeg (c : Code) (I : Word → Prop) [DecidablePred I] (n : Nat) (l : Arm64.State) : Res :=
  (stepF c l).bind (go c I n)

/-- What `stepF` says, by cases. -/
theorem stepF_cases (c : Code) (s : Arm64.State) :
    (∃ i, A64.instrAt c s.pc = some i ∧ i ≠ .system false 0#16 ∧
      ((s.status = .Running ∧ accessNone (A64.access i s) = false ∧ (A64.exec i s).status = .Running ∧
          stepF c s = .ok (A64.exec i s)) ∨
       (¬ (s.status = .Running ∧ accessNone (A64.access i s) = false ∧
          (A64.exec i s).status = .Running) ∧ stepF c s = .stuck))) ∨
    stepF c s = .unknown := by
  unfold stepF
  cases hi : A64.instrAt c s.pc with
  | none => exact .inr rfl
  | some i =>
    by_cases hs : i = .system false 0#16
    · exact .inr (by simp [hs])
    · refine .inl ⟨i, rfl, hs, ?_⟩
      by_cases hc : s.status = .Running ∧ accessNone (A64.access i s) = false ∧
          (A64.exec i s).status = .Running
      · exact .inl ⟨hc.1, hc.2.1, hc.2.2, by simp [hs, hc]⟩
      · exact .inr ⟨hc, by simp only [hs, ite_false, hc]⟩

theorem stepF_ok {c : Code} {s t : Arm64.State} (h : stepF c s = .ok t) :
    A64.Step c (Shared.Perm.top 64) s t ∧ t.status = .Running := by
  rcases stepF_cases c s with ⟨i, hi, hsvc, ⟨hs, ha, hr, e⟩ | ⟨_, e⟩⟩ | e <;> rw [e] at h <;> cases h
  refine ⟨(step_iff hi hsvc).2 ⟨hs, instrOk_top ?_, hr, rfl⟩, hr⟩
  intro e'; rw [e'] at ha; simp [accessNone] at ha

theorem stepF_det {c : Code} {s t t' : Arm64.State} (h : stepF c s = .ok t)
    (st : A64.Step c (Shared.Perm.top 64) s t') : t' = t := by
  rcases stepF_cases c s with ⟨i, hi, hsvc, ⟨_, _, _, e⟩ | ⟨_, e⟩⟩ | e <;> rw [e] at h <;> cases h
  exact ((step_iff hi hsvc).1 st).2.2.2

theorem stepF_stuck {c : Code} {s t : Arm64.State} (h : stepF c s = .stuck) :
    ¬ A64.Step c (Shared.Perm.top 64) s t := by
  intro st
  rcases stepF_cases c s with ⟨i, hi, hsvc, ⟨_, _, _, e⟩ | ⟨hc, _⟩⟩ | e
  · rw [e] at h; cases h
  · obtain ⟨hs, hok, hr, _⟩ := (step_iff hi hsvc).1 st
    apply hc
    refine ⟨hs, ?_, hr⟩
    unfold A64.InstrOk at hok
    cases e : A64.access i s <;> simp_all [accessNone]
  · rw [e] at h; cases h

section
variable {c : Code} {I : Word → Prop} [DecidablePred I] {l : Arm64.State}

theorem go_right : ∀ n s f, go c I n s = .ok f → f ≠ l → s.status = .Running →
    Core.Run (A64.Step c (Shared.Perm.top 64)) (Seg l I) s f := by
  intro n
  induction n with
  | zero => intro s f h; simp [go] at h
  | succ n ih =>
    intro s f h hne hs
    unfold go at h
    split at h
    · rename_i hI
      cases ht : stepF c s with
      | ok t =>
        rw [ht] at h
        obtain ⟨st, hst⟩ := stepF_ok ht
        exact .step (Seg.inner hI hs) st (ih t f h hne hst)
      | _ => rw [ht] at h; cases h
    · rename_i hI
      simp at h
      subst h
      exact .done (Seg.out hne hI)

theorem go_left : ∀ n s g, Core.Run (A64.Step c (Shared.Perm.top 64)) (Seg l I) s g →
    s.status = .Running →
    (go c I n s = .stuck → False) ∧ (∀ f, go c I n s = .ok f → f ≠ l → f = g) := by
  intro n
  induction n with
  | zero => intro s g _ _; simp [go]
  | succ n ih =>
    intro s g run hs
    unfold go
    split
    · rename_i hI
      obtain ⟨t', st, rest⟩ := Run.first run (Seg.inner hI hs)
      cases ht : stepF c s with
      | ok t =>
        rw [stepF_det ht st] at rest
        exact ih t g rest (stepF_ok ht).2
      | stuck => exact absurd st (stepF_stuck ht)
      | _ => exact ⟨fun h => (by cases h), fun f h => (by cases h)⟩
    · rename_i hI
      refine ⟨fun h => by simp at h, fun f h hne => ?_⟩
      simp at h
      subst h
      exact (Run.last run (Seg.out hne hI)).symm

/-- **The left side of a segment**: a finished run of the segment from `l` is what `runSeg`
    computes, and `runSeg` is not `stuck`. -/
theorem runSeg_left {n : Nat} {g : Arm64.State}
    (run : Core.Run (A64.Step c (Shared.Perm.top 64)) (Seg l I) l g) :
    (runSeg c I n l = .stuck → False) ∧ (∀ f, runSeg c I n l = .ok f → f ≠ l → f = g) := by
  obtain ⟨t', st, rest⟩ := Run.first run Seg.start
  unfold runSeg
  cases ht : stepF c l with
  | ok t =>
    rw [stepF_det ht st] at rest
    exact go_left n t g rest (stepF_ok ht).2
  | stuck => exact absurd st (stepF_stuck ht)
  | _ => exact ⟨fun h => (by cases h), fun f h => (by cases h)⟩

/-- **The right side of a segment**: where `runSeg` computes `ok f` (`f ≠ l`), a finished run of
    the segment from `l` ends at `f`. -/
theorem runSeg_right {n : Nat} {f : Arm64.State} (h : runSeg c I n l = .ok f) (hne : f ≠ l) :
    Core.Run (A64.Step c (Shared.Perm.top 64)) (Seg l I) l f := by
  unfold runSeg at h
  cases ht : stepF c l with
  | ok t =>
    rw [ht] at h
    obtain ⟨st, hst⟩ := stepF_ok ht
    exact .step Seg.start st (go_right n t f h hne hst)
  | _ => rw [ht] at h; cases h
end

/-! ## Walking a segment one step at a time

The left run is walked forward (`walk`, `walk_if`, `walk_end`); the right run is built backward
(`build`, `build_end`). -/

section
variable {c : Code} {I : Word → Prop} {l s g t : Arm64.State}

theorem walk (run : Core.Run (A64.Step c (Shared.Perm.top 64)) (Seg l I) s g) (hS : Seg l I s)
    (h : stepF c s = .ok t) : Core.Run (A64.Step c (Shared.Perm.top 64)) (Seg l I) t g := by
  obtain ⟨t', st, rest⟩ := Run.first run hS
  rwa [stepF_det h st] at rest

theorem walk_if {p : Prop} [Decidable p]
    (run : Core.Run (A64.Step c (Shared.Perm.top 64)) (Seg l I) s g) (hS : Seg l I s)
    (h : stepF c s = if p then .ok t else .stuck) :
    p ∧ Core.Run (A64.Step c (Shared.Perm.top 64)) (Seg l I) t g := by
  by_cases hp : p
  · simp only [hp, ↓reduceIte] at h
    exact ⟨hp, walk run hS h⟩
  · simp only [hp, ↓reduceIte] at h
    obtain ⟨t', st, _⟩ := Run.first run hS
    exact absurd st (stepF_stuck h)

theorem walk_end (run : Core.Run (A64.Step c (Shared.Perm.top 64)) (Seg l I) s g)
    (hI : ¬ I s.pc) (hne : s ≠ l) : g = s :=
  Run.last run (Seg.out hne hI)

theorem build (hS : Seg l I s) (h : stepF c s = .ok t)
    (rest : Core.Run (A64.Step c (Shared.Perm.top 64)) (Seg l I) t g) :
    Core.Run (A64.Step c (Shared.Perm.top 64)) (Seg l I) s g :=
  .step hS (stepF_ok h).1 rest

theorem build_end (hI : ¬ I s.pc) (hne : s ≠ l) :
    Core.Run (A64.Step c (Shared.Perm.top 64)) (Seg l I) s s :=
  .done (Seg.out hne hI)

theorem walk_if2 {p q : Prop} [Decidable p] [Decidable q]
    (run : Core.Run (A64.Step c (Shared.Perm.top 64)) (Seg l I) s g) (hS : Seg l I s)
    (h : stepF c s = if p then (if q then .ok t else .stuck) else .stuck) :
    p ∧ q ∧ Core.Run (A64.Step c (Shared.Perm.top 64)) (Seg l I) t g := by
  by_cases hp : p
  · simp only [hp, ↓reduceIte] at h
    exact ⟨hp, walk_if run hS h⟩
  · simp only [hp, ↓reduceIte] at h
    obtain ⟨t', st, _⟩ := Run.first run hS
    exact absurd st (stepF_stuck h)

/-- A branch: the run goes on from one of the two targets. -/
theorem walk_ite {p : Prop} [Decidable p] {t' : Arm64.State}
    (run : Core.Run (A64.Step c (Shared.Perm.top 64)) (Seg l I) s g) (hS : Seg l I s)
    (h : stepF c s = if p then .ok t else .ok t') :
    (p ∧ Core.Run (A64.Step c (Shared.Perm.top 64)) (Seg l I) t g) ∨
      (¬ p ∧ Core.Run (A64.Step c (Shared.Perm.top 64)) (Seg l I) t' g) := by
  by_cases hp : p
  · simp only [hp, ↓reduceIte] at h
    exact .inl ⟨hp, walk run hS h⟩
  · simp only [hp, ↓reduceIte] at h
    exact .inr ⟨hp, walk run hS h⟩

theorem build_if {p : Prop} [Decidable p] (hp : p) (hS : Seg l I s)
    (h : stepF c s = if p then .ok t else .stuck)
    (rest : Core.Run (A64.Step c (Shared.Perm.top 64)) (Seg l I) t g) :
    Core.Run (A64.Step c (Shared.Perm.top 64)) (Seg l I) s g := by
  simp only [hp, ↓reduceIte] at h
  exact build hS h rest

theorem build_if2 {p q : Prop} [Decidable p] [Decidable q] (hp : p) (hq : q) (hS : Seg l I s)
    (h : stepF c s = if p then (if q then .ok t else .stuck) else .stuck)
    (rest : Core.Run (A64.Step c (Shared.Perm.top 64)) (Seg l I) t g) :
    Core.Run (A64.Step c (Shared.Perm.top 64)) (Seg l I) s g := by
  simp only [hp, hq, ↓reduceIte] at h
  exact build hS h rest

theorem build_ite_pos {p : Prop} [Decidable p] {t' : Arm64.State} (hp : p) (hS : Seg l I s)
    (h : stepF c s = if p then .ok t else .ok t')
    (rest : Core.Run (A64.Step c (Shared.Perm.top 64)) (Seg l I) t g) :
    Core.Run (A64.Step c (Shared.Perm.top 64)) (Seg l I) s g := by
  simp only [hp, ↓reduceIte] at h
  exact build hS h rest

theorem build_ite_neg {p : Prop} [Decidable p] {t' : Arm64.State} (hp : ¬ p) (hS : Seg l I s)
    (h : stepF c s = if p then .ok t' else .ok t)
    (rest : Core.Run (A64.Step c (Shared.Perm.top 64)) (Seg l I) t g) :
    Core.Run (A64.Step c (Shared.Perm.top 64)) (Seg l I) s g := by
  simp only [hp, ↓reduceIte] at h
  exact build hS h rest
end


/-! The right run, built forward toward an existential end state. -/
section
variable {c : Code} {I : Word → Prop} {l s t : Arm64.State} {P : Arm64.State → Prop}
local notation "E" s => ∃ f, Core.Run (A64.Step c (Shared.Perm.top 64)) (Seg l I) s f ∧ P f

theorem fwd (hS : Seg l I s) (h : stepF c s = .ok t) (rest : E t) : E s := by
  obtain ⟨f, run, hp⟩ := rest
  exact ⟨f, build hS h run, hp⟩

theorem fwd_if {p : Prop} [Decidable p] (hp : p) (hS : Seg l I s)
    (h : stepF c s = if p then .ok t else .stuck) (rest : E t) : E s := by
  simp only [hp, ↓reduceIte] at h
  exact fwd hS h rest

theorem fwd_if2 {p q : Prop} [Decidable p] [Decidable q] (hp : p) (hq : q) (hS : Seg l I s)
    (h : stepF c s = if p then (if q then .ok t else .stuck) else .stuck) (rest : E t) : E s := by
  simp only [hp, hq, ↓reduceIte] at h
  exact fwd hS h rest

theorem fwd_pos {p : Prop} [Decidable p] {t' : Arm64.State} (hp : p) (hS : Seg l I s)
    (h : stepF c s = if p then .ok t else .ok t') (rest : E t) : E s := by
  simp only [hp, ↓reduceIte] at h
  exact fwd hS h rest

theorem fwd_neg {p : Prop} [Decidable p] {t' : Arm64.State} (hp : ¬ p) (hS : Seg l I s)
    (h : stepF c s = if p then .ok t' else .ok t) (rest : E t) : E s := by
  simp only [hp, ↓reduceIte] at h
  exact fwd hS h rest

theorem fwd_end (hI : ¬ I s.pc) (hne : s ≠ l) (hp : P s) : E s :=
  ⟨s, build_end hI hne, hp⟩
end

end NoCompiler.Unzip
