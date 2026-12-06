import NoCompiler.Core.Equiv

/-!
One-way behavioural relations between two machines (docs/rel/replacement.md §2), built from the
existing `Run`, `Steps` and `Exec`.

* `PartialRefine`: every finished candidate run is matched by a finished original run (∀∃).
* `TermPres`: if the original is total, the candidate is total.
* `TotalRefine`: the original total ⇒ the candidate total and each candidate result an original
  result. The correctness notion of a replacement.
* `TotalEquiv`: total refinement both ways.
* `TraceRefine` / `TraceEquiv`: observable traces of finite prefixes (stuttering allowed).
* `Det`: determinism inside the domain; under it the ∀∀ and ∀∃ forms coincide.

Part of the trusted base of a result stated with them: the definitions are read by a reviewer;
the theorems are proved.
-/
namespace NoCompiler.Core

variable {σ : Type}

section
variable (stepL stepR : σ → σ → Prop) (inL inR : σ → Prop)

/-- Partial refinement (∀∃): every finished candidate run from `r0` is matched by a finished
    original run from `l0` with `obs`. -/
def PartialRefine (obs : σ → σ → Prop) (l0 r0 : σ) : Prop :=
  ∀ r, Run stepR inR r0 r → ∃ l, Run stepL inL l0 l ∧ obs l r

/-- Termination preservation: every original run finishes ⇒ every candidate run finishes. -/
def TermPres (l0 r0 : σ) : Prop :=
  Exec stepL inL (fun _ => True) l0 → Exec stepR inR (fun _ => True) r0

/-- Total refinement (one-way): when the original is total from `l0`, the candidate is total from
    `r0` and each of its results is an original result. -/
def TotalRefine (obs : σ → σ → Prop) (l0 r0 : σ) : Prop :=
  Exec stepL inL (fun _ => True) l0 →
    Exec stepR inR (fun r => ∃ l, Run stepL inL l0 l ∧ obs l r) r0

/-- Total equivalence (two-way). -/
def TotalEquiv (obs : σ → σ → Prop) (l0 r0 : σ) : Prop :=
  TotalRefine stepL stepR inL inR obs l0 r0 ∧
    TotalRefine stepR stepL inR inL (fun r l => obs l r) r0 l0

/-- Trace refinement: every trace a candidate prefix shows is shown by some original prefix. -/
def TraceRefine {Ev : Type} (tr : σ → List Ev) (l0 r0 : σ) : Prop :=
  ∀ r, Steps stepR inR r0 r → ∃ l, Steps stepL inL l0 l ∧ tr l = tr r

def TraceEquiv {Ev : Type} (tr : σ → List Ev) (l0 r0 : σ) : Prop :=
  TraceRefine stepL stepR inL inR tr l0 r0 ∧ TraceRefine stepR stepL inR inL tr r0 l0

end

/-- Determinism inside the domain. -/
def Det (step : σ → σ → Prop) (inD : σ → Prop) : Prop :=
  ∀ s a b, inD s → step s a → step s b → a = b

namespace Run
variable {step : σ → σ → Prop} {inD : σ → Prop}

/-- A deterministic machine has at most one finished run. -/
theorem det (hd : Det step inD) {s a b : σ} (ha : Run step inD s a) (hb : Run step inD s b) :
    a = b := by
  induction ha with
  | done hf =>
    cases hb with
    | done _ => rfl
    | step hin _ _ => exact absurd hin hf
  | step hin hs _ ih =>
    cases hb with
    | done hf => exact absurd hin hf
    | step _ hs' hr' => exact ih (hd _ _ _ hin hs' hs ▸ hr')

/-- A finished run of a deterministic machine is all of its behaviour. -/
theorem exec (hd : Det step inD) {Q : σ → Prop} {s s' : σ} (h : Run step inD s s') (hq : Q s') :
    Exec step inD Q s := by
  unfold Exec
  induction h with
  | done hf => exact .done ⟨hf, hq⟩
  | step hin hs _ ih =>
    exact .step hin ⟨_, hs⟩ (fun u hu => hd _ _ _ hin hs hu ▸ ih hq)

/-- Run inside a smaller domain, then the rest: one run in the larger domain. -/
theorem append {inner : σ → Prop} (sub : ∀ u, inner u → inD u) {s m f : σ}
    (h1 : Run step inner s m) (h2 : Run step inD m f) : Run step inD s f := by
  induction h1 with
  | done _ => exact h2
  | step hin hs _ ih => exact .step (sub _ hin) hs (ih h2)

/-- A counted run splits at the first state outside a smaller domain; the rest is shorter when
    the start lies in the smaller domain. -/
theorem N.split {inner : σ → Prop} (sub : ∀ u, inner u → inD u) {n : Nat} {s f : σ}
    (h : N step inD n s f) :
    ∃ m k, Run step inner s m ∧ N step inD k m f ∧ k ≤ n ∧ (inner s → k < n) := by
  induction h with
  | @done s hf =>
    exact ⟨s, 0, .done (fun hi => hf (sub _ hi)), .done hf, Nat.le_refl _,
      fun hi => absurd (sub _ hi) hf⟩
  | @step n s s₁ f hin hs hr ih =>
    by_cases hi : inner s
    · obtain ⟨m, k, h1, h2, hk, _⟩ := ih
      exact ⟨m, k, .step hi hs h1, h2, by omega, fun _ => by omega⟩
    · exact ⟨s, n + 1, .done hi, .step hin hs hr, Nat.le_refl _, fun h => absurd h hi⟩

end Run

/-- `Exec` gives a finished run (`Exec.run_exists` with the same relation). -/
theorem Exec.run {step : σ → σ → Prop} {inD Q : σ → Prop} {s : σ} (h : Exec step inD Q s) :
    ∃ s', Run step inD s s' ∧ Q s' :=
  Exec.run_exists (fun _ _ h => h) h

section
variable {stepL stepR : σ → σ → Prop} {inL inR : σ → Prop}

theorem TotalRefine.termPres {obs : σ → σ → Prop} {l0 r0 : σ}
    (h : TotalRefine stepL stepR inL inR obs l0 r0) : TermPres stepL stepR inL inR l0 r0 :=
  fun hl => (h hl).mono (fun _ _ => trivial)

/-- Under determinism of the candidate, total refinement is "every finished original run is
    matched by a finished candidate run". -/
theorem TotalRefine.of_runs (hdR : Det stepR inR) {obs : σ → σ → Prop} {l0 r0 : σ}
    (h : ∀ l, Run stepL inL l0 l → ∃ r, Run stepR inR r0 r ∧ obs l r) :
    TotalRefine stepL stepR inL inR obs l0 r0 := by
  intro hl
  obtain ⟨l, hl, _⟩ := hl.run
  obtain ⟨r, hr, ho⟩ := h l hl
  exact hr.exec hdR ⟨l, hl, ho⟩

/-- From a total original, total refinement gives partial refinement. -/
theorem TotalRefine.partialRefine {obs : σ → σ → Prop} {l0 r0 : σ}
    (h : TotalRefine stepL stepR inL inR obs l0 r0) (hl : Exec stepL inL (fun _ => True) l0) :
    PartialRefine stepL stepR inL inR obs l0 r0 :=
  fun r hr => Exec.run_all (step' := stepR) (fun _ _ _ _ h => h) (h hl) r hr

end

end NoCompiler.Core
