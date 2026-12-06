import NoCompiler.Core.Composition
import NoCompiler.Core.Refine

/-!
Relational composition (docs/rel/replacement.md §5.3, §7): `CommonReach` for two *different*
states related by an invariant.

`RelSim`: from every related running pair, the left run proceeds by a *segment* (a run inside a
smaller domain containing the current state: one shared instruction, or a whole replaced region),
and every finished left segment run is matched by a finished right segment run, back in the
invariant. Segments are where the left and right runs are compared; inside a segment nothing
relates the two states (a replaced region may take any number of steps on either side).

`RelSim.match_finished_run`: every finished left run from a related pair is matched by a finished right run
with `obs`. With a deterministic right side this is `TotalRefine` (`RelSim.totalRefine`).

`RegionRefines`: the interface through which a checker's theorem about one region pair enters
the composition; it mentions only `Run` and `Exec`.
-/
namespace NoCompiler.Core

variable {σ : Type}

/-- A relational simulation by segments. `Inv l r`: the two states are related at a point where
    the runs are compared. -/
structure RelSim (stepL stepR : σ → σ → Prop) (inL inR : σ → Prop) (Inv : σ → σ → Prop)
    (obs : σ → σ → Prop) : Prop where
  /-- Related states are both running or both finished. -/
  dom : ∀ l r, Inv l r → (inL l ↔ inR r)
  /-- Finished related states are observably equal. -/
  final : ∀ l r, Inv l r → ¬ inL l → obs l r
  /-- From a related running pair: a segment on each side, inside the running domain, holding
      the left state, whose finished runs are matched. -/
  seg : ∀ l r, Inv l r → inL l → ∃ DL DR : σ → Prop, DL l ∧ (∀ u, DL u → inL u) ∧
    (∀ u, DR u → inR u) ∧ ∀ l', Run stepL DL l l' → ∃ r', Run stepR DR r r' ∧ Inv l' r'

namespace RelSim
variable {stepL stepR : σ → σ → Prop} {inL inR : σ → Prop} {Inv obs : σ → σ → Prop}

theorem match_finished_run_N (h : RelSim stepL stepR inL inR Inv obs) :
    ∀ n l f, Run.N stepL inL n l f → ∀ r, Inv l r → ∃ g, Run stepR inR r g ∧ obs f g := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro l f run r inv
    by_cases hl : inL l
    · obtain ⟨DL, DR, hin, subL, subR, mt⟩ := h.seg l r inv hl
      obtain ⟨m, k, sL, rest, _, lt⟩ := run.split subL
      obtain ⟨r', sR, inv'⟩ := mt m sL
      obtain ⟨g, rg, ho⟩ := ih k (lt hin) m f rest r' inv'
      exact ⟨g, Run.append subR sR rg, ho⟩
    · rw [run.final hl]
      exact ⟨r, .done (fun hr => hl ((h.dom l r inv).mpr hr)), h.final l r inv hl⟩

/-- **Relational composition**: every finished left run from a related pair is matched by a
    finished right run, observably equal. -/
theorem match_finished_run (h : RelSim stepL stepR inL inR Inv obs) {l r f : σ} (inv : Inv l r)
    (run : Run stepL inL l f) : ∃ g, Run stepR inR r g ∧ obs f g := by
  obtain ⟨n, hn⟩ := run.toN
  exact h.match_finished_run_N n l f hn r inv

/-- With a deterministic right side, `RelSim` gives total refinement. -/
theorem totalRefine (h : RelSim stepL stepR inL inR Inv obs) (hdR : Det stepR inR) {l r : σ}
    (inv : Inv l r) : TotalRefine stepL stepR inL inR obs l r :=
  TotalRefine.of_runs hdR (fun _ run => h.match_finished_run inv run)

end RelSim

/-! ## Equal states: `CommonReach` as a special case -/

/-- The same run under another relation that agrees inside the domain. -/
theorem Run.congr {step step' : σ → σ → Prop} {inD : σ → Prop}
    (same : ∀ s, inD s → ∀ t, step s t ↔ step' s t) {s f : σ} (h : Run step inD s f) :
    Run step' inD s f := by
  induction h with
  | done hf => exact .done hf
  | step hin hs _ ih => exact .step hin ((same _ hin _).mp hs) ih

/-- Equal states, related by one shared step at a time (`CommonReach.shared` without the
    replacement case), form a `RelSim` with the invariant `Eq`: the segment is the one state. -/
theorem RelSim.ofShared {stepL stepR : σ → σ → Prop} {inL inR : σ → Prop}
    (dom : ∀ s, inL s ↔ inR s) (same : ∀ s, inL s → ∀ t, stepL s t ↔ stepR s t) :
    RelSim stepL stepR inL inR Eq Eq where
  dom := fun l r e => e ▸ dom l
  final := fun _ _ e _ => e
  seg := by
    intro l r e hl
    subst e
    refine ⟨(· = l), (· = l), rfl, fun u hu => hu ▸ hl, fun u hu => hu ▸ (dom l).mp hl, ?_⟩
    intro l' run
    exact ⟨l', Run.congr (inD := (· = l)) (fun u (hu : u = l) t => same u (hu ▸ hl) t) run, rfl⟩

/-! ## The checker interface -/

/-- Relational contract of a region: from related entries (`Rin`), related exits (`Rout`, which
    also sees the entry pair). -/
structure RegionContract (σ : Type) where
  Rin : σ → σ → Prop
  Rout : σ → σ → σ → σ → Prop

/-- A region pair meets a relational contract: every pair of finished runs from related entries
    is related, and the right side is total where the left is. A checker supplies it through one
    adapter theorem about its public soundness statement. -/
def RegionRefines (stepL stepR : σ → σ → Prop) (inL inR : σ → Prop) (c : RegionContract σ) :
    Prop :=
  ∀ s t, c.Rin s t →
    (∀ l r, Run stepL inL s l → Run stepR inR t r → c.Rout s t l r) ∧
    (Exec stepL inL (fun _ => True) s → Exec stepR inR (fun _ => True) t)

/-- A region theorem gives the matching required by `RelSim.seg`, for a left run that is total in
    the region (the original's typed totality). -/
theorem RegionRefines.matchRun {stepL stepR : σ → σ → Prop} {inL inR : σ → Prop}
    {c : RegionContract σ} (h : RegionRefines stepL stepR inL inR c) {s t : σ} (hin : c.Rin s t)
    (totL : Exec stepL inL (fun _ => True) s) :
    ∀ l, Run stepL inL s l → ∃ r, Run stepR inR t r ∧ c.Rout s t l r := by
  intro l hl
  obtain ⟨part, term⟩ := h s t hin
  obtain ⟨r, hr, _⟩ := (term totL).run
  exact ⟨r, hr, part l r hl hr⟩

end NoCompiler.Core
