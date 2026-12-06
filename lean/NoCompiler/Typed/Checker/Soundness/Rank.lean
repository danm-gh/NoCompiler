import NoCompiler.Typed.Checker.Soundness.Inv
import NoCompiler.Core.Rank

/-
Termination (the proof's Theorem C) by the shared ranking function of `Core.Rank`: each loop is
a `Core.Span` over positions in the order τ (`Fn.pos`), with its measure; every edge the checker
accepts strictly decreases the rank `Core.rank` (one block per loop, by increasing head, then the
distance to the end) in `Core.RankLt`, which is well founded (`Core.rankLt_wf`).
-/
namespace NoCompiler.Typed

namespace Fn

/-- Loop `L` as a span of positions in τ, with its measure. -/
def span (f : Fn) (L : Loop) : Core.Span Val :=
  ⟨f.pos L.head, f.pos L.last, fun ι => L.meas.eval ι⟩

def spans (f : Fn) : List (Core.Span Val) := f.loops.map f.span

def rank (f : Fn) (k : Nat) (ι : Val) : List Nat := Core.rank f.spans f.size (f.pos k) ι

/-- Loop intervals nest in τ (what `structOk` checks). -/
def Nested (f : Fn) : Prop :=
  ∀ K ∈ f.loops, ∀ L ∈ f.loops, K.head = L.head ∨ f.pos L.last < f.pos K.head ∨
    f.pos K.last < f.pos L.head ∨ (f.pos K.head < f.pos L.head ∧ f.pos L.last ≤ f.pos K.last) ∨
    (f.pos L.head < f.pos K.head ∧ f.pos K.last ≤ f.pos L.last)

/-- Sorted heads and nesting make the spans ordered as `Core.rank_lt` needs. -/
theorem spans_before (f : Fn) (hin : ∀ L ∈ f.loops, f.pos L.head ≤ f.pos L.last)
    (hsorted : (f.loops.map (f.pos ·.head)).Pairwise (· < ·)) (hnest : f.Nested) :
    f.spans.Pairwise Core.Span.Before := by
  unfold spans
  rw [List.pairwise_map] at hsorted ⊢
  refine List.Pairwise.imp_of_mem (fun {K L} hK hL hlt => ?_) hsorted
  unfold span Core.Span.Before
  refine ⟨hlt, ?_⟩
  have := hin L hL
  rcases hnest K hK L hL with e | e | e | e | e
  · rw [e] at hlt; omega
  · omega
  · exact .inl e
  · exact .inr e.2
  · omega

theorem inside_iff (f : Fn) (L : Loop) (k : Nat) :
    f.inside L k = true ↔ (f.span L).Inside (f.pos k) := by
  simp only [inside, span, Core.Span.Inside, Bool.and_eq_true, decide_eq_true_eq]

/-- A forward edge (up in τ): the measures of loops containing both ends are unchanged. -/
theorem rank_fwd (f : Fn) (hb : f.spans.Pairwise Core.Span.Before) {k k' : Nat} {ι ι' : Val}
    (hk : f.pos k < f.pos k') (hk' : f.pos k' < f.size)
    (hag : ∀ L ∈ f.loops, f.inside L k = true → f.inside L k' = true →
      ∀ x ∈ L.meas.vars, ι' x = ι x) : Core.RankLt (f.rank k' ι') (f.rank k ι) := by
  refine Core.rank_lt hb (by omega) hk' (fun K hK h1 h2 _ => ?_) (fun h => by omega)
  obtain ⟨L, hL, rfl⟩ := List.mem_map.1 hK
  have := hag L hL ((f.inside_iff L k).2 h1) ((f.inside_iff L k').2 h2)
  exact IExpr.eval_congr L.meas (fun x hx => this x hx)

/-- A backward edge to the head of `L` from inside it: `L`'s measure decreases, and the measures
    of the other loops containing both ends are unchanged. -/
theorem rank_back (f : Fn) (hb : f.spans.Pairwise Core.Span.Before) {k k' : Nat} {ι ι' : Val}
    {L : Loop} (hL : L ∈ f.loops)
    (hh : L.head = k') (hk : f.pos k' ≤ f.pos k) (hkl : f.pos k ≤ f.pos L.last)
    (hn : f.pos L.last < f.size)
    (hag : ∀ K ∈ f.loops, K.head ≠ k' → f.inside K k = true → f.inside K k' = true →
      ∀ x ∈ K.meas.vars, ι' x = ι x)
    (h0 : 0 ≤ L.meas.eval ι) (hlt : L.meas.eval ι' < L.meas.eval ι) :
    Core.RankLt (f.rank k' ι') (f.rank k ι) := by
  refine Core.rank_lt hb (by omega) (by omega) (fun K hK h1 h2 hor => ?_) (fun _ => ?_)
  · obtain ⟨K, hKl, rfl⟩ := List.mem_map.1 hK
    have hne : K.head ≠ k' := by
      rintro rfl
      rcases hor with h | h
      · omega
      · exact h rfl
    have := hag K hKl hne ((f.inside_iff K k).2 h1) ((f.inside_iff K k').2 h2)
    exact IExpr.eval_congr K.meas (fun x hx => this x hx)
  · subst hh
    exact ⟨f.span L, List.mem_map_of_mem hL, rfl, ⟨hk, hkl⟩, h0, hlt⟩

end Fn

end NoCompiler.Typed
