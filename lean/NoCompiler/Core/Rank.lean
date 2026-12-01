/-
Termination from loop measures, for code whose loops are disjoint intervals of its points
(ARM_LOG.md, design 5). Not ISA-specific: a point is an index `k < n`, a loop is an interval
`[head, last]` with a measure of the point's data `a`.

The rank of a point is lexicographic: how far the start of its block (its loop's head, or the
point itself outside every loop) is from the end, then the loop's measure, then how far the
point is from the end. A forward edge lowers the first component or keeps it and the measure
and lowers the last; a backward edge to the head of the loop containing its source keeps the
first and lowers the measure.
-/
namespace NoCompiler.Core

structure Span (α : Type) where
  head : Nat
  last : Nat
  meas : α → Int

namespace Span
variable {α : Type}

def Inside (K : Span α) (k : Nat) : Prop := K.head ≤ k ∧ k ≤ K.last

instance (K : Span α) (k : Nat) : Decidable (K.Inside k) := inferInstanceAs (Decidable (_ ∧ _))

/-- Two spans with no point in common. -/
def Apart (K K' : Span α) : Prop := K.last < K'.head ∨ K'.last < K.head

/-- The span containing `k`, the first in the list. -/
def find (k : Nat) : List (Span α) → Option (Span α)
  | [] => none
  | K :: Ks => if K.Inside k then some K else find k Ks

theorem find_some {k : Nat} : ∀ {L : List (Span α)} {K : Span α}, find k L = some K →
    K ∈ L ∧ K.Inside k
  | [], _, h => by simp [find] at h
  | K0 :: Ks, K, h => by
    simp only [find] at h
    split at h
    · cases h; exact ⟨List.mem_cons_self .., by assumption⟩
    · have := find_some h; exact ⟨List.mem_cons_of_mem _ this.1, this.2⟩

theorem find_none {k : Nat} : ∀ {L : List (Span α)}, find k L = none → ∀ K ∈ L, ¬ K.Inside k
  | [], _, K, hK => by simp at hK
  | K0 :: Ks, h, K, hK => by
    simp only [find] at h
    split at h
    · cases h
    · rcases List.mem_cons.1 hK with rfl | hK
      · assumption
      · exact find_none h K hK

/-- With the spans apart, the span containing `k` is the one `find` gives. -/
theorem find_of_inside {k : Nat} : ∀ {L : List (Span α)}, L.Pairwise Apart → ∀ {K}, K ∈ L →
    K.Inside k → find k L = some K
  | [], _, _, hK, _ => by simp at hK
  | K0 :: Ks, hp, K, hK, hin => by
    rcases List.pairwise_cons.1 hp with ⟨h0, hp⟩
    simp only [find]
    rcases List.mem_cons.1 hK with rfl | hK
    · simp [hin]
    · have : ¬ K0.Inside k := by
        intro h0k
        rcases h0 K hK with h | h
        · exact absurd (Nat.lt_of_le_of_lt h0k.2 (Nat.lt_of_lt_of_le h hin.1)) (Nat.lt_irrefl _)
        · exact absurd (Nat.lt_of_le_of_lt hin.2 (Nat.lt_of_lt_of_le h h0k.1)) (Nat.lt_irrefl _)
      simp only [this, ↓reduceIte]
      exact find_of_inside hp hK hin

end Span

variable {α : Type} (L : List (Span α)) (n : Nat)

/-- Where the block of `k` starts: its span's head, or `k`. -/
def blockStart (k : Nat) : Nat :=
  match Span.find k L with
  | some K => K.head
  | none => k

def rank (k : Nat) (a : α) : Nat × Nat × Nat :=
  (n - blockStart L k,
   (match Span.find k L with
    | some K => (K.meas a + 1).toNat
    | none => 0),
   n - k)

/-- The order ranks decrease in. -/
def RankLt : Nat × Nat × Nat → Nat × Nat × Nat → Prop := Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·))

theorem rankLt_wf : WellFounded RankLt :=
  (Prod.lex Nat.lt_wfRel (Prod.lex Nat.lt_wfRel Nat.lt_wfRel)).wf

variable {L n}

/-- An edge `k → k'` lowers the rank: forward, keeping the measure of every span holding both
    ends; or backward, to the head of a span holding `k`, lowering its non-negative measure. -/
theorem rank_lt (hp : L.Pairwise Span.Apart) {k k' : Nat} {a a' : α} (hk : k < n) (hk' : k' < n)
    (hfwd : k < k' → ∀ K ∈ L, K.Inside k → K.Inside k' → K.meas a' = K.meas a)
    (hback : k' ≤ k → ∃ K ∈ L, K.head = k' ∧ K.Inside k ∧ 0 ≤ K.meas a ∧ K.meas a' < K.meas a) :
    RankLt (rank L n k' a') (rank L n k a) := by
  unfold rank blockStart
  by_cases hlt : k < k'
  · have hf := hfwd hlt
    cases h1 : Span.find k L with
    | some K =>
      obtain ⟨hKm, hKi⟩ := Span.find_some h1
      have hKi' := hKi; simp only [Span.Inside] at hKi'
      cases h2 : Span.find k' L with
      | some K' =>
        obtain ⟨hK'm, hK'i⟩ := Span.find_some h2
        have hK'i' := hK'i; simp only [Span.Inside] at hK'i'
        by_cases hin : K.Inside k'
        · have e : K' = K := by
            have := Span.find_of_inside hp hKm hin; rw [h2] at this; cases this; rfl
          subst e
          have hm := hf K' hKm hKi hin
          simp only [hm]
          try dsimp only
          exact .right _ (.right _ (by omega))
        · simp only [Span.Inside] at hin
          have : K.head < K'.head := by
            by_cases hK'k : K'.Inside k
            · have e := Span.find_of_inside hp hK'm hK'k
              rw [h1] at e
              have e' : K = K' := Option.some.inj e
              subst e'
              exact absurd hK'i' hin
            · simp only [Span.Inside] at hK'k; omega
          try dsimp only
          exact .left _ _ (by omega)
      | none =>
        have hn := Span.find_none h2 K hKm
        simp only [Span.Inside] at hn
        try dsimp only
        exact .left _ _ (by omega)
    | none =>
      have hn := Span.find_none h1
      cases h2 : Span.find k' L with
      | some K' =>
        obtain ⟨hK'm, hK'i⟩ := Span.find_some h2
        have := hn K' hK'm
        simp only [Span.Inside] at this hK'i
        try dsimp only
        exact .left _ _ (by omega)
      | none => exact .left _ _ (show n - k' < n - k by omega)
  · obtain ⟨K, hKm, hh, hKi, h0, hd⟩ := hback (by omega)
    have h1 := Span.find_of_inside hp hKm hKi
    have h2 := Span.find_of_inside hp hKm (show K.Inside k' from ⟨by omega, by have := hKi.2; omega⟩)
    simp only [h1, h2]
    try dsimp only
    exact .right _ (.left _ _ (by omega))

end NoCompiler.Core
