/-
Termination from loop measures, for code whose loops are intervals of its points, nested or
apart (ARM_LOG.md, design 5 and audit A-9). Not ISA-specific: a point is an index `k < n`, a
loop is an interval `[head, last]` with a measure of the point's data `a`.

The rank of a point is a list, compared lexicographically: for each loop in the order of their
heads, where the point is with respect to it (before it, inside it with the loop's measure, or
after it), then how far the point is from the end. A forward edge moves no point backwards
with respect to any loop, keeps the measure of every loop holding both ends, and lowers the
last entry. A backward edge to the head of a loop holding its source leaves every loop with an
earlier head as it was (those loops are apart from it or hold it) and lowers that loop's
measure; what happens to the loops inside it comes later in the list.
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

/-- `K` comes first (an earlier head), and `K'` is apart from it or inside it. -/
def Before (K K' : Span α) : Prop := K.head < K'.head ∧ (K.last < K'.head ∨ K'.last ≤ K.last)

/-- Where `k` is with respect to the span: before it, inside it (with the measure), after it. -/
def entry (K : Span α) (k : Nat) (a : α) : List Nat :=
  if k < K.head then [2, 0] else if k ≤ K.last then [1, (K.meas a + 1).toNat] else [0, 0]

theorem entry_length (K : Span α) (k : Nat) (a : α) : (K.entry k a).length = 2 := by
  unfold entry
  split
  · rfl
  · split <;> rfl

end Span

variable {α : Type} (L : List (Span α)) (n : Nat)

def rank (k : Nat) (a : α) : List Nat := L.flatMap (fun K => K.entry k a) ++ [n - k]

/-- The order ranks decrease in: lexicographic, between lists of one length. -/
def RankLt (r r' : List Nat) : Prop := r.length = r'.length ∧ List.Lex (· < ·) r r'

theorem rankLt_wf : WellFounded RankLt := by
  constructor
  intro l
  suffices h : ∀ N, ∀ l : List Nat, l.length = N → Acc RankLt l from h _ l rfl
  intro N
  induction N with
  | zero =>
    intro l hl
    refine ⟨_, fun r ⟨_, hlt⟩ => ?_⟩
    rw [List.length_eq_zero_iff.1 hl] at hlt
    cases hlt
  | succ N ih =>
    have key : ∀ x, ∀ t : List Nat, t.length = N → Acc RankLt (x :: t) := by
      intro x
      induction x using Nat.strongRecOn with
      | _ x ihx =>
        intro t ht
        have hacc := ih t ht
        revert ht
        induction hacc with
        | intro t _ iht =>
          intro ht
          refine ⟨_, fun r ⟨hlen, hlt⟩ => ?_⟩
          cases hlt with
          | nil => simp at hlen
          | @cons _ u _ h =>
            simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
            exact iht u ⟨hlen, h⟩ (by omega)
          | @rel y u _ _ h =>
            simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
            exact ihx y h u (by omega)
    intro l hl
    match l, hl with
    | x :: t, hl => exact key x t (by simpa using hl)

theorem rank_length (k : Nat) (a : α) : (rank L n k a).length = 2 * L.length + 1 := by
  unfold rank
  rw [List.length_append, List.length_flatMap]
  simp only [Span.entry_length, List.length_singleton]
  induction L with
  | nil => rfl
  | cons K L ih => simp only [List.map_cons, List.sum_cons, List.length_cons] at ih ⊢; omega

variable {L n}

/-- A lexicographic decrease in a prefix of equal length is one of the whole. -/
theorem lex_append {x y u v : List Nat} (h : List.Lex (· < ·) x y) (hl : x.length = y.length) :
    List.Lex (· < ·) (x ++ u) (y ++ v) := by
  induction h with
  | nil => simp at hl
  | rel h => exact .rel h
  | cons _ ih => exact .cons (ih (by simpa using hl))

theorem lex_prefix {p x y : List Nat} (h : List.Lex (· < ·) x y) :
    List.Lex (· < ·) (p ++ x) (p ++ y) := by
  induction p with
  | nil => exact h
  | cons a p ih => exact .cons ih

/-- Each loop's entry no larger, the last entry smaller: the whole smaller. -/
theorem lex_blocks {f g : Span α → List Nat} (hf : ∀ K, (f K).length = 2)
    (hg : ∀ K, (g K).length = 2) {t t' : List Nat} (ht : List.Lex (· < ·) t' t) :
    ∀ L : List (Span α), (∀ K ∈ L, g K = f K ∨ List.Lex (· < ·) (g K) (f K)) →
      List.Lex (· < ·) (L.flatMap g ++ t') (L.flatMap f ++ t)
  | [], _ => ht
  | K :: L, h => by
    simp only [List.flatMap_cons, List.append_assoc]
    rcases h K (List.mem_cons_self ..) with e | e
    · rw [e]
      exact lex_prefix (lex_blocks hf hg ht L (fun K hK => h K (List.mem_cons_of_mem _ hK)))
    · exact lex_append e (by rw [hf, hg])

theorem toNat_succ_lt {m m' : Int} (h0 : 0 ≤ m) (h : m' < m) : (m' + 1).toNat < (m + 1).toNat := by
  omega

/-- An edge `k → k'` lowers the rank: forward, keeping the measure of every span holding both
    ends; or backward, to the head of a span holding `k`, lowering its non-negative measure and
    keeping that of every other span holding both ends. -/
theorem rank_lt (hs : L.Pairwise Span.Before) {k k' : Nat} {a a' : α} (hk : k < n)
    (hk' : k' < n)
    (hsame : ∀ K ∈ L, K.Inside k → K.Inside k' → (k < k' ∨ K.head ≠ k') → K.meas a' = K.meas a)
    (hback : k' ≤ k → ∃ K ∈ L, K.head = k' ∧ K.Inside k ∧ 0 ≤ K.meas a ∧ K.meas a' < K.meas a) :
    RankLt (rank L n k' a') (rank L n k a) := by
  refine ⟨by rw [rank_length, rank_length], ?_⟩
  unfold rank
  by_cases hlt : k < k'
  · refine lex_blocks (fun K => Span.entry_length K k a) (fun K => Span.entry_length K k' a')
      (.rel (show n - k' < n - k by omega)) L (fun K hK => ?_)
    unfold Span.entry
    by_cases h1 : k' < K.head
    · simp [h1, show k < K.head by omega]
    · by_cases h2 : k' ≤ K.last
      · simp only [h1, h2, ↓reduceIte]
        by_cases h3 : k < K.head
        · simp only [h3, ↓reduceIte]; exact .inr (.rel (by decide))
        · have hm := hsame K hK ⟨by omega, by omega⟩ ⟨by omega, h2⟩ (.inl hlt)
          simp [h3, show k ≤ K.last by omega, hm]
      · simp only [h1, h2, ↓reduceIte]
        by_cases h3 : k < K.head
        · simp only [h3, ↓reduceIte]; exact .inr (.rel (by decide))
        · by_cases h4 : k ≤ K.last
          · simp only [h3, h4, ↓reduceIte]; exact .inr (.rel (by decide))
          · simp [h3, h4]
  · obtain ⟨K0, hK0, hh, hin, h0, hd⟩ := hback (by omega)
    -- the spans before `K0` keep their entries; `K0`'s measure decreases
    suffices h : ∀ L : List (Span α), L.Pairwise Span.Before → K0 ∈ L → (∀ K ∈ L, K.Inside k →
        K.Inside k' → (k < k' ∨ K.head ≠ k') → K.meas a' = K.meas a) →
        List.Lex (· < ·) (L.flatMap (fun K => K.entry k' a') ++ [n - k'])
          (L.flatMap (fun K => K.entry k a) ++ [n - k]) from h L hs hK0 hsame
    intro L
    induction L with
    | nil => intro _ h; cases h
    | cons S L ih =>
      intro hp hm hsm
      rcases List.pairwise_cons.1 hp with ⟨hS, hp⟩
      simp only [List.flatMap_cons, List.append_assoc]
      rcases List.mem_cons.1 hm with rfl | hm
      · -- at `K0`: inside at both ends, a smaller measure
        refine lex_append ?_ (by rw [Span.entry_length, Span.entry_length])
        unfold Span.entry
        have hk0 : ¬ k' < K0.head := by omega
        have hl' : k' ≤ K0.last := by have := hin.2; omega
        have hk1 : ¬ k < K0.head := by have := hin.1; omega
        rw [if_neg hk0, if_pos hl', if_neg hk1, if_pos hin.2]
        exact .cons (.rel (toNat_succ_lt h0 hd))
      · -- before `K0`: apart from it (after at both ends) or holding it (the same measure)
        obtain ⟨hlt0, hc⟩ := hS K0 hm
        have e : S.entry k' a' = S.entry k a := by
          unfold Span.entry
          have hkk : k' ≤ k := by omega
          have hi1 := hin.1
          have hi2 := hin.2
          rcases hc with hc | hc
          · simp [show ¬ k' < S.head by omega, show ¬ k' ≤ S.last by omega,
              show ¬ k < S.head by omega, show ¬ k ≤ S.last by have := hin.1; omega]
          · have hm' := hsm S (List.mem_cons_self ..) ⟨by omega, by have := hin.2; omega⟩
              ⟨by omega, by omega⟩ (.inr (by omega))
            simp [show ¬ k' < S.head by omega, show k' ≤ S.last by omega,
              show ¬ k < S.head by omega, show k ≤ S.last by have := hin.2; omega, hm']
        rw [e]
        exact lex_prefix (ih hp hm (fun K hK => hsm K (List.mem_cons_of_mem _ hK)))

end NoCompiler.Core
