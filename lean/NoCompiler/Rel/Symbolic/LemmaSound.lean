import NoCompiler.Rel.Checker.SoundExplore
import NoCompiler.Rel.Symbolic.Lemma

/-
Soundness of the nonlinear lemmas (Rel/Symbolic/Lemma.lean): each lemma once, for all
instantiations; then the decision with hints (`decLem`) is sound when the decision it extends is.
-/
namespace NoCompiler.Rel
namespace NLemma

theorem leT_B (ρ : Env) (a b : Tm) : (leT a b).B ρ = decide ((a.W ρ).toNat ≤ (b.W ρ).toNat) := by
  show evalBr .bgeu (b.W ρ) (a.W ρ) = _
  simp only [evalBr, BitVec.ult]
  by_cases h : (a.W ρ).toNat ≤ (b.W ρ).toNat
  · simp [h, Nat.not_lt.2 h]
  · simp [h, Nat.lt_of_not_le h]

theorem ltT_B (ρ : Env) (a b : Tm) : (ltT a b).B ρ = decide ((a.W ρ).toNat < (b.W ρ).toNat) := by
  show evalBr .bltu (a.W ρ) (b.W ρ) = _
  simp only [evalBr, BitVec.ult]

theorem mulT_W (ρ : Env) (a b : Tm) :
    ((mulT a b).W ρ).toNat = (a.W ρ).toNat * (b.W ρ).toNat % 2 ^ 64 := by
  show (evalR .mul (a.W ρ) (b.W ρ)).toNat = _
  simp only [evalR, BitVec.toNat_mul]

theorem addT_W (ρ : Env) (a b : Tm) :
    ((addT a b).W ρ).toNat = ((a.W ρ).toNat + (b.W ρ).toNat) % 2 ^ 64 := by
  show (evalR .add (a.W ρ) (b.W ρ)).toNat = _
  simp only [evalR, BitVec.toNat_add]

theorem bounds_spec {B D : Tm} {x y : Word} (h : bounds B D = some (x, y)) :
    B = .lit x ∧ D = .lit y ∧ x.toNat * y.toNat < 2 ^ 64 := by
  unfold bounds at h
  split at h
  · split at h
    · cases h; exact ⟨rfl, rfl, by assumption⟩
    · cases h
  · cases h

/-- **Each lemma.** When the premises hold, so do the conclusions. -/
theorem inst_sound {l : NLemma} {args : List Tm} {ps cs : List Tm} (h : l.inst args = some (ps, cs))
    (ρ : Env) (hp : ∀ p ∈ ps, p.B ρ = true) : ∀ c ∈ cs, c.B ρ = true := by
  have lit : ∀ x : Word, ((Tm.lit x).W ρ) = x := fun _ => rfl
  match l, args, h with
  | .mulLe, [a, b, c, d, B, D], h =>
    simp only [inst, Option.map_eq_some_iff] at h
    obtain ⟨⟨x, y⟩, hb, he⟩ := h
    cases he
    obtain ⟨rfl, rfl, hxy⟩ := bounds_spec hb
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      leT_B, lit, decide_eq_true_eq] at hp ⊢
    obtain ⟨hab, hcd, hbx, hdy⟩ := hp
    have hbd : (b.W ρ).toNat * (d.W ρ).toNat < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul hbx hdy) hxy
    have hac : (a.W ρ).toNat * (c.W ρ).toNat ≤ (b.W ρ).toNat * (d.W ρ).toNat := Nat.mul_le_mul hab hcd
    rw [mulT_W, mulT_W, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hac hbd), Nat.mod_eq_of_lt hbd]
    exact hac
  | .rowMajor, [a, b, c, d, B, D], h =>
    simp only [inst, Option.map_eq_some_iff] at h
    obtain ⟨⟨x, y⟩, hb, he⟩ := h
    cases he
    obtain ⟨rfl, rfl, hxy⟩ := bounds_spec hb
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      leT_B, ltT_B, lit, decide_eq_true_eq] at hp ⊢
    obtain ⟨hab, hcd, hbx, hdy⟩ := hp
    have hbd : (b.W ρ).toNat * (d.W ρ).toNat < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul hbx hdy) hxy
    -- a·d + c < (a+1)·d ≤ b·d
    have hrow : (a.W ρ).toNat * (d.W ρ).toNat + (c.W ρ).toNat < (b.W ρ).toNat * (d.W ρ).toNat :=
      Nat.lt_of_lt_of_le (by rw [Nat.succ_mul]; omega) (Nat.mul_le_mul_right _ hab)
    have had : (a.W ρ).toNat * (d.W ρ).toNat < 2 ^ 64 := by omega
    rw [addT_W, mulT_W, mulT_W, Nat.mod_eq_of_lt had, Nat.mod_eq_of_lt hbd,
      Nat.mod_eq_of_lt (by omega)]
    omega
  | .mulBound, [a, b, A, B], h =>
    simp only [inst, Option.map_eq_some_iff] at h
    obtain ⟨⟨x, y⟩, hb, he⟩ := h
    cases he
    obtain ⟨rfl, rfl, hxy⟩ := bounds_spec hb
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      leT_B, lit, decide_eq_true_eq] at hp ⊢
    obtain ⟨hax, hby⟩ := hp
    have hab := Nat.mul_le_mul hax hby
    rw [mulT_W, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hab hxy), BitVec.toNat_mul,
      Nat.mod_eq_of_lt hxy]
    exact hab

end NLemma

theorem lemmaFacts_holds {ls : List Hint} {dec : Path → Tm → Option Bool} (hd : DecSound dec)
    {ρ : Env} {P : Path} (hP : P.Holds ρ) : (lemmaFacts ls dec P).Holds ρ := by
  intro q hq
  simp only [lemmaFacts, List.mem_flatMap] at hq
  obtain ⟨h, -, hq⟩ := hq
  split at hq
  · rename_i ps cs hi
    split at hq
    · rename_i hall
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hq
      have hps : ∀ p ∈ ps, p.B ρ = true := fun p hp => by
        have := List.all_eq_true.1 hall p hp
        rw [← norm_B]; exact hd ρ P _ _ (by simpa using this) hP
      have hc := NLemma.inst_sound hi ρ hps c hc
      rw [← norm_B, litOf_B] at hc
      simpa using hc
    · cases hq
  · cases hq

/-- The decision with hints is sound. -/
theorem decLem_sound {ls : List Hint} {dec : Path → Tm → Option Bool} (hd : DecSound dec) :
    DecSound (decLem ls dec) := by
  intro ρ P c b h hP
  unfold decLem at h
  split at h
  · rename_i hb; cases h; exact hd ρ P c _ hb hP
  · split at h
    · cases h
    · split at h
      · cases h
      · refine hd ρ _ c b h ?_
        intro q hq
        rcases List.mem_append.1 hq with hq | hq
        · exact hP q hq
        · exact lemmaFacts_holds hd hP q hq

end NoCompiler.Rel
