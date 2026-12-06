import NoCompiler.Rel.Symbolic.DagNSound

/-!
# Soundness of the normalizers of `Rel/DagN.lean`

Part 4 of the soundness proof: the normal forms (`unfoldLow`, the disjoint `or`, the column
split) and the fuel induction over the mutual normalizers (`norm_spec`). A normalizer's result
`(ds', r)` is sound for a value `v` (`Sem`) when `ds'` extends `ds` and, in any final table `F`
that extends `ds'`, `r` evaluates to `v`.
-/
namespace NoCompiler.Rel.DagN
open NoCompiler NoCompiler.Rel
open NoCompiler.Rel.Dag (sumT eval_const eval_atom eval_add eval_scale eval_sub eval_isConst)

local notation "L" => NoCompiler.Rel.Dag.Lin

set_option linter.unusedSectionVars false

/-! ## Arithmetic -/

theorem srl_add_twoPow (x K : Word) {n : Nat} (hn : n < 64) (h : x.toNat + 2 ^ n * K.toNat < 2 ^ 64) :
    (x + BitVec.twoPow 64 n * K) >>> n = x >>> n + K := by
  apply BitVec.eq_of_toNat_eq
  have hpn : 2 ^ n < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) hn
  have e1 : (BitVec.twoPow 64 n * K).toNat = 2 ^ n * K.toNat := by
    rw [BitVec.toNat_mul, BitVec.toNat_twoPow, Nat.mod_eq_of_lt hpn, Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_add, e1, Nat.mod_eq_of_lt h, Nat.shiftRight_eq_div_pow,
    BitVec.toNat_add, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    Nat.add_mul_div_left _ _ (Nat.two_pow_pos n)]
  apply (Nat.mod_eq_of_lt _).symm
  have : x.toNat / 2 ^ n ≤ x.toNat := Nat.div_le_self _ _
  have : K.toNat ≤ 2 ^ n * K.toNat := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos n)
  omega

theorem mask_eq {m : Word} {n : Nat} (hn : n < 64) (h : m.toNat + 1 = 2 ^ n) : m = BitVec.ofNat 64 (2 ^ n - 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := Nat.pow_lt_pow_right (a := 2) (by omega) hn; omega)]
  omega

theorem and_low_id (x : Word) {n : Nat} (hn : n < 64) (h : x.toNat < 2 ^ n) :
    x &&& BitVec.ofNat 64 (2 ^ n - 1) = x := by
  apply BitVec.eq_of_toNat_eq
  rw [and_mask_toNat _ hn, Nat.mod_eq_of_lt h]

theorem lowMask_spec {m : Word} {n : Nat} (h : lowMask m = some n) : 0 < n ∧ n < 64 ∧ m.toNat + 1 = 2 ^ n := by
  unfold lowMask at h
  simp only at h
  split at h
  · rename_i hc; cases h; exact hc
  · cases h

theorem srl_big (x : Word) {n : Nat} (hn : 64 ≤ n) : x >>> n = 0 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have := x.isLt
  have : 2 ^ 64 ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hn
  exact (Nat.div_eq_of_lt (by omega)).trans rfl

theorem srl_small (x : Word) {n : Nat} (h : x.toNat < 2 ^ n) : x >>> n = 0 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  exact (Nat.div_eq_of_lt h).trans rfl

theorem wsum_map_neg {β} (f : β → Word) : ∀ l : List β, wsum (l.map fun b => -f b) = -wsum (l.map f)
  | [] => by simp [wsum]
  | b :: r => by
    simp only [List.map_cons, wsum_cons, wsum_map_neg f r, BitVec.neg_add, BitVec.sub_eq_add_neg]

/-- The disjoint `or`. -/
theorem disjoint_spec {bx : Nat} {y : L} (h : disjoint bx y = true) (v : Nat → Word) (x : Word)
    (hx : x.toNat ≤ bx) : x ||| y.eval v = x + y.eval v := by
  unfold disjoint at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨hb, hc⟩, ht⟩ := h
  generalize hB : ((bx + 1).log2 + if bx + 1 = 2 ^ (bx + 1).log2 then 0 else 1) = b at hb hc ht
  have key : bx < 2 ^ b := by
    rw [← hB]; split
    · rename_i he; rw [Nat.add_zero]; omega
    · have := @Nat.lt_log2_self (bx + 1); omega
  apply or_eq_add x (y.eval v) (Nat.lt_of_le_of_lt hx key)
  have h64 : 2 ^ b ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 (by omega)
  have hs : ∀ t : List (Nat × Word), (∀ p ∈ t, p.2.toNat % 2 ^ b = 0) → 2 ^ b ∣ sumN v t := by
    intro t
    induction t with
    | nil => intro _; simp [sumN]
    | cons p r ih =>
      intro hp
      simp only [sumN, List.map_cons, List.sum_cons]
      apply Nat.dvd_add
      · rw [BitVec.toNat_mul, Nat.dvd_mod_iff h64]
        exact Nat.dvd_mul_right_of_dvd (Nat.dvd_of_mod_eq_zero (hp p (by simp))) _
      · exact ih (fun q hq => hp q (by simp [hq]))
  rw [lin_toNat, cwords_sum]
  apply Nat.mod_eq_zero_of_dvd
  rw [Nat.dvd_mod_iff h64]
  exact Nat.dvd_add (hs _ ht) (Nat.dvd_of_mod_eq_zero hc)

/-! ## Results of the normalizers -/

/-- `r`, built from `ds`, is `v` in every final table that extends it. -/
def Sem (s0 : State) (F : Tab) (ds : DS) (r : DS × L) (v : Word) : Prop :=
  Prefix ds.tab r.1.tab ∧ (Prefix r.1.tab F → r.2.eval (vals s0 F) = v)

theorem Sem.same {s0 : State} {F : Tab} {ds : DS} {r : L} {v : Word}
    (h : Prefix ds.tab F → r.eval (vals s0 F) = v) : Sem s0 F ds (ds, r) v :=
  ⟨Prefix.refl _, h⟩

section
variable (s0 : State) {F : Tab} {B : Inputs} (hw : wfTabN F B = true)
  (hb : ∀ i, (vals s0 F i).toNat ≤ bndAt F i)

/-! ## Folding a low part back -/

theorem fold_low {n : Nat} (hn : n < 64) : ∀ (hs : List (Nat × L × Word)),
    (∀ hh ∈ hs, vals s0 F hh.1 = hh.2.1.eval (vals s0 F) &&& BitVec.ofNat 64 (2 ^ n - 1)) →
    ∀ acc : L, (hs.foldl (fun acc h => (acc.sub ((NoCompiler.Rel.Dag.Lin.atom h.1).scale h.2.2)).add
        (h.2.1.scale h.2.2)) acc).eval (vals s0 F) =
      acc.eval (vals s0 F) + BitVec.twoPow 64 n * wsum (hs.map fun (hh : Nat × L × Word) => hh.2.2 * (hh.2.1.eval (vals s0 F) >>> n))
  | [], _, acc => by simp [wsum]
  | hh :: r, hm, acc => by
    simp only [List.foldl_cons, List.map_cons, wsum_cons]
    rw [fold_low hn r (fun h' hh' => hm h' (by simp [hh'])) _]
    simp only [eval_add, eval_sub, eval_scale, eval_atom]
    rw [hm hh (by simp)]
    have e : hh.2.2 * hh.2.1.eval (vals s0 F) - hh.2.2 * (hh.2.1.eval (vals s0 F) &&& BitVec.ofNat 64 (2 ^ n - 1)) =
        BitVec.twoPow 64 n * (hh.2.2 * (hh.2.1.eval (vals s0 F) >>> n)) := by
      rw [← BitVec.mul_sub, sub_and_eq _ hn, ← BitVec.mul_assoc, BitVec.mul_comm hh.2.2, BitVec.mul_assoc]
    rw [BitVec.mul_add]
    generalize hh.2.2 * hh.2.1.eval (vals s0 F) = A at e
    generalize hh.2.2 * (hh.2.1.eval (vals s0 F) &&& BitVec.ofNat 64 (2 ^ n - 1)) = Z at e
    generalize BitVec.twoPow 64 n * (hh.2.2 * (hh.2.1.eval (vals s0 F) >>> n)) = K at e
    generalize BitVec.twoPow 64 n * wsum _ = K' 
    bv_omega

include hb in
theorem fold_low_bound {T : Tab} (hT : Prefix T F) (n : Nat) : ∀ hs : List (Nat × L × Word),
    2 ^ n * (wsum (hs.map fun (hh : Nat × L × Word) => hh.2.2 * (hh.2.1.eval (vals s0 F) >>> n))).toNat ≤
      (hs.map fun hh => hh.2.2.toNat * linBound T hh.2.1).sum := by
  intro hs
  have h1 : (wsum (hs.map fun (hh : Nat × L × Word) => hh.2.2 * (hh.2.1.eval (vals s0 F) >>> n))).toNat ≤
      nsum (hs.map fun (hh : Nat × L × Word) => hh.2.2 * (hh.2.1.eval (vals s0 F) >>> n)) := by
    rw [wsum_toNat]; exact Nat.mod_le _ _
  refine Nat.le_trans (Nat.mul_le_mul_left _ h1) ?_
  clear h1
  induction hs with
  | nil => simp [nsum]
  | cons hh r ih =>
    simp only [List.map_cons, nsum_cons, List.sum_cons, Nat.mul_add]
    refine Nat.add_le_add ?_ ih
    have a1 := mul_toNat_le hh.2.2 (hh.2.1.eval (vals s0 F) >>> n)
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at a1
    have a2 := linBound_spec (vals s0 F) T (le_bndAt hb hT) hh.2.1
    have a3 := Nat.mul_div_le (hh.2.1.eval (vals s0 F)).toNat (2 ^ n)
    calc 2 ^ n * (hh.2.2 * (hh.2.1.eval (vals s0 F) >>> n)).toNat
        ≤ 2 ^ n * (hh.2.2.toNat * ((hh.2.1.eval (vals s0 F)).toNat / 2 ^ n)) := Nat.mul_le_mul_left _ a1
      _ = hh.2.2.toNat * (2 ^ n * ((hh.2.1.eval (vals s0 F)).toNat / 2 ^ n)) := Nat.mul_left_comm _ _ _
      _ ≤ hh.2.2.toNat * linBound T hh.2.1 := Nat.mul_le_mul_left _ (Nat.le_trans a3 a2)

include hw hb in
theorem unfoldLow_spec {T : Tab} (hT : Prefix T F) {x x2 : L} {n : Nat} (hn : n < 64)
    {folded : List (L × Word)} (h : unfoldLow T x n = some (x2, folded)) :
    x2.eval (vals s0 F) = x.eval (vals s0 F) +
      BitVec.twoPow 64 n * wsum (folded.map fun (sc : L × Word) => sc.2 * (sc.1.eval (vals s0 F) >>> n)) ∧
    2 ^ n * (wsum (folded.map fun (sc : L × Word) => sc.2 * (sc.1.eval (vals s0 F) >>> n))).toNat ≤
      (folded.map fun sc => sc.2.toNat * linBound T sc.1).sum := by
  unfold unfoldLow at h
  simp only at h
  split at h
  · cases h
  · obtain ⟨h1, h2⟩ := Prod.mk.inj (Option.some.inj h)
    subst h1 h2
    simp only [List.map_map, Function.comp_def]
    refine ⟨fold_low s0 hn _ ?_ x, fold_low_bound s0 hb hT n _⟩
    intro hh hmem
    rw [List.mem_filterMap] at hmem
    obtain ⟨p, _, hf⟩ := hmem
    split at hf
    · rename_i s m he
      split at hf
      · rename_i hc
        cases hf
        cases he' : T[p.1]? with
        | none => rw [he'] at he; cases he
        | some e =>
          rw [he'] at he
          simp only [Option.map_some, Option.some.injEq] at he
          rw [vals_spec s0 hw (hT _ _ he'), he]
          simp only [Atom.eval, evalR]
          rw [eval_isConst hc.1, ← mask_eq hn hc.2.1]
      · cases hf
    · cases hf

end

/-! ## Helpers -/

theorem Prefix.of_size {T T' : Tab} (h : Prefix T T') (hs : T'.size = T.size) : Prefix T' T := by
  intro i e he
  have hi : i < T'.size := by
    rcases Nat.lt_or_ge i T'.size with h' | h'
    · exact h'
    · rw [Array.getElem?_eq_none h'] at he; cases he
  rw [hs] at hi
  have := h i T[i] (Array.getElem?_eq_getElem hi)
  rw [he] at this
  rw [Array.getElem?_eq_getElem hi, Option.some.inj this]

theorem ordered_evalN (s0 : State) (op : ROp) (h : commutes op = true) (x y : L) (v : Nat → Word) :
    (ordered op x y).eval s0 v = evalR op (x.eval v) (y.eval v) := by
  unfold ordered; split <;> simp only [Atom.eval]; exact evalR_comm op h _ _

theorem opAtom_eval (s0 : State) (op : ROp) (x y : L) (v : Nat → Word) :
    (if commutes op then ordered op x y else .rop op x y).eval s0 v = evalR op (x.eval v) (y.eval v) := by
  split
  · rename_i h; exact ordered_evalN s0 op h x y v
  · rfl

theorem sumT_wsum (v : Nat → Word) : ∀ t : List (Nat × Word), sumT v t = wsum (t.map fun p => p.2 * v p.1)
  | [] => rfl
  | p :: r => by simp only [sumT, List.map_cons, wsum_cons, sumT_wsum v r]

/-- A linear form is the sum of its words. -/
theorem lin_wsum (v : Nat → Word) (x : L) :
    x.eval v = wsum (x.t.map (fun p : Nat × Word => p.2 * v p.1) ++ cwords x) := by
  rw [wsum_append, Dag.Lin.eval, sumT_wsum]
  unfold cwords; split
  · rename_i h; rw [h]; simp [wsum]
  · simp only [wsum, List.foldr_cons, List.foldr_nil]; bv_omega

theorem single_eval (v : Nat → Word) (p : Nat × Word) : (⟨0, [p]⟩ : L).eval v = p.2 * v p.1 := by
  simp [Dag.Lin.eval, sumT]

theorem shl_eq (x : Word) (k : Nat) : x <<< k = BitVec.twoPow 64 k * x := by
  rw [BitVec.shiftLeft_eq_mul_twoPow, BitVec.mul_comm]

section
variable (s0 : State) (F : Tab)

/-- A step of a fold that adds `g b` to the accumulated value. -/
theorem fold_sem {β : Type} (f : DS × L → β → DS × L) (g : β → Word)
    (hf : ∀ acc b, Prefix acc.1.tab (f acc b).1.tab ∧
      (Prefix (f acc b).1.tab F → (f acc b).2.eval (vals s0 F) = acc.2.eval (vals s0 F) + g b)) :
    ∀ (l : List β) (acc : DS × L), Prefix acc.1.tab (l.foldl f acc).1.tab ∧
      (Prefix (l.foldl f acc).1.tab F → (l.foldl f acc).2.eval (vals s0 F) = acc.2.eval (vals s0 F) + wsum (l.map g))
  | [], acc => ⟨Prefix.refl _, fun _ => by simp [wsum]⟩
  | b :: r, acc => by
    obtain ⟨p1, e1⟩ := hf acc b
    obtain ⟨p2, e2⟩ := fold_sem f g hf r (f acc b)
    refine ⟨p1.trans p2, fun hF => ?_⟩
    simp only [List.foldl_cons, List.map_cons, wsum_cons] at hF ⊢
    rw [e2 hF, e1 (p2.trans hF), BitVec.add_assoc]

/-- The same with two accumulated values. -/
theorem fold_sem2 {β : Type} (f : DS × L × L → β → DS × L × L) (g h : β → Word)
    (hf : ∀ acc b, Prefix acc.1.tab (f acc b).1.tab ∧
      (Prefix (f acc b).1.tab F → (f acc b).2.1.eval (vals s0 F) = acc.2.1.eval (vals s0 F) + g b ∧
        (f acc b).2.2.eval (vals s0 F) = acc.2.2.eval (vals s0 F) + h b)) :
    ∀ (l : List β) (acc : DS × L × L), Prefix acc.1.tab (l.foldl f acc).1.tab ∧
      (Prefix (l.foldl f acc).1.tab F →
        (l.foldl f acc).2.1.eval (vals s0 F) = acc.2.1.eval (vals s0 F) + wsum (l.map g) ∧
        (l.foldl f acc).2.2.eval (vals s0 F) = acc.2.2.eval (vals s0 F) + wsum (l.map h))
  | [], acc => ⟨Prefix.refl _, fun _ => by simp [wsum]⟩
  | b :: r, acc => by
    obtain ⟨p1, e1⟩ := hf acc b
    obtain ⟨p2, e2⟩ := fold_sem2 f g h hf r (f acc b)
    refine ⟨p1.trans p2, fun hF => ?_⟩
    simp only [List.foldl_cons, List.map_cons, wsum_cons] at hF ⊢
    obtain ⟨a1, a2⟩ := e2 hF
    obtain ⟨b1, b2⟩ := e1 (p2.trans hF)
    rw [a1, a2, b1, b2, BitVec.add_assoc, BitVec.add_assoc]
    exact ⟨rfl, rfl⟩


theorem fold_sem' {β : Type} {f : DS × L → β → DS × L} (g : β → Word)
    (hf : ∀ acc b, Prefix acc.1.tab (f acc b).1.tab ∧
      (Prefix (f acc b).1.tab F → (f acc b).2.eval (vals s0 F) = acc.2.eval (vals s0 F) + g b))
    {l : List β} {acc r : DS × L} (h : l.foldl f acc = r) :
    Prefix acc.1.tab r.1.tab ∧ (Prefix r.1.tab F → r.2.eval (vals s0 F) = acc.2.eval (vals s0 F) + wsum (l.map g)) :=
  h ▸ fold_sem s0 F f g hf l acc

theorem fold_sem2' {β : Type} {f : DS × L × L → β → DS × L × L} (g h : β → Word)
    (hf : ∀ acc b, Prefix acc.1.tab (f acc b).1.tab ∧
      (Prefix (f acc b).1.tab F → (f acc b).2.1.eval (vals s0 F) = acc.2.1.eval (vals s0 F) + g b ∧
        (f acc b).2.2.eval (vals s0 F) = acc.2.2.eval (vals s0 F) + h b))
    {l : List β} {acc r : DS × L × L} (e : l.foldl f acc = r) :
    Prefix acc.1.tab r.1.tab ∧
      (Prefix r.1.tab F → r.2.1.eval (vals s0 F) = acc.2.1.eval (vals s0 F) + wsum (l.map g) ∧
        r.2.2.eval (vals s0 F) = acc.2.2.eval (vals s0 F) + wsum (l.map h)) :=
  e ▸ fold_sem2 s0 F f g h hf l acc

end

theorem fold_const (v : Nat → Word) (h : Word → Word) :
    ∀ (l : List Word) (a : L), (l.foldl (fun acc c => acc.add (.const (h c))) a).eval v = a.eval v + wsum (l.map h)
  | [], a => by simp [wsum]
  | c :: r, a => by
    simp only [List.foldl_cons, List.map_cons, wsum_cons]
    rw [fold_const v h r, eval_add, eval_const, BitVec.add_assoc]

theorem fold_const2 (v : Nat → Word) (g h : Word → Word) :
    ∀ (l : List Word) (a : DS × L × L),
      (l.foldl (fun acc c => (acc.1, acc.2.1.add (.const (g c)), acc.2.2.add (.const (h c)))) a).1 = a.1 ∧
      (l.foldl (fun acc c => (acc.1, acc.2.1.add (.const (g c)), acc.2.2.add (.const (h c)))) a).2.1.eval v =
        a.2.1.eval v + wsum (l.map g) ∧
      (l.foldl (fun acc c => (acc.1, acc.2.1.add (.const (g c)), acc.2.2.add (.const (h c)))) a).2.2.eval v =
        a.2.2.eval v + wsum (l.map h)
  | [], a => by simp [wsum]
  | c :: r, a => by
    simp only [List.foldl_cons, List.map_cons, wsum_cons]
    obtain ⟨e0, e1, e2⟩ := fold_const2 v g h r (a.1, a.2.1.add (.const (g c)), a.2.2.add (.const (h c)))
    rw [e0, e1, e2]
    simp [BitVec.add_assoc]

theorem fold_const2' (v : Nat → Word) (g h : Word → Word) {f : DS × L × L → Word → DS × L × L}
    (hf : ∀ acc c, f acc c = (acc.1, acc.2.1.add (.const (g c)), acc.2.2.add (.const (h c))))
    {l : List Word} {a r : DS × L × L} (e : l.foldl f a = r) :
    r.1 = a.1 ∧ r.2.1.eval v = a.2.1.eval v + wsum (l.map g) ∧ r.2.2.eval v = a.2.2.eval v + wsum (l.map h) := by
  have : f = fun acc c => (acc.1, acc.2.1.add (.const (g c)), acc.2.2.add (.const (h c))) := funext fun _ => funext (hf _)
  subst this
  exact e ▸ fold_const2 v g h l a

/-! ## The induction on fuel -/

/-- What the normalizers compute, at fuel `fu`. -/
structure NormOK (s0 : State) (F : Tab) (B : Inputs) (rules : List Rule) (fu : Nat) : Prop where
  hSrl : ∀ ds x n, Sem s0 F ds (nSrl B rules fu ds x n) (x.eval (vals s0 F) >>> n)
  hSplit : ∀ ds x n, 0 < n → n < 64 → Sem s0 F ds (split B rules fu ds x n) (x.eval (vals s0 F) >>> n)
  hAnd : ∀ ds x m, Sem s0 F ds (nAnd B rules fu ds x m) (x.eval (vals s0 F) &&& m.eval (vals s0 F))
  hOr : ∀ ds x y, Sem s0 F ds (nOr B rules fu ds x y) (x.eval (vals s0 F) ||| y.eval (vals s0 F))
  hOp : ∀ ds op x y, Sem s0 F ds (nOp B rules fu ds op x y) (evalR op (x.eval (vals s0 F)) (y.eval (vals s0 F)))
  hBound : ∀ ds x, Prefix ds.tab F → (x.eval (vals s0 F)).toNat ≤ bound B rules fu ds x
  hApply : ∀ ds head args r, applyRules B rules fu ds head args = some r →
    Sem s0 F ds r (headVal (vals s0 F) head args)
  hBuild : ∀ ds p env, Sem s0 F ds (build B rules fu ds p env) (p.eval (envV (vals s0 F) env))
  hRop : ∀ ds op x y, Sem s0 F ds (nRop B rules fu ds op x y) (evalR op (x.eval (vals s0 F)) (y.eval (vals s0 F)))

section
variable (s0 : State) {F : Tab} {B : Inputs} (rules : List Rule) (hw : wfTabN F B = true)
  (hb : ∀ i, (vals s0 F i).toNat ≤ bndAt F i) (hr : ∀ r ∈ rules, r.Valid)

include hw

theorem mk_sem (ds : DS) (a : Atom) {v : Word} (hv : a.eval s0 (vals s0 F) = v) :
    Sem s0 F ds (mkAtom B ds a) v := by
  obtain ⟨hp, he⟩ := mkAtom_spec s0 hw ds a
  exact ⟨hp, fun hF => by rw [he hF, hv]⟩

theorem buildRaw_spec : ∀ (p : Pat) (ds : DS) (env : List (Nat × L)),
    Sem s0 F ds (buildRaw B ds p env) (p.eval (envV (vals s0 F) env))
  | .var i, ds, env => Sem.same fun _ => rfl
  | .num k, ds, env => Sem.same fun _ => by simp [Pat.eval]
  | .add a b, ds, env => by
    simp only [buildRaw]
    rcases h1 : buildRaw B ds a env with ⟨d1, x⟩
    rcases h2 : buildRaw B d1 b env with ⟨d2, y⟩
    obtain ⟨p1, e1⟩ := buildRaw_spec a ds env; rw [h1] at p1 e1
    obtain ⟨p2, e2⟩ := buildRaw_spec b d1 env; rw [h2] at p2 e2
    exact ⟨p1.trans p2, fun hF => by simp only [eval_add, Pat.eval, e1 (p2.trans hF), e2 hF]⟩
  | .sub a b, ds, env => by
    simp only [buildRaw]
    rcases h1 : buildRaw B ds a env with ⟨d1, x⟩
    rcases h2 : buildRaw B d1 b env with ⟨d2, y⟩
    obtain ⟨p1, e1⟩ := buildRaw_spec a ds env; rw [h1] at p1 e1
    obtain ⟨p2, e2⟩ := buildRaw_spec b d1 env; rw [h2] at p2 e2
    exact ⟨p1.trans p2, fun hF => by simp only [eval_sub, Pat.eval, e1 (p2.trans hF), e2 hF]⟩
  | .scale k a, ds, env => by
    simp only [buildRaw]
    rcases h1 : buildRaw B ds a env with ⟨d1, x⟩
    obtain ⟨p1, e1⟩ := buildRaw_spec a ds env; rw [h1] at p1 e1
    exact ⟨p1, fun hF => by simp only [eval_scale, Pat.eval, e1 hF]⟩
  | .op o a b, ds, env => by
    simp only [buildRaw]
    rcases h1 : buildRaw B ds a env with ⟨d1, x⟩
    rcases h2 : buildRaw B d1 b env with ⟨d2, y⟩
    obtain ⟨p1, e1⟩ := buildRaw_spec a ds env; rw [h1] at p1 e1
    obtain ⟨p2, e2⟩ := buildRaw_spec b d1 env; rw [h2] at p2 e2
    obtain ⟨p3, e3⟩ := mkAtom_spec s0 hw d2 (.rop o x y)
    exact ⟨p1.trans (p2.trans p3), fun hF => by
      rw [e3 hF]; simp only [Atom.eval, Pat.eval, e1 (p2.trans (p3.trans hF)), e2 (p3.trans hF)]⟩
  | .srl a n, ds, env => by
    simp only [buildRaw]
    rcases h1 : buildRaw B ds a env with ⟨d1, x⟩
    obtain ⟨p1, e1⟩ := buildRaw_spec a ds env; rw [h1] at p1 e1
    obtain ⟨p3, e3⟩ := mkAtom_spec s0 hw d1 (.sh .srli x n)
    exact ⟨p1.trans p3, fun hF => by
      rw [e3 hF]; simp only [Atom.eval, Pat.eval, evalSh, e1 (p3.trans hF)]⟩

include hb in
theorem norm_zero : NormOK s0 F B rules 0 where
  hSrl ds x n := by simp only [nSrl]; exact mk_sem s0 hw ds _ rfl
  hSplit ds x n _ _ := by simp only [split]; exact mk_sem s0 hw ds _ rfl
  hAnd ds x m := by simp only [nAnd]; exact mk_sem s0 hw ds _ (ordered_evalN s0 .and rfl x m _)
  hOr ds x y := by simp only [nOr]; exact mk_sem s0 hw ds _ (ordered_evalN s0 .or rfl x y _)
  hOp ds op x y := by simp only [nOp]; exact mk_sem s0 hw ds _ (opAtom_eval s0 op x y _)
  hBound ds x hF := by simp only [bound]; exact linBound_spec _ _ (le_bndAt hb hF) x
  hApply ds head args r h := by simp [applyRules] at h
  hBuild ds p env := by simp only [build]; exact buildRaw_spec s0 hw p ds env
  hRop ds op x y := by simp only [nRop]; exact mk_sem s0 hw ds _ rfl

end

theorem tp1 : BitVec.twoPow 64 1 = (2 : Word) := by decide
theorem tp2 : BitVec.twoPow 64 2 = (4 : Word) := by decide
theorem tp3 : BitVec.twoPow 64 3 = (8 : Word) := by decide

section
variable (s0 : State) {F : Tab} {B : Inputs} {rules : List Rule} (hw : wfTabN F B = true)
  (hb : ∀ i, (vals s0 F i).toNat ≤ bndAt F i) (hr : ∀ r ∈ rules, r.Valid) {fu : Nat}
  (ih : NormOK s0 F B rules fu)
include hw ih

theorem build_step (p : Pat) (ds : DS) (env : List (Nat × L)) :
    Sem s0 F ds (build B rules (fu + 1) ds p env) (p.eval (envV (vals s0 F) env)) := by
  cases p with
  | var i => simp only [build]; exact Sem.same fun _ => rfl
  | num k => simp only [build]; exact Sem.same fun _ => by simp [Pat.eval]
  | add a b =>
    simp only [build]
    rcases h1 : build B rules fu ds a env with ⟨d1, x⟩
    rcases h2 : build B rules fu d1 b env with ⟨d2, y⟩
    obtain ⟨p1, e1⟩ := ih.hBuild ds a env; rw [h1] at p1 e1
    obtain ⟨p2, e2⟩ := ih.hBuild d1 b env; rw [h2] at p2 e2
    exact ⟨p1.trans p2, fun hF => by simp only [eval_add, Pat.eval, e1 (p2.trans hF), e2 hF]⟩
  | sub a b =>
    simp only [build]
    rcases h1 : build B rules fu ds a env with ⟨d1, x⟩
    rcases h2 : build B rules fu d1 b env with ⟨d2, y⟩
    obtain ⟨p1, e1⟩ := ih.hBuild ds a env; rw [h1] at p1 e1
    obtain ⟨p2, e2⟩ := ih.hBuild d1 b env; rw [h2] at p2 e2
    exact ⟨p1.trans p2, fun hF => by simp only [eval_sub, Pat.eval, e1 (p2.trans hF), e2 hF]⟩
  | scale k a =>
    simp only [build]
    rcases h1 : build B rules fu ds a env with ⟨d1, x⟩
    obtain ⟨p1, e1⟩ := ih.hBuild ds a env; rw [h1] at p1 e1
    exact ⟨p1, fun hF => by simp only [eval_scale, Pat.eval, e1 hF]⟩
  | op o a b =>
    simp only [build]
    rcases h1 : build B rules fu ds a env with ⟨d1, x⟩
    rcases h2 : build B rules fu d1 b env with ⟨d2, y⟩
    obtain ⟨p1, e1⟩ := ih.hBuild ds a env; rw [h1] at p1 e1
    obtain ⟨p2, e2⟩ := ih.hBuild d1 b env; rw [h2] at p2 e2
    obtain ⟨p3, e3⟩ := ih.hRop d2 o x y
    exact ⟨p1.trans (p2.trans p3), fun hF => by
      rw [e3 hF]; simp only [Pat.eval, e1 (p2.trans (p3.trans hF)), e2 (p3.trans hF)]⟩
  | srl a n =>
    simp only [build]
    rcases h1 : build B rules fu ds a env with ⟨d1, x⟩
    obtain ⟨p1, e1⟩ := ih.hBuild ds a env; rw [h1] at p1 e1
    obtain ⟨p3, e3⟩ := ih.hSrl d1 x n
    exact ⟨p1.trans p3, fun hF => by rw [e3 hF]; simp only [Pat.eval, e1 (p3.trans hF)]⟩

include hb hr in
theorem apply_step (ds : DS) (head : Pat) (args : List L) (r : DS × L)
    (h : applyRules B rules (fu + 1) ds head args = some r) : Sem s0 F ds r (headVal (vals s0 F) head args) := by
  simp only [applyRules] at h
  split at h
  · rename_i r' env hp
    cases h
    obtain ⟨p1, e1⟩ := ih.hBuild ds r'.rhs env
    exact ⟨p1, fun hF => by rw [e1 hF, pickRule_spec s0 hw hb (p1.trans hF) hr hp]⟩
  · cases h

theorem op_step (ds : DS) (op : ROp) (x y : L) :
    Sem s0 F ds (nOp B rules (fu + 1) ds op x y) (evalR op (x.eval (vals s0 F)) (y.eval (vals s0 F))) := by
  simp only [nOp]
  split
  · rename_i r hr'; exact ih.hApply ds _ _ r hr'
  · exact mk_sem s0 hw ds _ (opAtom_eval s0 op x y _)

include hb in
theorem rop_step (ds : DS) (op : ROp) (x y : L) :
    Sem s0 F ds (nRop B rules (fu + 1) ds op x y) (evalR op (x.eval (vals s0 F)) (y.eval (vals s0 F))) := by
  simp only [nRop]
  split
  · rename_i h; simp only [Bool.and_eq_true] at h
    exact Sem.same fun _ => by rw [eval_const, eval_isConst h.1, eval_isConst h.2]
  · split
    · exact Sem.same fun _ => by simp [evalR]
    · exact Sem.same fun _ => by simp [evalR]
    · exact Sem.same fun _ => by simp only [eval_add, eval_scale, evalR, shl_eq, tp1]
    · exact Sem.same fun _ => by simp only [eval_add, eval_scale, evalR, shl_eq, tp2]
    · exact Sem.same fun _ => by simp only [eval_add, eval_scale, evalR, shl_eq, tp3]
    · split
      · rename_i hy
        exact Sem.same fun _ => by rw [eval_scale, eval_isConst (v := vals s0 F) hy, BitVec.mul_comm]; rfl
      · split
        · rename_i _ hx
          exact Sem.same fun _ => by rw [eval_scale, eval_isConst (v := vals s0 F) hx]; rfl
        · exact ih.hOp ds .mul x y
    · obtain ⟨p, e⟩ := mkCarry_spec s0 hw hb ds y (x.sub y)
      exact ⟨p, fun hF => by rw [e hF, eval_sub]; simp only [evalR]; rw [Dag.carry_ult]⟩
    · split
      · exact ih.hAnd ds x y
      · split
        · obtain ⟨p, e⟩ := ih.hAnd ds y x
          exact ⟨p, fun hF => by rw [e hF]; exact BitVec.and_comm _ _⟩
        · exact ih.hOp ds .and x y
    · exact ih.hOr ds x y
    · split
      · rename_i hy
        obtain ⟨p, e⟩ := ih.hSrl ds x (y.c.toNat % 64)
        exact ⟨p, fun hF => by rw [e hF]; simp only [evalR, eval_isConst (v := vals s0 F) hy]⟩
      · exact ih.hOp ds .srl x y
    · exact ih.hOp ds _ x y

include hb in
theorem bound_step (ds : DS) (x : L) (hF : Prefix ds.tab F) :
    (x.eval (vals s0 F)).toNat ≤ bound B rules (fu + 1) ds x := by
  have lb := linBound_spec (vals s0 F) ds.tab (le_bndAt hb hF) x
  simp only [bound]
  split
  · rename_i y n _
    split
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
      obtain ⟨⟨h1, h2⟩, h3⟩ := hc
      obtain ⟨p, e⟩ := ih.hSrl ds y n
      have ex := e ((Prefix.of_size p h2).trans hF)
      rw [h1] at ex
      have hy := ih.hBound ds y hF
      refine Nat.le_min.2 ⟨lb, Nat.le_min.2 ⟨?_, ?_⟩⟩
      · rw [ex, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; exact Nat.div_le_div_right hy
      · rw [ex, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
        have := (y.eval (vals s0 F)).isLt
        have : (y.eval (vals s0 F)).toNat / 2 ^ n < 2 ^ (64 - n) :=
          Nat.div_lt_of_lt_mul (by rw [← Nat.pow_add, show n + (64 - n) = 64 by omega]; exact this)
        omega
    · exact lb
  · exact lb

theorem or_step (ds : DS) (x y : L) :
    Sem s0 F ds (nOr B rules (fu + 1) ds x y) (x.eval (vals s0 F) ||| y.eval (vals s0 F)) := by
  simp only [nOr]
  split
  · rename_i h; simp only [Bool.and_eq_true] at h
    exact Sem.same fun _ => by rw [eval_const, eval_isConst h.1, eval_isConst h.2]
  · split
    · rename_i h
      refine Sem.same fun hF => ?_
      rw [eval_add]
      simp only [Bool.or_eq_true] at h
      rcases h with h | h
      · exact (disjoint_spec h _ _ (ih.hBound ds x hF)).symm
      · rw [BitVec.or_comm, BitVec.add_comm]; exact (disjoint_spec h _ _ (ih.hBound ds y hF)).symm
    · exact ih.hOp ds .or x y

end

section
variable (s0 : State) {F : Tab} {B : Inputs} {rules : List Rule} (hw : wfTabN F B = true)
  (hb : ∀ i, (vals s0 F i).toNat ≤ bndAt F i) {fu : Nat} (ih : NormOK s0 F B rules fu)
include hw hb ih

theorem and_step (ds : DS) (x m : L) :
    Sem s0 F ds (nAnd B rules (fu + 1) ds x m) (x.eval (vals s0 F) &&& m.eval (vals s0 F)) := by
  simp only [nAnd]
  split
  · rename_i h; simp only [Bool.and_eq_true] at h
    exact Sem.same fun _ => by rw [eval_const, eval_isConst h.1, eval_isConst h.2]
  · split
    · exact ih.hOp ds .and x m
    · rename_i n hn
      have hmc : m.isConst = true ∧ lowMask m.c = some n := by
        by_cases hc : m.isConst = true
        · simp only [hc, ite_true] at hn; exact ⟨hc, hn⟩
        · simp only [hc] at hn; cases hn
      obtain ⟨_, hn64, hm1⟩ := lowMask_spec hmc.2
      have hmv : m.eval (vals s0 F) = BitVec.ofNat 64 (2 ^ n - 1) := by
        rw [eval_isConst hmc.1]; exact mask_eq hn64 hm1
      have hmc' : m.c = BitVec.ofNat 64 (2 ^ n - 1) := mask_eq hn64 hm1
      split
      · rename_i hbd
        refine Sem.same fun hF => ?_
        rw [hmv, and_low_id _ hn64]
        have := ih.hBound ds x hF; omega
      · split
        · rename_i x2 folded hu
          obtain ⟨p, e⟩ := ih.hAnd ds x2 m
          refine ⟨p, fun hF => ?_⟩
          rw [e hF, hmv, (unfoldLow_spec s0 hw hb (p.trans hF) hn64 hu).1, and_add_mul _ _ hn64]
        · split
          · generalize hst : List.foldl _ (ds, NoCompiler.Rel.Dag.Lin.const 0) x.t = st
            have key := fold_sem' s0 F
              (fun p : Nat × Word => (p.2 * vals s0 F p.1) &&& BitVec.ofNat 64 (2 ^ n - 1)) ?step hst
            case step =>
              intro acc b
              obtain ⟨p, e⟩ := ih.hAnd acc.1 ⟨0, [b]⟩ m
              exact ⟨p, fun hF => by simp only [eval_add, e hF, single_eval, hmv]⟩
            obtain ⟨p1, e1⟩ := key
            · obtain ⟨p2, e2⟩ := mkAtom_spec s0 hw st.1
                (ordered .and (List.foldl (fun acc c => acc.add (.const (c &&& m.c))) st.2 (cwords x)) m)
              refine ⟨p1.trans p2, fun hF => ?_⟩
              rw [e2 hF, ordered_evalN s0 .and rfl, fold_const, e1 (p2.trans hF), hmv, hmc']
              simp only [evalR, eval_const]
              rw [lin_wsum (vals s0 F) x, and_split _ hn64, List.map_append, wsum_append, List.map_map]
              simp [Function.comp_def]
          · exact ih.hOp ds .and x m

end


section
variable (s0 : State) {F : Tab} {B : Inputs} {rules : List Rule} (hw : wfTabN F B = true)
  (hb : ∀ i, (vals s0 F i).toNat ≤ bndAt F i) {fu : Nat} (ih : NormOK s0 F B rules fu)
include hw hb ih

theorem split_step (ds : DS) (x : L) (n : Nat) (hn0 : 0 < n) (hn : n < 64) :
    Sem s0 F ds (split B rules (fu + 1) ds x n) (x.eval (vals s0 F) >>> n) := by
  simp only [split]
  split
  · rename_i hc
    obtain ⟨_, _, hlen⟩ := hc
    generalize hst : List.foldl _ (ds, NoCompiler.Rel.Dag.Lin.const 0, NoCompiler.Rel.Dag.Lin.const 0) x.t = st
    have key := fold_sem2' s0 F (fun p : Nat × Word => (p.2 * vals s0 F p.1) >>> n)
      (fun p : Nat × Word => (p.2 * vals s0 F p.1) &&& BitVec.ofNat 64 (2 ^ n - 1)) ?step hst
    case step =>
      intro acc b
      obtain ⟨p, e⟩ := ih.hSrl acc.1 ⟨0, [b]⟩ n
      obtain ⟨p', e'⟩ := ih.hAnd (nSrl B rules fu acc.1 ⟨0, [b]⟩ n).1 ⟨0, [b]⟩
        (.const (BitVec.ofNat 64 (2 ^ n - 1)))
      rw [single_eval] at e e'
      rw [eval_const] at e'
      exact ⟨p.trans p', fun hF => by
        simp only [eval_add]; rw [e (p'.trans hF), e' hF]; exact ⟨rfl, rfl⟩⟩
    obtain ⟨p1, e1⟩ := key
    generalize hst2 : List.foldl _ st (cwords x) = st2
    obtain ⟨e20, e21, e22⟩ := fold_const2' (vals s0 F) (fun c : Word => c >>> n)
      (fun c : Word => c &&& BitVec.ofNat 64 (2 ^ n - 1)) (fun _ _ => rfl) hst2
    obtain ⟨p3, e3⟩ := ih.hSrl st2.1 st2.2.2 n
    obtain ⟨p4, e4⟩ := mkOvf_spec s0 hw hb (nSrl B rules fu st2.1 st2.2.2 n).1 x.t (cwords x)
    have p1' : Prefix ds.tab st2.1.tab := by rw [e20]; exact p1
    refine ⟨p1'.trans (p3.trans p4), fun hF => ?_⟩
    have hF4 : Prefix (mkOvf B (nSrl B rules fu st2.1 st2.2.2 n).1 x.t (cwords x)).1.tab F := hF
    have hF1 : Prefix st.1.tab F := by rw [← e20]; exact p3.trans (p4.trans hF4)
    simp only [eval_sub, eval_add, eval_scale]
    rw [e4 hF4, e3 (p4.trans hF4), e21, e22, (e1 hF1).1, (e1 hF1).2]
    have hlen' : (x.t.map (fun p : Nat × Word => p.2 * vals s0 F p.1) ++ cwords x).length * 2 ^ n < 2 ^ 64 := by
      simpa using hlen
    rw [lin_wsum (vals s0 F) x, col_split _ hn0 hn hlen']
    have hns : nsum (x.t.map (fun p : Nat × Word => p.2 * vals s0 F p.1) ++ cwords x) = sumN (vals s0 F) x.t + sumC (cwords x) := by
      simp [nsum, sumN, sumC, List.map_map, Function.comp_def]
    rw [hns]
    simp [ovfW, List.map_append, wsum_append, List.map_map, Function.comp_def, BitVec.add_assoc]
  · split
    · rename_i r hr'; exact ih.hApply ds _ _ r hr'
    · exact mk_sem s0 hw ds _ rfl

theorem srl_step (ds : DS) (x : L) (n : Nat) :
    Sem s0 F ds (nSrl B rules (fu + 1) ds x n) (x.eval (vals s0 F) >>> n) := by
  simp only [nSrl]
  split
  · rename_i h; exact Sem.same fun _ => by rw [eval_const, eval_isConst h]
  · split
    · rename_i h0; subst h0; exact Sem.same fun _ => by rw [BitVec.ushiftRight_zero]
    · rename_i h0
      split
      · rename_i h64; exact Sem.same fun _ => by rw [eval_const, srl_big _ h64]
      · rename_i h64
        split
        · rename_i hbd
          exact Sem.same fun hF => by
            rw [eval_const, srl_small _ (Nat.lt_of_le_of_lt (ih.hBound ds x hF) hbd)]
        · split
          · rename_i x2 folded hu
            split
            · rename_i hc
              generalize hst : List.foldl _ _ folded = st
              have key := fold_sem' s0 F (fun sc : L × Word => -(sc.2 * (sc.1.eval (vals s0 F) >>> n))) ?step hst
              case step =>
                intro acc b
                obtain ⟨p, e⟩ := ih.hSrl acc.1 b.1 n
                exact ⟨p, fun hF => by simp only [eval_sub, eval_scale, e hF, BitVec.sub_eq_add_neg]⟩
              obtain ⟨p1, e1⟩ := key
              obtain ⟨p0, e0⟩ := ih.hSrl ds x2 n
              refine ⟨p0.trans p1, fun hF => ?_⟩
              have hT : Prefix ds.tab F := p0.trans (p1.trans hF)
              rw [e1 hF]
              simp only
              rw [e0 (p1.trans hF)]
              obtain ⟨hx2, hK⟩ := unfoldLow_spec s0 hw hb hT (by omega) hu
              have lx := linBound_spec (vals s0 F) ds.tab (le_bndAt hb hT) x
              rw [wsum_map_neg, hx2, srl_add_twoPow _ _ (by omega) (by omega)]
              generalize x.eval (vals s0 F) >>> n = a
              generalize wsum _ = K
              bv_omega
            · exact ih.hSplit ds x n (by omega) (by omega)
          · exact ih.hSplit ds x n (by omega) (by omega)

end

/-- The normalizers are sound at every fuel. -/
theorem norm_ok (s0 : State) {F : Tab} {B : Inputs} {rules : List Rule} (hw : wfTabN F B = true)
    (hb : ∀ i, (vals s0 F i).toNat ≤ bndAt F i) (hr : ∀ r ∈ rules, r.Valid) :
    ∀ fu, NormOK s0 F B rules fu
  | 0 => norm_zero s0 rules hw hb
  | fu + 1 =>
    have ih := norm_ok s0 hw hb hr fu
    { hSrl := srl_step s0 hw hb ih
      hSplit := fun ds x n h0 h64 => split_step s0 hw hb ih ds x n h0 h64
      hAnd := and_step s0 hw hb ih
      hOr := or_step s0 hw ih
      hOp := op_step s0 hw ih
      hBound := bound_step s0 hw hb ih
      hApply := apply_step s0 hw hb hr ih
      hBuild := fun ds p env => build_step s0 hw ih p ds env
      hRop := rop_step s0 hw hb ih }



end NoCompiler.Rel.DagN
