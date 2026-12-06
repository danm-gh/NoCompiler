import NoCompiler.Rel.Symbolic.DagNMath
import NoCompiler.Rel.Symbolic.DagN

/-!
# Soundness of the normalizing shared-graph checker (`Rel/DagN.lean`)

Part 1: tables, linear forms as natural numbers, and the bounds: on an entry state where the
input words are within their bounds, every atom of a well-formed table is within its claimed
bound (`bounds_hold`).
-/
namespace NoCompiler.Rel.DagN
open NoCompiler NoCompiler.Rel
open NoCompiler.Rel.Dag (sumT insT Region DSide inRegion RegionsOk isRet regionOf eval_const eval_atom
  eval_add eval_scale eval_sub eval_isConst sumT_congr)

local notation "L" => NoCompiler.Rel.Dag.Lin

theorem Atom.eval_congr (s0 : State) {f g : Nat → Word} (a : Atom) (h : ∀ j ∈ a.refs, f j = g j) :
    a.eval s0 f = a.eval s0 g := by
  cases a with
  | entry r => rfl
  | init op a => simp only [Atom.eval]; rw [Dag.Lin.eval_congr _ h]
  | ovf es cs =>
    simp only [Atom.eval, ovfW, sumN]
    congr 3
    congr 1
    apply List.map_congr_left
    intro p hp
    rw [h p.1 (by simp only [Atom.refs, List.mem_map]; exact ⟨p, hp, rfl⟩)]
  | rop op x y | rwop op x y =>
    simp only [Atom.refs, List.mem_append] at h
    simp only [Atom.eval]
    rw [Dag.Lin.eval_congr _ (fun j hj => h j (.inl hj)), Dag.Lin.eval_congr _ (fun j hj => h j (.inr hj))]
  | uop op x | sh op x n | shw op x n => simp only [Atom.eval]; rw [Dag.Lin.eval_congr _ h]

/-! ## Tables -/

theorem refs_lt {T : Tab} {B : Inputs} (hw : wfTabN T B = true) {i : Nat} {e : Atom × Nat}
    (he : T[i]? = some e) : (∀ j ∈ e.1.refs, j < i) ∧ atomBound T B e.1 ≤ e.2 := by
  have hi : i < T.size := by
    rcases Nat.lt_or_ge i T.size with h | h
    · exact h
    · rw [Array.getElem?_eq_none h] at he; cases he
  have hall := List.all_eq_true.1 hw i (List.mem_range.2 hi)
  rw [he] at hall
  simp only [Option.map_some, Option.getD_some, Bool.and_eq_true, List.all_eq_true,
    decide_eq_true_eq] at hall
  exact hall

theorem vals_spec (s0 : State) {T : Tab} {B : Inputs} (hw : wfTabN T B = true) {i : Nat} {e : Atom × Nat}
    (he : T[i]? = some e) : vals s0 T i = e.1.eval s0 (vals s0 T) := by
  have hi : i < T.size := by
    rcases Nat.lt_or_ge i T.size with h | h
    · exact h
    · rw [Array.getElem?_eq_none h] at he; cases he
  have hTe : T[i] = e := by rw [Array.getElem?_eq_getElem hi] at he; exact Option.some.inj he
  rw [vals, dif_pos hi, hTe]
  apply Atom.eval_congr
  intro j hj
  rw [if_pos ((refs_lt hw he).1 j hj)]

theorem vals_ge (s0 : State) {T : Tab} {i : Nat} (h : T.size ≤ i) : vals s0 T i = 0 := by
  rw [vals, dif_neg (by omega)]

def Prefix (T T' : Tab) : Prop := ∀ (i : Nat) (e : Atom × Nat), T[i]? = some e → T'[i]? = some e

theorem Prefix.refl (T : Tab) : Prefix T T := fun _ _ h => h
theorem Prefix.trans {T T' T'' : Tab} (h : Prefix T T') (h' : Prefix T' T'') : Prefix T T'' :=
  fun i e he => h' i e (h i e he)

theorem intern_spec (B : Inputs) (ds : DS) (a : Atom) :
    Prefix ds.tab (intern B ds a).1.tab ∧ ((intern B ds a).1.tab[(intern B ds a).2]?.map (·.1)) = some a := by
  have push : ∀ b, Prefix ds.tab (ds.tab.push (a, b)) ∧ ((ds.tab.push (a, b))[ds.tab.size]?.map (·.1)) = some a := by
    intro b
    refine ⟨?_, by simp⟩
    intro i e he
    have hi : i < ds.tab.size := by
      rcases Nat.lt_or_ge i ds.tab.size with h | h
      · exact h
      · rw [Array.getElem?_eq_none h] at he; cases he
    rw [Array.getElem?_push, if_neg (by omega)]; exact he
  unfold intern
  split
  · split
    · rename_i h; exact ⟨Prefix.refl _, h⟩
    · exact push _
  · exact push _

/-! ## Bounds -/

theorem bndAt_prefix {T F : Tab} (h : Prefix T F) (i : Nat) :
    bndAt T i = bndAt F i ∨ bndAt T i = TOP := by
  unfold bndAt
  cases he : T[i]? with
  | none => exact .inr rfl
  | some e => rw [h i e he]; exact .inl rfl

theorem toNat_le_top (w : Word) : w.toNat ≤ TOP := by
  have := w.isLt; unfold TOP; omega

/-- The bound of a word against the claimed bounds of `F`, seen through a prefix. -/
theorem le_bndAt {T F : Tab} {V : Nat → Word} (hF : ∀ i, (V i).toNat ≤ bndAt F i)
    (h : Prefix T F) (i : Nat) : (V i).toNat ≤ bndAt T i := by
  rcases bndAt_prefix h i with e | e <;> rw [e]
  · exact hF i
  · exact toNat_le_top _

/-- Linear forms as natural numbers: the terms' words, and the constant. -/
theorem sumT_toNat (v : Nat → Word) : ∀ t : List (Nat × Word), (sumT v t).toNat = sumN v t % 2 ^ 64
  | [] => by simp [sumT, sumN]
  | p :: r => by
    simp only [sumT, BitVec.toNat_add, sumT_toNat v r, sumN, List.map_cons, List.sum_cons]
    omega

theorem cwords_sum (l : L) : sumC (cwords l) = l.c.toNat := by
  unfold cwords sumC; split
  · rename_i h; simp [h]
  · simp

theorem lin_toNat (v : Nat → Word) (l : L) : (l.eval v).toNat = (sumN v l.t + sumC (cwords l)) % 2 ^ 64 := by
  simp only [Dag.Lin.eval, BitVec.toNat_add, sumT_toNat, cwords_sum]
  omega

theorem mul_toNat_le (k w : Word) : (k * w).toNat ≤ k.toNat * w.toNat := by
  rw [BitVec.toNat_mul]; exact Nat.mod_le _ _

theorem sumN_le (v : Nat → Word) (T : Tab) (hb : ∀ i, (v i).toNat ≤ bndAt T i) :
    ∀ t : List (Nat × Word), sumN v t ≤ (t.map fun p => p.2.toNat * bndAt T p.1).sum
  | [] => by simp [sumN]
  | p :: r => by
    simp only [sumN, List.map_cons, List.sum_cons] at *
    have h1 := mul_toNat_le p.2 (v p.1)
    have h2 := Nat.mul_le_mul_left p.2.toNat (hb p.1)
    have h3 := sumN_le v T hb r
    simp only [sumN] at h3
    omega

theorem linBound_spec (v : Nat → Word) (T : Tab) (hb : ∀ i, (v i).toNat ≤ bndAt T i) (l : L) :
    (l.eval v).toNat ≤ linBound T l := by
  unfold linBound Dag.Lin.upperBound
  dsimp only
  split
  · rename_i hs
    rw [lin_toNat, cwords_sum]
    have := sumN_le v T hb l.t
    have := Nat.mod_le (sumN v l.t + l.c.toNat) (2 ^ 64)
    omega
  · exact toNat_le_top _

/-- The words of a multiset are within the overflow bound's terms. -/
theorem sumN_le_min (v : Nat → Word) (T : Tab) (hb : ∀ i, (v i).toNat ≤ bndAt T i) :
    ∀ t : List (Nat × Word), sumN v t ≤ (t.map fun p => min (p.2.toNat * bndAt T p.1) TOP).sum
  | [] => by simp [sumN]
  | p :: r => by
    simp only [sumN, List.map_cons, List.sum_cons] at *
    have h1 := mul_toNat_le p.2 (v p.1)
    have h2 := Nat.mul_le_mul_left p.2.toNat (hb p.1)
    have h4 := toNat_le_top (p.2 * v p.1)
    have h3 := sumN_le_min v T hb r
    simp only [sumN] at h3
    omega

theorem mulhUU_toNat (x y : Word) : (mulhUU x y).toNat = x.toNat * y.toNat / 2 ^ 64 := by
  have hx := x.isLt; have hy := y.isLt
  have hp : x.toNat * y.toNat < 2 ^ 128 := by
    calc x.toNat * y.toNat < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' hx hy
      _ = 2 ^ 128 := by rw [← Nat.pow_add]
  simp only [mulhUU, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_mul,
    Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt (show x.toNat < 2 ^ 128 by omega), Nat.mod_eq_of_lt (show y.toNat < 2 ^ 128 by omega),
    Nat.mod_eq_of_lt hp]
  apply Nat.mod_eq_of_lt
  apply Nat.div_lt_of_lt_mul
  rw [← Nat.pow_add]; exact hp

theorem entryAt_eval (s0 : State) {T F : Tab} {B : Inputs} (hw : wfTabN F B = true)
    (hT : Prefix T F) (i r : Nat) (h : entryAt T i = some r) :
    vals s0 F i = regN s0 r := by
  cases he : T[i]? with
  | none => simp [entryAt, he] at h
  | some p =>
    obtain ⟨atom, bound⟩ := p
    cases atom <;> simp [entryAt, he] at h
    subst r
    exact vals_spec s0 hw (hT _ _ he)

theorem baseOf_eval (s0 : State) {T : Tab} {B : Inputs} (hw : wfTabN T B = true)
    {a : L} {r : Nat} {k : Word} (h : baseOf T a = some (r, k)) :
    a.eval (vals s0 T) = regN s0 r + k :=
  Dag.baseOfWith_eval (entryAt_eval s0 hw (Prefix.refl T)) h

theorem inputBound_spec {B : Inputs} {s : State} (hB : InputsOk B s) (r : Nat) (k : Word) :
    (loadVal .ld s.mem (regN s r + k)).toNat ≤ inputBound B r k := by
  unfold inputBound
  cases hf : B.find? (fun e => e.1 == r && e.2.1 == k) with
  | none => exact toNat_le_top _
  | some e =>
    have hm := List.mem_of_find?_eq_some hf
    have hp := List.find?_some hf
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    obtain ⟨h1, h2⟩ := hp
    simp only [Option.map_some, Option.getD_some]
    have := hB e hm
    rw [h1, h2] at this
    exact this

/-- On an entry state whose input words are within their bounds, every atom of a well-formed
    table is within its claimed bound. -/
theorem bounds_hold (s0 : State) {T : Tab} {B : Inputs} (hw : wfTabN T B = true) (hB : InputsOk B s0) :
    ∀ i, (vals s0 T i).toNat ≤ bndAt T i := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
  cases he : T[i]? with
  | none =>
    have : T.size ≤ i := by
      rcases Nat.lt_or_ge i T.size with h | h
      · rw [Array.getElem?_eq_getElem h] at he; cases he
      · exact h
    rw [vals_ge s0 this]; simp
  | some e =>
    obtain ⟨hrefs, hab⟩ := refs_lt hw he
    have hbi : bndAt T i = e.2 := by simp [bndAt, he]
    rw [hbi, vals_spec s0 hw he]
    refine Nat.le_trans ?_ hab
    -- the operands' values are within their bounds
    have hv : ∀ j ∈ e.1.refs, (vals s0 T j).toNat ≤ bndAt T j := fun j hj => ih j (hrefs j hj)
    -- a valuation that agrees on the operands and is bounded everywhere
    let w : Nat → Word := fun j => if j ∈ e.1.refs then vals s0 T j else 0
    have hw' : ∀ j, (w j).toNat ≤ bndAt T j := by
      intro j; simp only [w]; split
      · exact hv j ‹_›
      · simp
    have hev : e.1.eval s0 (vals s0 T) = e.1.eval s0 w :=
      Atom.eval_congr s0 _ (fun j hj => by simp [w, hj])
    rw [hev]
    have lb := linBound_spec w T hw'
    rcases e with ⟨a, b⟩
    simp only at hev hv ⊢
    cases a with
    | init op x =>
      cases op <;> simp only [atomBound] <;> try exact toNat_le_top _
      split
      · rename_i r k hbase
        have hx : x.eval w = regN s0 r + k := by
          rw [← Dag.Lin.eval_congr (f := vals s0 T) x (fun j hj => by simp [w, Atom.refs, hj]),
            baseOf_eval s0 hw hbase]
        simp only [Atom.eval, hx]
        exact Nat.le_min.2 ⟨inputBound_spec hB r k, toNat_le_top _⟩
      · exact toNat_le_top _
    | ovf es cs =>
      simp only [atomBound, Atom.eval, ovfW, BitVec.toNat_ofNat]
      have := sumN_le_min w T hw' es
      refine Nat.le_trans (Nat.mod_le _ _) (Nat.div_le_div_right (by omega))
    | rop op x y =>
      cases op <;> simp only [atomBound] <;> try exact toNat_le_top _
      all_goals first
        | (simp only [Atom.eval, evalR]
           exact Nat.le_min.2 ⟨Nat.le_trans (mul_toNat_le _ _) (Nat.mul_le_mul (lb x) (lb y)), toNat_le_top _⟩)
        | (simp only [Atom.eval, evalR, mulhUU_toNat]
           exact Nat.div_le_div_right (Nat.mul_le_mul (lb x) (lb y)))
        | (simp only [Atom.eval, evalR, BitVec.toNat_and]
           exact Nat.le_min.2 ⟨Nat.le_trans Nat.and_le_left (lb x), Nat.le_trans Nat.and_le_right (lb y)⟩)
    | sh op x n =>
      cases op <;> simp only [atomBound] <;> try exact toNat_le_top _
      simp only [Atom.eval, evalSh, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      exact Nat.div_le_div_right (lb x)
    | _ => simp only [atomBound]; exact toNat_le_top _

/-! ## Part 2: building atoms, overflows and carries -/

theorem sumN_perm (v : Nat → Word) {a b : List (Nat × Word)} (h : a.Perm b) : sumN v a = sumN v b :=
  (h.map _).sum_nat

theorem sumC_perm {a b : List Word} (h : a.Perm b) : sumC a = sumC b := (h.map _).sum_nat

theorem sumN_append (v : Nat → Word) (a b : List (Nat × Word)) : sumN v (a ++ b) = sumN v a + sumN v b := by
  simp [sumN]

theorem sumC_append (a b : List Word) : sumC (a ++ b) = sumC a + sumC b := by
  simp [sumC]

/-- The carry of `q + d` as overflows of their words. -/
theorem carry_ovf (v : Nat → Word) (q d : L) :
    Dag.carryW (q.eval v) (d.eval v) =
      ovfW v (q.t ++ d.t) (cwords q ++ cwords d) - ovfW v q.t (cwords q) - ovfW v d.t (cwords d) := by
  simp only [ovfW, sumN_append, sumC_append]
  generalize hQ : sumN v q.t + sumC (cwords q) = Q
  generalize hD : sumN v d.t + sumC (cwords d) = D
  have hq : (q.eval v).toNat = Q % 2 ^ 64 := by rw [lin_toNat, hQ]
  have hd : (d.eval v).toNat = D % 2 ^ 64 := by rw [lin_toNat, hD]
  have e : sumN v q.t + sumN v d.t + (sumC (cwords q) + sumC (cwords d)) = Q + D := by omega
  rw [e, ← ofNat_sub_sub (carry_nat Q D).2, ← (carry_nat Q D).1]
  simp only [Dag.carryW, hq, hd, bool64]
  split
  · rename_i h; simp only [decide_eq_true_eq] at h
    rw [show (Q % 2 ^ 64 + D % 2 ^ 64) / 2 ^ 64 = 1 by
      have := Nat.mod_lt Q (Nat.two_pow_pos 64); have := Nat.mod_lt D (Nat.two_pow_pos 64); omega]; rfl
  · rename_i h; simp only [decide_eq_true_eq] at h
    rw [show (Q % 2 ^ 64 + D % 2 ^ 64) / 2 ^ 64 = 0 by omega]; rfl


section
variable (s0 : State) {F : Tab} {B : Inputs} (hw : wfTabN F B = true)
  (hb : ∀ i, (vals s0 F i).toNat ≤ bndAt F i)
include hw

theorem mkAtom_spec (ds : DS) (a : Atom) :
    Prefix ds.tab (mkAtom B ds a).1.tab ∧
      (Prefix (mkAtom B ds a).1.tab F → (mkAtom B ds a).2.eval (vals s0 F) = a.eval s0 (vals s0 F)) := by
  obtain ⟨hp, hi⟩ := intern_spec B ds a
  refine ⟨hp, fun hF => ?_⟩
  simp only [mkAtom, eval_atom]
  cases he : (intern B ds a).1.tab[(intern B ds a).2]? with
  | none => rw [he] at hi; cases hi
  | some e =>
    rw [he] at hi
    simp only [Option.map_some, Option.some.injEq] at hi
    rw [vals_spec s0 hw (hF _ _ he), hi]

include hb in
theorem mkOvf_spec (ds : DS) (es : List (Nat × Word)) (cs : List Word) :
    Prefix ds.tab (mkOvf B ds es cs).1.tab ∧
      (Prefix (mkOvf B ds es cs).1.tab F → (mkOvf B ds es cs).2.eval (vals s0 F) = ovfW (vals s0 F) es cs) := by
  unfold mkOvf
  split
  · rename_i hlt
    refine ⟨Prefix.refl _, fun hF => ?_⟩
    have := sumN_le_min (vals s0 F) ds.tab (le_bndAt hb hF) es
    simp only [eval_const, ovfW]
    rw [Nat.div_eq_of_lt (by omega)]; rfl
  · obtain ⟨hp, he⟩ := mkAtom_spec s0 hw ds (.ovf (sortEs es) (sortCs cs))
    refine ⟨hp, fun hF => ?_⟩
    rw [he hF]
    simp only [Atom.eval, ovfW, sortEs, sortCs]
    rw [sumN_perm (vals s0 F) (List.mergeSort_perm _ _), sumC_perm (List.mergeSort_perm _ _)]

include hb in
theorem mkCarry_spec (ds : DS) (q d : L) :
    Prefix ds.tab (mkCarry B ds q d).1.tab ∧
      (Prefix (mkCarry B ds q d).1.tab F →
        (mkCarry B ds q d).2.eval (vals s0 F) = Dag.carryW (q.eval (vals s0 F)) (d.eval (vals s0 F))) := by
  unfold mkCarry
  obtain ⟨h1, e1⟩ := mkOvf_spec s0 hw hb ds (q.t ++ d.t) (cwords q ++ cwords d)
  obtain ⟨h2, e2⟩ := mkOvf_spec s0 hw hb (mkOvf B ds (q.t ++ d.t) (cwords q ++ cwords d)).1 q.t (cwords q)
  obtain ⟨h3, e3⟩ := mkOvf_spec s0 hw hb
    (mkOvf B (mkOvf B ds (q.t ++ d.t) (cwords q ++ cwords d)).1 q.t (cwords q)).1 d.t (cwords d)
  refine ⟨h1.trans (h2.trans h3), fun hF => ?_⟩
  simp only [eval_sub]
  rw [e1 (h2.trans (h3.trans hF)), e2 (h3.trans hF), e3 hF, carry_ovf]

end

/-! ## Part 3: matching rules -/

theorem evalR_comm (op : ROp) (h : commutes op = true) (x y : Word) : evalR op y x = evalR op x y := by
  cases op <;> simp [commutes] at h <;> simp only [evalR] <;>
    first
    | exact BitVec.mul_comm _ _
    | exact BitVec.and_comm _ _
    | exact BitVec.or_comm _ _
    | exact BitVec.xor_comm _ _
    | (simp only [mulhUU]; rw [BitVec.mul_comm])

/-- The bindings `e'` extend `e`. -/
def Ext (e e' : List (Nat × L)) : Prop := ∀ i w, e.lookup i = some w → e'.lookup i = some w

theorem Ext.refl (e : List (Nat × L)) : Ext e e := fun _ _ h => h
theorem Ext.trans {a b c : List (Nat × L)} (h : Ext a b) (h' : Ext b c) : Ext a c := fun i w hw => h' i w (h i w hw)

theorem divide_spec {x y : L} {k : Word} (h : divide x k = some y) (v : Nat → Word) :
    x.eval v = k * y.eval v := by
  unfold divide at h
  split at h
  · exact absurd h (by simp)
  · split at h
    · rename_i he
      have hy : divCand x k = y := Option.some.inj h
      rw [hy] at he
      simp only [beq_iff_eq] at he; rw [← he, eval_scale]
    · exact absurd h (by simp)

/-- A binding environment's values. -/
def envV (V : Nat → Word) (e : List (Nat × L)) (i : Nat) : Word := ((e.lookup i).getD (.const 0)).eval V

section
variable (s0 : State) {F : Tab} {B : Inputs} (hw : wfTabN F B = true)
include hw

theorem single_spec {T : Tab} (hT : Prefix T F) {l : L} {a : Atom} (h : single T l = some a) :
    l.eval (vals s0 F) = a.eval s0 (vals s0 F) := by
  unfold single at h
  split at h
  · rename_i i k hc ht
    split at h
    · rename_i hk
      cases he : T[i]? with
      | none => rw [he] at h; cases h
      | some e =>
        rw [he] at h; simp only [Option.map_some, Option.some.injEq] at h
        simp only [beq_iff_eq] at hc
        simp only [Dag.Lin.eval, ht, hc, sumT, hk]
        rw [vals_spec s0 hw (hT _ _ he), h]
        simp [BitVec.zero_add, BitVec.one_mul]
    · cases h
  · cases h

theorem pmatch_spec {T : Tab} (hT : Prefix T F) :
    ∀ (p : Pat) (v : L) (env env' : List (Nat × L)), pmatch T p v env = some env' →
      Ext env env' ∧ ∀ e'', Ext env' e'' → p.eval (envV (vals s0 F) e'') = v.eval (vals s0 F)
  | .var i, v, env, env', h => by
    simp only [pmatch] at h
    split at h
    · rename_i w hw
      split at h
      · rename_i he; cases h; simp only [beq_iff_eq] at he; subst he
        exact ⟨Ext.refl _, fun e'' he'' => by simp [Pat.eval, envV, he'' i w hw]⟩
      · cases h
    · rename_i hn; cases h
      refine ⟨fun j w hw => ?_, fun e'' he'' => by simp [Pat.eval, envV, he'' i v (by simp)]⟩
      by_cases hj : j = i
      · subst hj; rw [hn] at hw; cases hw
      · simp [List.lookup, beq_false_of_ne hj, hw]
  | .num k, v, env, env', h => by
    simp only [pmatch] at h
    split at h
    · rename_i hc; cases h
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      exact ⟨Ext.refl _, fun _ _ => by simp [Pat.eval, eval_isConst hc.1, hc.2]⟩
    · cases h
  | .scale k p, v, env, env', h => by
    simp only [pmatch] at h
    split at h
    · rename_i y hy
      obtain ⟨he, hv⟩ := pmatch_spec hT p y env env' h
      exact ⟨he, fun e'' h'' => by simp only [Pat.eval]; rw [hv e'' h'', divide_spec hy]⟩
    · cases h
  | .op o a b, v, env, env', h => by
    simp only [pmatch] at h
    split at h
    · rename_i o' x y hs
      have hv := single_spec s0 hw hT hs
      simp only [Atom.eval] at hv
      split at h
      · rename_i ho; subst ho
        split at h
        · rename_i e he
          cases h
          cases h1 : pmatch T a x env with
          | none => rw [h1] at he; cases he
          | some e1 =>
            rw [h1] at he; simp only [bind, Option.bind] at he
            obtain ⟨x1, y1⟩ := pmatch_spec hT a x env e1 h1
            obtain ⟨x2, y2⟩ := pmatch_spec hT b y e1 _ he
            exact ⟨x1.trans x2, fun e'' h'' => by
              simp only [Pat.eval]; rw [y1 e'' (x2.trans h''), y2 e'' h'', hv]⟩
        · split at h
          · rename_i hc
            cases h1 : pmatch T a y env with
            | none => rw [h1] at h; cases h
            | some e1 =>
              rw [h1] at h; simp only [bind, Option.bind] at h
              obtain ⟨x1, y1⟩ := pmatch_spec hT a y env e1 h1
              obtain ⟨x2, y2⟩ := pmatch_spec hT b x e1 _ h
              exact ⟨x1.trans x2, fun e'' h'' => by
                simp only [Pat.eval]; rw [y1 e'' (x2.trans h''), y2 e'' h'', hv, evalR_comm _ hc]⟩
          · cases h
      · cases h
    · cases h
  | .srl p n, v, env, env', h => by
    simp only [pmatch] at h
    split at h
    · rename_i x n' hs
      have hv := single_spec s0 hw hT hs
      split at h
      · rename_i hn; subst hn
        obtain ⟨he, hp⟩ := pmatch_spec hT p x env env' h
        exact ⟨he, fun e'' h'' => by simp only [Pat.eval]; rw [hp e'' h'', hv]; rfl⟩
      · cases h
    · cases h
  | .add _ _, _, _, _, h => by simp [pmatch] at h
  | .sub _ _, _, _, _, h => by simp [pmatch] at h

/-- What the operation a rule is matched against computes. -/
def headVal (V : Nat → Word) : Pat → List L → Word
  | .op o _ _, [x, y] => evalR o (x.eval V) (y.eval V)
  | .srl _ n, [x] => x.eval V >>> n
  | _, _ => 0

theorem matchHead_spec {T : Tab} (hT : Prefix T F) {lhs head : Pat} {args : List L} {env : List (Nat × L)}
    (h : matchHead T lhs head args = some env) :
    lhs.eval (envV (vals s0 F) env) = headVal (vals s0 F) head args := by
  unfold matchHead at h
  split at h
  · rename_i o a b o' _ _ x y
    split at h
    · rename_i ho; subst ho
      simp only [headVal]
      split at h
      · rename_i e he
        cases h
        cases h1 : pmatch T a x [] with
        | none => rw [h1] at he; cases he
        | some e1 =>
          rw [h1] at he; simp only [bind, Option.bind] at he
          obtain ⟨_, y1⟩ := pmatch_spec s0 hw hT a x [] e1 h1
          obtain ⟨x2, y2⟩ := pmatch_spec s0 hw hT b y e1 _ he
          simp only [Pat.eval]; rw [y1 _ x2, y2 _ (Ext.refl _)]
      · split at h
        · rename_i hc
          cases h1 : pmatch T a y [] with
          | none => rw [h1] at h; cases h
          | some e1 =>
            rw [h1] at h; simp only [bind, Option.bind] at h
            obtain ⟨_, y1⟩ := pmatch_spec s0 hw hT a y [] e1 h1
            obtain ⟨x2, y2⟩ := pmatch_spec s0 hw hT b x e1 _ h
            simp only [Pat.eval]; rw [y1 _ x2, y2 _ (Ext.refl _), evalR_comm _ hc]
        · cases h
    · cases h
  · rename_i a n _ n' x
    split at h
    · rename_i hn; subst hn
      obtain ⟨_, y1⟩ := pmatch_spec s0 hw hT a x [] env h
      simp only [Pat.eval, headVal]; rw [y1 _ (Ext.refl _)]
    · cases h
  · cases h

/-- A rule that applies rewrites to its right side's value. -/
theorem pickRule_spec (hb : ∀ i, (vals s0 F i).toNat ≤ bndAt F i) {T : Tab} (hT : Prefix T F)
    {rules : List Rule} (hr : ∀ r ∈ rules, r.Valid) {head : Pat} {args : List L} {r : Rule}
    {env : List (Nat × L)} (h : pickRule T rules head args = some (r, env)) :
    r.rhs.eval (envV (vals s0 F) env) = headVal (vals s0 F) head args := by
  unfold pickRule at h
  obtain ⟨r', hr', hs⟩ := List.exists_of_findSome?_eq_some h
  split at hs
  · rename_i env' hm
    split at hs
    · rename_i hh
      cases hs
      rw [← hr r hr' _ (fun hy hy' => ?_), matchHead_spec s0 hw hT hm]
      have := List.all_eq_true.1 hh hy hy'
      split at this
      · rename_i v hv
        simp only [decide_eq_true_eq] at this
        simp only [envV, hv, Option.getD_some]
        exact Nat.lt_of_le_of_lt (linBound_spec _ T (le_bndAt hb hT) v) this
      · cases this
    · cases hs
  · cases hs

end

end NoCompiler.Rel.DagN
