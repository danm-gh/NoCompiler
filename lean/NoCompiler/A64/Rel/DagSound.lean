import NoCompiler.A64.Rel.Dag
import NoCompiler.Rel.DagSound
import NoCompiler.Rel.DagNSound

/-!
# Soundness of the AArch64 shared-graph checker (`dagA_sound`)

Values are taken in the final table `F` of the run, `V = avals e m F` (`e`, `m`: the entry
registers and memory). Each table built during the run is a prefix of `F`, so an atom looked up
at index `i` is `F[i]`, and its value is its operation on its operands' values (`avals_spec`,
given that `F` refers backwards, `wfTab`). The bounds the run used are a prefix of the final
ones, which `wfTab` re-checks; they bound the values (`bnd_sound`).

A side here *agrees* with a side of the general checker (`Agree`): every register's linear
form has the value of that side's term, the carry is that side's carry flag, and the memory is
that side's memory term. The general checker's symbolic step is sound (`sym_sound`); each
instruction here produces a side that agrees with the one the symbolic step produces
(`dStep_agree`), so the machine state after the instruction is represented as well.
-/
namespace NoCompiler.A64.Rel.Dag
open NoCompiler NoCompiler.Rel Arm64
open NoCompiler.Rel.Dag (Lin insT sumT carryW wrOf memOf eval_const eval_atom eval_add eval_scale
  eval_sub eval_isConst Lin.eval_congr carry_ult carryW_comm)

/-! ## Atoms and tables -/

theorem Atom.aeval_congr (e : Nat → Word) (m : Mem) {f g : Nat → Word} (a : Atom)
    (h : ∀ j ∈ a.refs, f j = g j) : aeval e m f a = aeval e m g a := by
  cases a with
  | ovf is =>
    simp only [Atom.refs] at h
    have : natSum f is = natSum g is := by
      induction is with
      | nil => rfl
      | cons i r ih =>
        simp only [natSum]
        rw [h i (by simp), ih (fun j hj => h j (by simp [hj]))]
    simp only [aeval, this]
  | _ =>
    simp only [Atom.refs, List.mem_append] at h
    try simp only [aeval]
    all_goals first
    | rfl
    | (rw [Lin.eval_congr _ h])
    | (rw [Lin.eval_congr _ (fun j hj => h j (.inl hj))]
       try rw [Lin.eval_congr _ (fun j hj => h j (.inr hj))])

theorem wfTab_refs {T : Array Atom} {B : Array Nat} (hw : wfTab T B = true) {i : Nat} {a : Atom}
    (ha : T[i]? = some a) : (∀ j ∈ a.refs, j < i) ∧ B[i]? = some (atomUb B a) := by
  simp only [wfTab, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hw
  have hi : i < T.size := by
    rcases Nat.lt_or_ge i T.size with h | h
    · exact h
    · rw [Array.getElem?_eq_none h] at ha; cases ha
  have hall := hw.2 i hi
  rw [ha] at hall
  simp only [Option.map_some, Option.getD_some, Bool.and_eq_true, List.all_eq_true,
    decide_eq_true_eq, beq_iff_eq] at hall
  exact ⟨hall.1, hall.2⟩

theorem avals_spec (e : Nat → Word) (m : Mem) {T : Array Atom} {B : Array Nat} (hw : wfTab T B = true)
    {i : Nat} {a : Atom} (ha : T[i]? = some a) : avals e m T i = aeval e m (avals e m T) a := by
  have hi : i < T.size := by
    rcases Nat.lt_or_ge i T.size with h | h
    · exact h
    · rw [Array.getElem?_eq_none h] at ha; cases ha
  have hTa : T[i] = a := by rw [Array.getElem?_eq_getElem hi] at ha; exact Option.some.inj ha
  rw [avals, dif_pos hi, hTa]
  apply Atom.aeval_congr
  intro j hj
  rw [if_pos ((wfTab_refs hw ha).1 j hj)]

/-- `T` is a prefix of `T'`. -/
def Prefix {α : Type} (T T' : Array α) : Prop := ∀ (i : Nat) (a : α), T[i]? = some a → T'[i]? = some a

theorem Prefix.refl {α : Type} (T : Array α) : Prefix T T := by intro _ _ h; exact h
theorem Prefix.trans {α : Type} {T T' T'' : Array α} (h : Prefix T T') (h' : Prefix T' T'') :
    Prefix T T'' := by
  intro i a ha; exact h' i a (h i a ha)
theorem Prefix.push {α : Type} (T : Array α) (a : α) : Prefix T (T.push a) := by
  intro i b hb
  have hi : i < T.size := by
    rcases Nat.lt_or_ge i T.size with h | h
    · exact h
    · rw [Array.getElem?_eq_none h] at hb; cases hb
  rw [Array.getElem?_push, if_neg (by omega)]; exact hb

/-- The table and the bounds grow by appending. -/
def DSle (ds ds' : DS) : Prop := Prefix ds.tab ds'.tab ∧ Prefix ds.bnd ds'.bnd

theorem DSle.refl (ds : DS) : DSle ds ds := ⟨Prefix.refl _, Prefix.refl _⟩
theorem DSle.trans {a b c : DS} (h : DSle a b) (h' : DSle b c) : DSle a c :=
  ⟨h.1.trans h'.1, h.2.trans h'.2⟩

theorem DSle.push (ds : DS) (a : Atom) : DSle ds (ds.push a) :=
  ⟨Prefix.push _ _, Prefix.push _ _⟩

theorem push_tab (ds : DS) (a : Atom) : (ds.push a).tab[ds.tab.size]? = some a := by
  simp [DS.push]

theorem intern_spec (ds : DS) (a : Atom) :
    DSle ds (intern ds a).1 ∧ (intern ds a).1.tab[(intern ds a).2]? = some a := by
  unfold intern
  split
  · split
    · rename_i h; exact ⟨DSle.refl _, h⟩
    · exact ⟨⟨Prefix.push _ _, Prefix.push _ _⟩, by simp [DS.push]⟩
  · split
    · split
      · split
        · rename_i h; exact ⟨⟨Prefix.refl _, Prefix.refl _⟩, h⟩
        · exact ⟨⟨Prefix.push _ _, Prefix.push _ _⟩, by simp [DS.push]⟩
      · exact ⟨⟨Prefix.push _ _, Prefix.push _ _⟩, by simp [DS.push]⟩
    · exact ⟨DSle.push _ _, push_tab _ _⟩

/-! ## Bounds -/

/-- `B` bounds the values `v` (`top` where it has no entry). -/
def BndOn (v : Nat → Word) (B : Array Nat) (is : List Nat) : Prop :=
  ∀ j ∈ is, (v j).toNat ≤ B.getD j top

def BndSound (v : Nat → Word) (B : Array Nat) : Prop := ∀ j, (v j).toNat ≤ B.getD j top

theorem toNat_le_top (x : Word) : x.toNat ≤ top := by have := x.isLt; simp only [top]; omega

theorem BndSound.prefix {v : Nat → Word} {B B' : Array Nat} (h : BndSound v B') (hp : Prefix B B') :
    BndSound v B := by
  intro j
  cases hj : B[j]? with
  | none =>
    have : B.getD j top = top := by simp [Array.getD_eq_getD_getElem?, hj]
    rw [this]; exact toNat_le_top _
  | some n =>
    have h1 := hp j n hj
    have e1 : B.getD j top = n := by simp [Array.getD_eq_getD_getElem?, hj]
    have e2 : B'.getD j top = n := by simp [Array.getD_eq_getD_getElem?, h1]
    rw [e1]; have := h j; rwa [e2] at this

/-- The natural sum `Σ kᵢ·bᵢ` of a term list under bounds. -/
theorem sumT_toNat_le (v : Nat → Word) (B : Array Nat) :
    ∀ (l : List (Nat × Word)), (∀ p ∈ l, (v p.1).toNat ≤ B.getD p.1 top) →
      (sumT v l).toNat ≤ (l.map fun p => p.2.toNat * B.getD p.1 top).sum ∨
        2 ^ 64 ≤ (l.map fun p => p.2.toNat * B.getD p.1 top).sum := by
  intro l hl
  -- the exact natural sum is at most the bounded one; when that does not wrap, neither does
  -- the word sum
  have key : ∀ l : List (Nat × Word), (∀ p ∈ l, (v p.1).toNat ≤ B.getD p.1 top) →
      (l.map fun p => p.2.toNat * (v p.1).toNat).sum ≤ (l.map fun p => p.2.toNat * B.getD p.1 top).sum ∧
      (sumT v l).toNat = (l.map fun p => p.2.toNat * (v p.1).toNat).sum % 2 ^ 64 := by
    intro l hl
    induction l with
    | nil => simp [sumT]
    | cons p r ih =>
      obtain ⟨h1, h2⟩ := ih (fun q hq => hl q (by simp [hq]))
      have hp := hl p (by simp)
      refine ⟨?_, ?_⟩
      · simp only [List.map_cons, List.sum_cons]
        have := Nat.mul_le_mul_left p.2.toNat hp
        omega
      · simp only [sumT, List.map_cons, List.sum_cons, BitVec.toNat_add, BitVec.toNat_mul, h2]
        simp [Nat.add_mod, Nat.mul_mod]
  obtain ⟨h1, h2⟩ := key l hl
  by_cases hs : (l.map fun p => p.2.toNat * B.getD p.1 top).sum < 2 ^ 64
  · left; rw [h2, Nat.mod_eq_of_lt (by omega)]; exact h1
  · right; omega

theorem linUb_sound {v : Nat → Word} {B : Array Nat} (x : Lin) (h : BndOn v B x.refs) :
    (x.eval v).toNat ≤ linUb B x := by
  unfold linUb
  simp only
  split
  · rename_i hs
    have hl : ∀ p ∈ x.t, (v p.1).toNat ≤ B.getD p.1 top := fun p hp =>
      h p.1 (by simp only [Lin.refs]; exact List.mem_map_of_mem hp)
    rcases sumT_toNat_le v B x.t hl with h1 | h1
    · simp only [Lin.eval, BitVec.toNat_add]
      have := x.c.isLt
      calc (x.c.toNat + (sumT v x.t).toNat) % 2 ^ 64 ≤ x.c.toNat + (sumT v x.t).toNat := Nat.mod_le _ _
        _ ≤ _ := by omega
    · omega
  · exact toNat_le_top _

/-- `keeps m u`: `x & m = x` for `x ≤ u`. -/
theorem keeps_sound {m : Word} {u : Nat} (h : keeps m u = true) {x : Word} (hx : x.toNat ≤ u) :
    x &&& m = x := by
  simp only [keeps, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨hu, hm⟩ := h
  have hk : x.toNat < 2 ^ (Nat.log2 u + 1) := Nat.lt_of_le_of_lt hx Nat.lt_log2_self
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  generalize Nat.log2 u + 1 = k at hk hm
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and]
  by_cases hi : i < k
  · have : m.toNat.testBit i = true := by
      have := congrArg (fun z => z.testBit i) hm
      simp only [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one] at this
      simpa [hi] using this
    simp [this]
  · have : x.toNat.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hk (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [this]

theorem mulhUU_toNat' (x y : Word) : (mulhUU x y).toNat = x.toNat * y.toNat / 2 ^ 64 :=
  NoCompiler.Rel.DagN.mulhUU_toNat x y

theorem natSum_le (v : Nat → Word) (B : Array Nat) :
    ∀ is : List Nat, BndOn v B is → natSum v is ≤ (is.map fun i => B.getD i top).sum
  | [], _ => by simp [natSum]
  | i :: r, h => by
    simp only [natSum, List.map_cons, List.sum_cons]
    have := h i (by simp)
    have := natSum_le v B r (fun j hj => h j (by simp [hj]))
    omega

theorem atomUb_sound (e : Nat → Word) (m : Mem) {v : Nat → Word} {B : Array Nat} (a : Atom)
    (h : BndOn v B a.refs) : (aeval e m v a).toNat ≤ atomUb B a := by
  have hl : ∀ x : Lin, (∀ j ∈ x.refs, j ∈ a.refs) → (x.eval v).toNat ≤ linUb B x :=
    fun x hx => linUb_sound x (fun j hj => h j (hx j hj))
  cases a with
  | carry x y =>
    simp only [aeval, atomUb, carryW, bool64]; split <;> simp
  | init op a =>
    cases op <;> simp only [atomUb] <;> try exact toNat_le_top _
    simp only [aeval, loadVal, read8, BitVec.toNat_ofNat]
    have := NoCompiler.Rel.Gen.readLE_lt' m 1 (a.eval v)
    omega
  | ovf is =>
    simp only [aeval, atomUb, BitVec.toNat_ofNat]
    have := natSum_le v B is h
    calc natSum v is / 2 ^ 64 % 2 ^ 64 ≤ natSum v is / 2 ^ 64 := Nat.mod_le _ _
      _ ≤ _ := Nat.div_le_div_right this
  | rop op x y =>
    have hx := hl x (fun j hj => by simp [Atom.refs, hj])
    have hy := hl y (fun j hj => by simp [Atom.refs, hj])
    cases op
    case mul =>
      simp only [atomUb, aeval, evalR, BitVec.toNat_mul]
      split
      · calc (x.eval v).toNat * (y.eval v).toNat % 2 ^ 64 ≤ (x.eval v).toNat * (y.eval v).toNat :=
              Nat.mod_le _ _
          _ ≤ _ := Nat.mul_le_mul hx hy
      · have := Nat.mod_lt ((x.eval v).toNat * (y.eval v).toNat) (show 2 ^ 64 > 0 by decide)
        simp only [top]; omega
    case mulhu =>
      simp only [atomUb, aeval, evalR, mulhUU_toNat']
      apply Nat.le_min.2
      refine ⟨?_, Nat.div_le_div_right (Nat.mul_le_mul hx hy)⟩
      have := (mulhUU (x.eval v) (y.eval v)).isLt
      rw [mulhUU_toNat'] at this; simp only [top]; omega
    case and =>
      simp only [atomUb, aeval, evalR, BitVec.toNat_and]
      exact Nat.le_min.2 ⟨Nat.le_trans Nat.and_le_left hx, Nat.le_trans Nat.and_le_right hy⟩
    all_goals (simp only [atomUb]; exact toNat_le_top _)
  | sh op x n =>
    have hx := hl x (fun j hj => by simp [Atom.refs, hj])
    cases op <;> simp only [atomUb] <;> try exact toNat_le_top _
    simp only [aeval, evalSh, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    exact Nat.div_le_div_right hx
  | _ => exact toNat_le_top _

theorem bnd_sound (e : Nat → Word) (m : Mem) {F : Array Atom} {B : Array Nat} (hw : wfTab F B = true) :
    BndSound (avals e m F) B := by
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
    cases hj : F[j]? with
    | none =>
      have : avals e m F j = 0 := by
        rw [avals, dif_neg (by intro h; rw [Array.getElem?_eq_getElem h] at hj; cases hj)]
      rw [this]; simp
    | some a =>
      obtain ⟨hr, hb⟩ := wfTab_refs hw hj
      rw [avals_spec e m hw hj]
      have hB : B.getD j top = atomUb B a := by simp [Array.getD_eq_getD_getElem?, hb]
      rw [hB]
      exact atomUb_sound e m a (fun i hi => ih i (hr i hi))

/-! ## The values of the operations -/

theorem minus_one' : (-1 : Word) = BitVec.allOnes 64 := by decide

theorem xor_m1'' (x : Word) : x ^^^ (-1) = -1 - x := by
  rw [minus_one', BitVec.xor_allOnes]; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_not, BitVec.toNat_sub]; simp; omega

theorem evalR_comm' (op : ROp) (h : commutes op = true) (x y : Word) : evalR op y x = evalR op x y := by
  cases op <;> simp [commutes] at h <;> simp only [evalR] <;>
    first
    | exact BitVec.mul_comm _ _
    | exact BitVec.and_comm _ _
    | exact BitVec.or_comm _ _
    | exact BitVec.xor_comm _ _
    | (simp only [mulhUU]; rw [BitVec.mul_comm])
    | (simp only [mulhSS]; rw [BitVec.mul_comm])

theorem ordered_eval (e : Nat → Word) (m : Mem) (op : ROp) (h : commutes op = true) (x y : Lin)
    (v : Nat → Word) : aeval e m v (ordered op x y) = evalR op (x.eval v) (y.eval v) := by
  unfold ordered; split <;> simp only [aeval]; exact evalR_comm' op h _ _

/-- `ds'` is within the final table and bounds. -/
def Within (ds : DS) (F : Array Atom) (B : Array Nat) : Prop := Prefix ds.tab F ∧ Prefix ds.bnd B

theorem Within.of_le {ds ds' : DS} {F : Array Atom} {B : Array Nat} (h : DSle ds ds')
    (h' : Within ds' F B) : Within ds F B := ⟨h.1.trans h'.1, h.2.trans h'.2⟩

theorem natSum_insSort (v : Nat → Word) (i : Nat) :
    ∀ l, natSum v (insSort i l) = (v i).toNat + natSum v l
  | [] => by simp [insSort, natSum]
  | j :: r => by
    unfold insSort
    split
    · simp [natSum]
    · simp only [natSum]; rw [natSum_insSort v i r]; omega

theorem natSum_sort (v : Nat → Word) : ∀ l : List Nat, natSum v (l.foldr insSort []) = natSum v l
  | [] => rfl
  | i :: r => by simp only [List.foldr_cons, natSum_insSort, natSum, natSum_sort v r]

theorem natSum_append (v : Nat → Word) : ∀ l l' : List Nat, natSum v (l ++ l') = natSum v l + natSum v l'
  | [], _ => by simp [natSum]
  | i :: r, l' => by simp only [List.cons_append, natSum, natSum_append v r l']; omega

theorem unitSum_eval {x : Lin} {is : List Nat} (h : unitSum x = some is) (v : Nat → Word) :
    (x.eval v).toNat = natSum v is % 2 ^ 64 := by
  unfold unitSum at h
  split at h
  · rename_i hc
    cases h
    obtain ⟨h0, hall⟩ := hc
    simp only [Lin.eval, h0, BitVec.zero_add, Lin.refs]
    have : ∀ t : List (Nat × Word), (t.all fun p => p.2 == 1) = true →
        (sumT v t).toNat = natSum v (t.map (·.1)) % 2 ^ 64 := by
      intro t ht
      induction t with
      | nil => simp [sumT, natSum]
      | cons p r ih =>
        simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at ht
        obtain ⟨hp, hr⟩ := ht
        have h1 : (1 : Word) * v p.1 = v p.1 := BitVec.one_mul _
        simp only [sumT, List.map_cons, natSum, BitVec.toNat_add, hp, h1, ih hr]
        omega
    have := this x.t (by simpa using hall)
    simpa using this
  · cases h

theorem natSum_one (v : Nat → Word) (i : Nat) : natSum v [i] / 2 ^ 64 = 0 := by
  simp only [natSum, Nat.add_zero]; exact Nat.div_eq_of_lt (v i).isLt

/-- The carry of two sums is the difference of their overflows. -/
theorem carry_ovf (a b : Nat) :
    carryW (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) =
      BitVec.ofNat 64 ((a + b) / 2 ^ 64) - BitVec.ofNat 64 (a / 2 ^ 64) - BitVec.ofNat 64 (b / 2 ^ 64) := by
  have key : (a + b) / 2 ^ 64 = a / 2 ^ 64 + b / 2 ^ 64 + (a % 2 ^ 64 + b % 2 ^ 64) / 2 ^ 64 := by omega
  rw [key, BitVec.ofNat_add, BitVec.ofNat_add]
  have hc : carryW (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) =
      BitVec.ofNat 64 ((a % 2 ^ 64 + b % 2 ^ 64) / 2 ^ 64) := by
    unfold carryW bool64
    simp only [BitVec.toNat_ofNat]
    by_cases h2 : 2 ^ 64 ≤ a % 2 ^ 64 + b % 2 ^ 64
    · rw [if_pos (by simpa using h2), show (a % 2 ^ 64 + b % 2 ^ 64) / 2 ^ 64 = 1 by omega]; rfl
    · rw [if_neg (by simpa using h2), show (a % 2 ^ 64 + b % 2 ^ 64) / 2 ^ 64 = 0 by omega]; rfl
  rw [hc]
  generalize BitVec.ofNat 64 (a / 2 ^ 64) = A
  generalize BitVec.ofNat 64 (b / 2 ^ 64) = B'
  generalize BitVec.ofNat 64 ((a % 2 ^ 64 + b % 2 ^ 64) / 2 ^ 64) = C
  bv_omega

theorem const_eq {x : Lin} {k : Word} (h : (x == Lin.const k) = true) (v : Nat → Word) : x.eval v = k := by
  have := beq_iff_eq.1 h; subst this; simp

section
variable (e : Nat → Word) (m : Mem) {F : Array Atom} {B : Array Nat} (hw : wfTab F B = true)
include hw

theorem mkAtom_spec (ds : DS) (a : Atom) :
    DSle ds (mkAtom ds a).1 ∧
      (Within (mkAtom ds a).1 F B → (mkAtom ds a).2.eval (avals e m F) = aeval e m (avals e m F) a) := by
  obtain ⟨hp, hi⟩ := intern_spec ds a
  refine ⟨hp, fun hF => ?_⟩
  simp only [mkAtom, eval_atom]
  exact avals_spec e m hw (hF.1 _ _ hi)

theorem dRop_spec (ds : DS) (op : ROp) (x y : Lin) :
    DSle ds (dRop ds op x y).1 ∧
      (Within (dRop ds op x y).1 F B →
        (dRop ds op x y).2.eval (avals e m F) = evalR op (x.eval (avals e m F)) (y.eval (avals e m F))) := by
  have hm := fun a => mkAtom_spec e m hw ds a
  unfold dRop
  split
  · rename_i h
    simp only [Bool.and_eq_true] at h
    refine ⟨DSle.refl _, fun _ => ?_⟩
    simp [eval_isConst h.1, eval_isConst h.2]
  · split
    · exact ⟨DSle.refl _, fun _ => by simp [evalR]⟩
    · exact ⟨DSle.refl _, fun _ => by simp [evalR]⟩
    · split
      · rename_i hy
        exact ⟨DSle.refl _, fun _ => by simp [evalR, eval_isConst hy, BitVec.mul_comm]⟩
      · split
        · rename_i _ hx
          exact ⟨DSle.refl _, fun _ => by simp [evalR, eval_isConst hx]⟩
        · obtain ⟨hp, he⟩ := hm (ordered .mul x y)
          exact ⟨hp, fun hF => by rw [he hF, ordered_eval e m .mul rfl]⟩
    · -- and
      split
      · rename_i h
        exact ⟨DSle.refl _, fun _ => by
          simp only [evalR, const_eq h]; rw [minus_one', BitVec.and_allOnes]⟩
      · split
        · rename_i _ h
          exact ⟨DSle.refl _, fun _ => by
            simp only [evalR, const_eq h]; rw [minus_one', BitVec.allOnes_and]⟩
        · split
          · rename_i _ _ h
            simp only [Bool.and_eq_true] at h
            refine ⟨DSle.refl _, fun hF => ?_⟩
            have hb := (bnd_sound e m hw).prefix hF.2
            simp only [evalR, eval_isConst h.1]
            exact (keeps_sound h.2 (linUb_sound x (fun j _ => hb j))).symm
          · split
            · rename_i _ _ _ h
              refine ⟨DSle.refl _, fun _ => ?_⟩
              simp only [Bool.or_eq_true] at h
              rcases h with h | h <;> simp [evalR, const_eq h]
            · obtain ⟨hp, he⟩ := hm (ordered .and x y)
              exact ⟨hp, fun hF => by rw [he hF, ordered_eval e m .and rfl]⟩
    · -- or
      split
      · rename_i h; exact ⟨DSle.refl _, fun _ => by simp [evalR, const_eq h]⟩
      · split
        · rename_i _ h; exact ⟨DSle.refl _, fun _ => by simp [evalR, const_eq h]⟩
        · obtain ⟨hp, he⟩ := hm (ordered .or x y)
          exact ⟨hp, fun hF => by rw [he hF, ordered_eval e m .or rfl]⟩
    · -- xor
      split
      · rename_i h; exact ⟨DSle.refl _, fun _ => by simp [evalR, const_eq h]⟩
      · split
        · rename_i _ h; exact ⟨DSle.refl _, fun _ => by simp [evalR, const_eq h]⟩
        · split
          · rename_i _ _ h
            exact ⟨DSle.refl _, fun _ => by
              simp only [evalR, eval_sub, eval_const, const_eq h]; rw [xor_m1'']⟩
          · split
            · rename_i _ _ _ h
              exact ⟨DSle.refl _, fun _ => by
                simp only [evalR, eval_sub, eval_const, const_eq h]; rw [BitVec.xor_comm, xor_m1'']⟩
            · obtain ⟨hp, he⟩ := hm (ordered .xor x y)
              exact ⟨hp, fun hF => by rw [he hF, ordered_eval e m .xor rfl]⟩
    · obtain ⟨hp, he⟩ := hm (if commutes op then ordered op x y else .rop op x y)
      refine ⟨hp, fun hF => ?_⟩
      rw [he hF]
      split
      · rename_i hc; exact ordered_eval e m op hc x y _
      · rfl

theorem dSh_spec (ds : DS) (op : ShOp) (x : Lin) (n : Nat) :
    DSle ds (dSh ds op x n).1 ∧
      (Within (dSh ds op x n).1 F B →
        (dSh ds op x n).2.eval (avals e m F) = evalSh op (x.eval (avals e m F)) n) := by
  unfold dSh
  split
  · rename_i h; exact ⟨DSle.refl _, fun _ => by simp [eval_isConst h]⟩
  · split
    · refine ⟨DSle.refl _, fun _ => ?_⟩
      simp only [eval_scale, evalSh]
      rw [BitVec.shiftLeft_eq_mul_twoPow, BitVec.mul_comm]
    · split
      · rename_i h
        obtain ⟨rfl, h2⟩ := h
        refine ⟨DSle.refl _, fun _ => ?_⟩
        rcases h2 with rfl | rfl <;> simp [evalSh]
      · obtain ⟨hp, he⟩ := mkAtom_spec e m hw ds (.sh op x n)
        exact ⟨hp, fun hF => by rw [he hF]; rfl⟩

theorem dOvf_spec (ds : DS) (is : List Nat) :
    DSle ds (dOvf ds is).1 ∧
      (Within (dOvf ds is).1 F B →
        (dOvf ds is).2.eval (avals e m F) = BitVec.ofNat 64 (natSum (avals e m F) is / 2 ^ 64)) := by
  unfold dOvf
  split
  · exact ⟨DSle.refl _, fun _ => by simp [natSum]⟩
  · rename_i i
    exact ⟨DSle.refl _, fun _ => by rw [natSum_one]; simp⟩
  · obtain ⟨hp, he⟩ := mkAtom_spec e m hw ds (.ovf is)
    exact ⟨hp, fun hF => by rw [he hF]; rfl⟩

theorem eval_ofNat_unit {x : Lin} {is : List Nat} (h : unitSum x = some is) (v : Nat → Word) :
    x.eval v = BitVec.ofNat 64 (natSum v is) := by
  apply BitVec.eq_of_toNat_eq; rw [unitSum_eval h, BitVec.toNat_ofNat]

theorem dCarry_spec (ds : DS) (x y : Lin) :
    DSle ds (dCarry ds x y).1 ∧
      (Within (dCarry ds x y).1 F B →
        (dCarry ds x y).2.eval (avals e m F) = carryW (x.eval (avals e m F)) (y.eval (avals e m F))) := by
  unfold dCarry
  split
  · rename_i h
    simp only [Bool.and_eq_true] at h
    exact ⟨DSle.refl _, fun _ => by simp [eval_isConst h.1, eval_isConst h.2]⟩
  · split
    · rename_i ix iy hx hy
      simp only
      obtain ⟨p1, e1⟩ := dOvf_spec e m hw ds ((ix ++ iy).foldr insSort [])
      obtain ⟨p2, e2⟩ := dOvf_spec e m hw (dOvf ds ((ix ++ iy).foldr insSort [])).1 ix
      obtain ⟨p3, e3⟩ := dOvf_spec e m hw
        (dOvf (dOvf ds ((ix ++ iy).foldr insSort [])).1 ix).1 iy
      refine ⟨p1.trans (p2.trans p3), fun hF => ?_⟩
      have h3 := hF
      have h2 := Within.of_le p3 hF
      have h1 := Within.of_le p2 h2
      rw [eval_sub, eval_sub, e3 h3, e2 h2, e1 h1, eval_ofNat_unit hw hx, eval_ofNat_unit hw hy,
        natSum_sort, natSum_append, carry_ovf]
    · obtain ⟨hp, he⟩ := mkAtom_spec e m hw ds (if linLt y x then .carry y x else .carry x y)
      refine ⟨hp, fun hF => ?_⟩
      rw [he hF]
      split <;> simp only [aeval]; rw [carryW_comm]

/-! ## Memory -/

theorem baseOf_eval {T : Array Atom} (hT : Prefix T F) {a : Lin} {r : Nat} {k : Word}
    (h : baseOf T a = some (r, k)) : a.eval (avals e m F) = e r + k := by
  unfold baseOf at h
  split at h
  next i k1 hat =>
    split at h
    next hk =>
      split at h
      next r' he =>
        cases h
        have hv := avals_spec e m hw (hT _ _ he)
        simp only [aeval] at hv
        simp only [Lin.eval, hat, sumT, hk]
        rw [hv, NoCompiler.Rel.Dag.lin_one]
      next => cases h
    next => cases h
  next => cases h

end

theorem regionOf_spec {R : List DRegion} {r : Nat} {k : Word} {n i : Nat}
    (h : regionOf R r k n = some i) :
    ∃ hi : i < R.length, R[i].1 = r ∧ (k - R[i].2.1).toNat + n ≤ R[i].2.2.1 := by
  unfold regionOf at h
  obtain ⟨hi, hp, _⟩ := List.findIdx?_eq_some_iff_getElem.1 h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hp
  exact ⟨hi, hp.1, hp.2⟩

/-- The entry registers (31 is sp) and memory of a state, the atoms' `e` and `m`. -/
abbrev eOf (s0 : Arm64.State) : Nat → Word := (Rel.Gen.entryEnv (M := mach) s0).w
abbrev mOf (s0 : Arm64.State) : Mem := (Rel.Gen.entryEnv (M := mach) s0).m 0

section
variable (s0 : Arm64.State) {F : Array Atom} {B : Array Nat} (hw : wfTab F B = true)
  {R : List DRegion} (hR : RegionsOk R s0)
include hw hR

theorem misses_spec {T : Array Atom} (hT : Prefix T F) {a b : Lin} {n w : Nat} (hn : n ≤ 8)
    (h : misses T R a n b w = true) :
    ∀ i < n, w ≤ (a.eval (avals (eOf s0) (mOf s0) F) + BitVec.ofNat 64 i -
      b.eval (avals (eOf s0) (mOf s0) F)).toNat := by
  intro i hi
  have hi64 : i < 2 ^ 64 := by omega
  unfold misses at h
  rcases Bool.or_eq_true_iff.1 h with h | h
  · simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
      decide_eq_true_eq] at h
    obtain ⟨ht, hall⟩ := h
    simp only [Lin.eval, ht]
    rw [NoCompiler.Rel.Dag.shift_diff, NoCompiler.Rel.Dag.toNat_add_ofNat _ hi64]
    exact hall i hi
  · split at h
    · rename_i ra ka rb kb hA hB
      split at h
      · rename_i i' j' hi' hj'
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
        obtain ⟨hne, hwr⟩ := h
        obtain ⟨hi1, hr1, hk1⟩ := regionOf_spec hi'
        obtain ⟨hj1, hr2, hk2⟩ := regionOf_spec hj'
        rw [NoCompiler.Rel.Dag.wrOf_eq hi1, NoCompiler.Rel.Dag.wrOf_eq hj1] at hwr
        have ea : a.eval (avals (eOf s0) (mOf s0) F) = Rel.Gen.regN (M := mach) s0 ra + ka :=
          baseOf_eval (eOf s0) (mOf s0) hw hT hA
        have eb : b.eval (avals (eOf s0) (mOf s0) F) = Rel.Gen.regN (M := mach) s0 rb + kb :=
          baseOf_eval (eOf s0) (mOf s0) hw hT hB
        apply Nat.le_of_not_lt
        intro hlt
        apply hR i' j' hi1 hj1 hne hwr (a.eval (avals (eOf s0) (mOf s0) F) + BitVec.ofNat 64 i)
        · unfold inRegion
          rw [ea, hr1, NoCompiler.Rel.Dag.base_diff, NoCompiler.Rel.Dag.toNat_add_ofNat _ hi64]
          have := (ka - R[i'].2.1).isLt
          omega
        · unfold inRegion
          rw [hr2, NoCompiler.Rel.Dag.base_diff' _ _ kb, ← eb, BitVec.toNat_add]
          have := (kb - R[j'].2.1).isLt
          omega
      · cases h
    · cases h

end

/-! ## Bytes of stores -/

theorem writeLE_at (M : Mem) : ∀ (n : Nat) (a : Word) (v i : Nat), i < n → n ≤ 8 →
    writeLE M a v n (a + BitVec.ofNat 64 i) = BitVec.ofNat 8 (v / 256 ^ i)
  | 0, _, _, _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | n + 1, a, v, i, hi, hn => by
    show (if a + BitVec.ofNat 64 i = a then BitVec.ofNat 8 v else writeLE M (a + 1) (v / 256) n
      (a + BitVec.ofNat 64 i)) = _
    cases i with
    | zero => simp
    | succ j =>
      have hne : a + BitVec.ofNat 64 (j + 1) ≠ a := by
        intro h
        have := congrArg (fun z => (z - a).toNat) h
        simp at this; omega
      rw [if_neg hne]
      have e : a + BitVec.ofNat 64 (j + 1) = a + 1 + BitVec.ofNat 64 j := by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega
      rw [e, writeLE_at M n (a + 1) (v / 256) j (by omega) (by omega), Nat.div_div_eq_div_mul,
        Nat.pow_succ, Nat.mul_comm]

theorem lbu_writeLE (M : Mem) (a : Word) (y : Word) :
    loadVal .lbu (writeLE M a y.toNat 1) a = y &&& 0xff := by
  simp only [loadVal, read8]
  rw [NoCompiler.readLE_writeLE_same M a y.toNat (by omega)]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (0xff : Word).toNat = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  simp only [BitVec.toNat_ofNat]
  omega

section
variable (s0 : Arm64.State) {F : Array Atom} {B : Array Nat} (hw : wfTab F B = true)
  {R : List DRegion} (hR : RegionsOk R s0)
include hw hR

theorem dLoad_spec (op : LdOp) (a : Lin) :
    ∀ (st : List (Lin × Nat × Lin)) (ds ds' : DS) (x : Lin), dLoad ds R op a st = some (ds', x) →
      DSle ds ds' ∧ (Within ds' F B →
        x.eval (avals (eOf s0) (mOf s0) F) =
          loadVal op (memOf (avals (eOf s0) (mOf s0) F) st (mOf s0)) (a.eval (avals (eOf s0) (mOf s0) F)))
  | [], ds, ds', x, h => by
    simp only [dLoad, Option.some.injEq] at h
    obtain ⟨hp, he⟩ := mkAtom_spec (eOf s0) (mOf s0) hw ds (.init op a)
    have e1 : ds' = (mkAtom ds (.init op a)).1 := by rw [h]
    have e2 : x = (mkAtom ds (.init op a)).2 := by rw [h]
    subst e1; subst e2
    exact ⟨hp, fun hF => by rw [he hF]; rfl⟩
  | (b, w, y) :: rest, ds, ds', x, h => by
    simp only [dLoad] at h
    split at h
    · rename_i hab
      simp only [Bool.and_eq_true, beq_iff_eq] at hab
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hab
      cases h
      exact ⟨DSle.refl _, fun _ => by simp only [memOf, loadVal]; rw [NoCompiler.read64_writeLE_same]⟩
    · split at h
      · rename_i _ hab
        simp only [Bool.and_eq_true, beq_iff_eq] at hab
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hab
        simp only [Option.some.injEq] at h
        obtain ⟨hp, he⟩ := dRop_spec (eOf s0) (mOf s0) hw ds .and y (.const 0xff)
        rw [h] at hp he
        refine ⟨hp, fun hF => ?_⟩
        rw [he hF]; simp only [evalR, eval_const, memOf]; rw [lbu_writeLE]
      · split at h
        · rename_i hm
          obtain ⟨hp, he⟩ := dLoad_spec op a rest ds ds' x h
          refine ⟨hp, fun hF => ?_⟩
          rw [he hF]
          simp only [memOf]
          apply NoCompiler.Rel.loadVal_congr
          rw [NoCompiler.Rel.readLE_writeLE_out]
          intro i hi
          exact misses_spec s0 hw hR (hp.1.trans hF.1) (by cases op <;> simp [LdOp.width]) hm i hi
        · cases h

/-- What a footprint holds after the stores: the stored bytes, or the entry memory's. -/
theorem readFoot_spec {T : Array Atom} (hT : Prefix T F) (a : Lin) (w : Nat) (hw8 : w ≤ 8) (M : Mem) :
    ∀ (st : List (Lin × Nat × Lin)) (r : Option Lin), readFoot T R a w st = some r →
      ∀ i < w, memOf (avals (eOf s0) (mOf s0) F) st M (a.eval (avals (eOf s0) (mOf s0) F) + BitVec.ofNat 64 i) =
        match r with
        | some x => BitVec.ofNat 8 ((x.eval (avals (eOf s0) (mOf s0) F)).toNat / 256 ^ i)
        | none => M (a.eval (avals (eOf s0) (mOf s0) F) + BitVec.ofNat 64 i)
  | [], r, h, i, hi => by
    simp only [readFoot, Option.some.injEq] at h; subst h; rfl
  | (b, w', x) :: rest, r, h, i, hi => by
    simp only [readFoot] at h
    split at h
    · rename_i hab
      simp only [Bool.and_eq_true, beq_iff_eq] at hab
      obtain ⟨rfl, rfl⟩ := hab
      simp only [Option.some.injEq] at h; subst h
      simp only [memOf]
      exact writeLE_at _ _ _ _ _ hi hw8
    · split at h
      · rename_i hm
        simp only [memOf]
        rw [writeLE_other]
        · exact readFoot_spec hT a w hw8 M rest r h i hi
        · exact misses_spec s0 hw hR hT hw8 hm i hi
      · cases h

end

end NoCompiler.A64.Rel.Dag
