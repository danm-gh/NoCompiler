import NoCompiler.Rel.Symbolic.Dag

/-!
# Soundness of the shared-graph checker (`dag_sound`)

Values are taken in the final table `F` of the run: `V = vals s0 F`. Each table built during the
run is a prefix of `F` (`Prefix`), so an atom interned at index `i` is `F[i]`, and its value is
its operation on the values of its operands (`vals_spec`, given that `F` refers backwards only,
`wfTab`). A side represents a machine state when every register is its linear form's value and
the memory is the entry memory with the side's stores written (`DRep`).
-/
namespace NoCompiler.Rel.Dag
open NoCompiler NoCompiler.Rel

/-! ## Linear forms -/

theorem sumT_insT (v : Nat → Word) (i : Nat) (k : Word) :
    ∀ l, sumT v (insT i k l) = k * v i + sumT v l
  | [] => by
    unfold insT; split
    · rename_i h; subst h; simp [sumT, BitVec.zero_mul]
    · simp [sumT]
  | (j, m) :: r => by
    unfold insT
    split
    · split
      · rename_i _ h; subst h; simp [sumT, BitVec.zero_mul]
      · simp [sumT]
    · split
      · rename_i _ hij
        subst hij
        split
        · rename_i h
          have : k * v i + m * v i = 0 := by rw [← BitVec.add_mul, h]; simp
          simp only [sumT]
          rw [← BitVec.add_assoc, this]; simp
        · simp only [sumT, BitVec.add_mul, BitVec.add_assoc]
      · simp only [sumT]
        rw [sumT_insT v i k r]
        rw [← BitVec.add_assoc, ← BitVec.add_assoc, BitVec.add_comm (m * v j)]

theorem sumT_foldr (v : Nat → Word) (f : Word → Word) (hf : ∀ x, f x * 0 = 0 ∨ True) :
    ∀ (ys xs : List (Nat × Word)),
      sumT v (ys.foldr (fun p acc => insT p.1 (f p.2) acc) xs) =
        (ys.map fun p => f p.2 * v p.1).foldr (· + ·) 0 + sumT v xs
  | [], xs => by simp
  | y :: ys, xs => by
    simp only [List.foldr_cons, List.map_cons]
    rw [sumT_insT, sumT_foldr v f hf ys xs, BitVec.add_assoc]

theorem sumT_eq_foldr (v : Nat → Word) :
    ∀ l : List (Nat × Word), sumT v l = (l.map fun p => p.2 * v p.1).foldr (· + ·) 0
  | [] => rfl
  | p :: r => by simp [sumT, sumT_eq_foldr v r]

@[simp] theorem eval_const (v : Nat → Word) (k : Word) : (Lin.const k).eval v = k := by
  simp [Lin.const, Lin.eval, sumT]

@[simp] theorem eval_atom (v : Nat → Word) (i : Nat) : (Lin.atom i).eval v = v i := by
  simp [Lin.atom, Lin.eval, sumT]

@[simp] theorem eval_add (v : Nat → Word) (x y : Lin) : (x.add y).eval v = x.eval v + y.eval v := by
  simp only [Lin.add, Lin.eval]
  have := sumT_foldr v id (fun _ => .inr trivial) y.t x.t
  simp only [id] at this
  rw [this, sumT_eq_foldr v y.t]
  bv_omega

theorem foldr_mul (v : Nat → Word) (k : Word) :
    ∀ l : List (Nat × Word), ((l.map fun p => k * p.2 * v p.1).foldr (· + ·) 0) =
      k * (l.map fun p => p.2 * v p.1).foldr (· + ·) 0
  | [] => by simp
  | p :: r => by
    simp only [List.map_cons, List.foldr_cons, foldr_mul v k r]
    rw [BitVec.mul_add, BitVec.mul_assoc]

@[simp] theorem eval_scale (v : Nat → Word) (k : Word) (x : Lin) : (x.scale k).eval v = k * x.eval v := by
  simp only [Lin.scale, Lin.eval]
  have := sumT_foldr v (k * ·) (fun _ => .inr trivial) x.t []
  rw [this, foldr_mul, ← sumT_eq_foldr]
  simp [sumT, BitVec.mul_add]

@[simp] theorem eval_sub (v : Nat → Word) (x y : Lin) : (x.sub y).eval v = x.eval v - y.eval v := by
  simp only [Lin.sub, eval_add, eval_scale]
  rw [BitVec.sub_eq_add_neg, show (-1 : Word) * y.eval v = -(y.eval v) by
    rw [BitVec.neg_mul]; simp]

theorem eval_isConst {v : Nat → Word} {x : Lin} (h : x.isConst = true) : x.eval v = x.c := by
  simp only [Lin.isConst, List.isEmpty_iff] at h
  simp [Lin.eval, h, sumT]

theorem sumT_congr {f g : Nat → Word} : ∀ l : List (Nat × Word), (∀ j ∈ l.map (·.1), f j = g j) →
    sumT f l = sumT g l
  | [], _ => rfl
  | p :: r, h => by
    simp only [sumT]
    rw [h p.1 (by simp), sumT_congr r (fun j hj => h j (by simp_all))]

theorem Lin.eval_congr {f g : Nat → Word} (l : Lin) (h : ∀ j ∈ l.refs, f j = g j) : l.eval f = l.eval g := by
  simp only [Lin.eval]; rw [sumT_congr l.t h]

theorem Atom.eval_congr (s0 : State) {f g : Nat → Word} (a : Atom) (h : ∀ j ∈ a.refs, f j = g j) :
    a.eval s0 f = a.eval s0 g := by
  cases a <;> simp only [Atom.refs, List.mem_append] at h <;> simp only [Atom.eval] <;>
    first
    | rfl
    | (rw [Lin.eval_congr _ h])
    | (rw [Lin.eval_congr _ (fun j hj => h j (.inl hj)), Lin.eval_congr _ (fun j hj => h j (.inr hj))])

/-! ## The values of a table -/

theorem vals_spec (s0 : State) {T : Array Atom} (hw : wfTab T = true) {i : Nat} {a : Atom}
    (ha : T[i]? = some a) : vals s0 T i = a.eval s0 (vals s0 T) := by
  have hi : i < T.size := by
    rcases Nat.lt_or_ge i T.size with h | h
    · exact h
    · rw [Array.getElem?_eq_none h] at ha; cases ha
  have hTa : T[i] = a := by rw [Array.getElem?_eq_getElem hi] at ha; exact Option.some.inj ha
  rw [vals, dif_pos hi, hTa]
  apply Atom.eval_congr
  intro j hj
  have hall := List.all_eq_true.1 hw i (List.mem_range.2 hi)
  rw [Array.getElem?_eq_getElem hi, hTa] at hall
  simp only [Option.map_some, Option.getD_some, List.all_eq_true, decide_eq_true_eq] at hall
  rw [if_pos (hall j hj)]

/-- `T` is a prefix of `T'`. -/
def Prefix (T T' : Array Atom) : Prop := ∀ (i : Nat) (a : Atom), T[i]? = some a → T'[i]? = some a

theorem Prefix.refl (T : Array Atom) : Prefix T T := by intro _ _ h; exact h
theorem Prefix.trans {T T' T'' : Array Atom} (h : Prefix T T') (h' : Prefix T' T'') : Prefix T T'' := by
  intro i a ha; exact h' i a (h i a ha)

theorem intern_spec (ds : DS) (a : Atom) :
    Prefix ds.tab (intern ds a).1.tab ∧ (intern ds a).1.tab[(intern ds a).2]? = some a := by
  have push : Prefix ds.tab (ds.tab.push a) ∧ (ds.tab.push a)[ds.tab.size]? = some a := by
    refine ⟨?_, by simp⟩
    intro i b hb
    have hi : i < ds.tab.size := by
      rcases Nat.lt_or_ge i ds.tab.size with h | h
      · exact h
      · rw [Array.getElem?_eq_none h] at hb; cases hb
    rw [Array.getElem?_push, if_neg (by omega)]; exact hb
  unfold intern
  split
  · rename_i i _
    split
    · rename_i h; exact ⟨Prefix.refl _, h⟩
    · exact push
  · exact push

theorem carry_ult (x y : Word) : bool64 (x.ult y) = carryW y (x - y) := by
  simp only [carryW]
  congr 1
  simp only [BitVec.ult, BitVec.toNat_sub, decide_eq_decide]
  have := x.isLt; have := y.isLt
  constructor <;> intro h <;> omega

theorem carryW_comm (x y : Word) : carryW x y = carryW y x := by
  simp [carryW, Nat.add_comm]

theorem evalR_comm (op : ROp) (h : commutes op = true) (x y : Word) : evalR op y x = evalR op x y := by
  cases op <;> simp [commutes] at h <;> simp only [evalR] <;>
    first
    | exact BitVec.mul_comm _ _
    | exact BitVec.and_comm _ _
    | exact BitVec.or_comm _ _
    | exact BitVec.xor_comm _ _
    | (simp only [mulhUU]; rw [BitVec.mul_comm])

theorem ordered_eval (s0 : State) (op : ROp) (h : commutes op = true) (x y : Lin) (v : Nat → Word) :
    (ordered op x y).eval s0 v = evalR op (x.eval v) (y.eval v) := by
  unfold ordered; split <;> simp only [Atom.eval]; exact evalR_comm op h _ _

/-! ## The values of the operations -/

section
variable (s0 : State) {F : Array Atom} (hw : wfTab F = true)
include hw

theorem mkAtom_spec (ds : DS) (a : Atom) :
    Prefix ds.tab (mkAtom ds a).1.tab ∧
      (Prefix (mkAtom ds a).1.tab F → (mkAtom ds a).2.eval (vals s0 F) = a.eval s0 (vals s0 F)) := by
  obtain ⟨hp, hi⟩ := intern_spec ds a
  refine ⟨hp, fun hF => ?_⟩
  simp only [mkAtom, eval_atom]
  exact vals_spec s0 hw (hF _ _ hi)

theorem dRop_spec (ds : DS) (op : ROp) (x y : Lin) :
    Prefix ds.tab (dRop ds op x y).1.tab ∧
      (Prefix (dRop ds op x y).1.tab F →
        (dRop ds op x y).2.eval (vals s0 F) = evalR op (x.eval (vals s0 F)) (y.eval (vals s0 F))) := by
  unfold dRop
  split
  · rename_i h
    simp only [Bool.and_eq_true] at h
    refine ⟨Prefix.refl _, fun _ => ?_⟩
    simp [eval_isConst h.1, eval_isConst h.2]
  · split
    · exact ⟨Prefix.refl _, fun _ => by simp [evalR]⟩
    · exact ⟨Prefix.refl _, fun _ => by simp [evalR]⟩
    · split
      · rename_i hy
        exact ⟨Prefix.refl _, fun _ => by simp [evalR, eval_isConst hy, BitVec.mul_comm]⟩
      · split
        · rename_i _ hx
          exact ⟨Prefix.refl _, fun _ => by simp [evalR, eval_isConst hx]⟩
        · obtain ⟨hp, he⟩ := mkAtom_spec s0 hw ds (ordered .mul x y)
          exact ⟨hp, fun hF => by rw [he hF, ordered_eval s0 .mul rfl]⟩
    · obtain ⟨hp, he⟩ := mkAtom_spec s0 hw ds
        (if y.le (x.sub y) then .carry y (x.sub y) else .carry (x.sub y) y)
      refine ⟨hp, fun hF => ?_⟩
      rw [he hF]; simp only [evalR, carry_ult]
      split <;> simp only [Atom.eval, eval_sub] <;> rw [carryW_comm]
    · obtain ⟨hp, he⟩ := mkAtom_spec s0 hw ds (if commutes op then ordered op x y else .rop op x y)
      refine ⟨hp, fun hF => ?_⟩
      rw [he hF]
      split
      · rename_i hc; exact ordered_eval s0 op hc x y _
      · rfl

theorem dSh_spec (ds : DS) (op : ShOp) (x : Lin) (n : Nat) :
    Prefix ds.tab (dSh ds op x n).1.tab ∧
      (Prefix (dSh ds op x n).1.tab F →
        (dSh ds op x n).2.eval (vals s0 F) = evalSh op (x.eval (vals s0 F)) n) := by
  unfold dSh
  split
  · rename_i h; exact ⟨Prefix.refl _, fun _ => by simp [eval_isConst h]⟩
  · split
    · refine ⟨Prefix.refl _, fun _ => ?_⟩
      simp only [eval_scale, evalSh]
      rw [BitVec.shiftLeft_eq_mul_twoPow, BitVec.mul_comm]
    · obtain ⟨hp, he⟩ := mkAtom_spec s0 hw ds (.sh op x n)
      exact ⟨hp, fun hF => by rw [he hF]; rfl⟩

end

/-! ## Memory -/

/-- The entry memory with the stores (latest first) written. -/
def memOf (v : Nat → Word) : List (Lin × Nat × Lin) → Mem → Mem
  | [], m0 => m0
  | (a, w, x) :: rest, m0 => writeLE (memOf v rest m0) (a.eval v) (x.eval v).toNat w

theorem lin_one (c x : Word) : c + (1 * x + 0) = x + c := by bv_omega

theorem baseOfWith_eval {lookup : Nat → Option Nat} {v entry : Nat → Word}
    (hEntry : ∀ i r, lookup i = some r → v i = entry r)
    {a : Lin} {r : Nat} {k : Word} (h : baseOfWith lookup a = some (r, k)) :
    a.eval v = entry r + k := by
  unfold baseOfWith at h
  split at h
  next i k1 hat =>
    split at h
    next hk =>
      split at h
      next r' he =>
        cases h
        simp only [Lin.eval, hat, sumT, hk]
        rw [hEntry _ _ he, lin_one]
      next => cases h
    next => cases h
  next => cases h

theorem entryAt_eval (s0 : State) {T F : Array Atom} (hw : wfTab F = true) (hT : Prefix T F)
    (i r : Nat) (h : entryAt T i = some r) : vals s0 F i = regN s0 r := by
  cases he : T[i]? with
  | none => simp [entryAt, he] at h
  | some atom =>
    cases atom <;> simp [entryAt, he] at h
    subst r
    exact vals_spec s0 hw (hT _ _ he)

theorem baseOf_eval (s0 : State) {T F : Array Atom} (hw : wfTab F = true) (hT : Prefix T F)
    {a : Lin} {r : Nat} {k : Word} (h : baseOf T a = some (r, k)) :
    a.eval (vals s0 F) = regN s0 r + k :=
  baseOfWith_eval (entryAt_eval s0 hw hT) h

theorem regionOf_spec {R : List Region} {r : Nat} {k : Word} {n i : Nat}
    (h : regionOf R r k n = some i) :
    ∃ hi : i < R.length, R[i].1 = r ∧ (k - R[i].2.1).toNat + n ≤ R[i].2.2.1 := by
  unfold regionOf at h
  obtain ⟨hi, hp, _⟩ := List.findIdx?_eq_some_iff_getElem.1 h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hp
  exact ⟨hi, hp.1, hp.2⟩

theorem shift_diff (ca cb S i : Word) : ca + S + i - (cb + S) = (ca - cb) + i := by bv_omega

theorem base_diff (B k off i : Word) : B + k + i - (B + off) = (k - off) + i := by bv_omega

theorem base_diff' (x B k off : Word) : x - (B + off) = (k - off) + (x - (B + k)) := by bv_omega

theorem toNat_add_ofNat (d : Word) {i : Nat} (hi : i < 2 ^ 64) :
    (d + BitVec.ofNat 64 i).toNat = (d.toNat + i) % 2 ^ 64 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := i) hi]

/-- Membership in a declared region, using only the entry register values. -/
def inRegionWith (entry : Nat → Word) (g : Region) (x : Word) : Prop :=
  (x - (entry g.1 + g.2.1)).toNat < g.2.2.1

/-- A successful non-overlap check excludes every byte of the first range from the second. -/
theorem missesWith_spec {lookup : Nat → Option Nat} {v entry : Nat → Word}
    (hEntry : ∀ i r, lookup i = some r → v i = entry r) {R : List Region}
    (hR : ∀ i j (hi : i < R.length) (hj : j < R.length), i ≠ j →
      (R[i].2.2.2 || R[j].2.2.2) = true →
      ∀ x, inRegionWith entry R[i] x → ¬ inRegionWith entry R[j] x)
    {a b : Lin} {n w : Nat} (hn : n ≤ 8) (h : missesWith lookup R a n b w = true) :
    ∀ i < n, w ≤ (a.eval v + BitVec.ofNat 64 i - b.eval v).toNat := by
  intro i hi
  have hi64 : i < 2 ^ 64 := by omega
  unfold missesWith at h
  rcases Bool.or_eq_true_iff.1 h with h | h
  · simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
      decide_eq_true_eq] at h
    obtain ⟨ht, hall⟩ := h
    simp only [Lin.eval, ht]
    rw [shift_diff, toNat_add_ofNat _ hi64]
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
        have ea := baseOfWith_eval hEntry hA
        have eb := baseOfWith_eval hEntry hB
        apply Nat.le_of_not_lt
        intro hlt
        apply hR i' j' hi1 hj1 hne hwr (a.eval v + BitVec.ofNat 64 i)
        · unfold inRegionWith
          rw [ea, hr1, base_diff, toNat_add_ofNat _ hi64]
          have := (ka - R[i'].2.1).isLt
          omega
        · unfold inRegionWith
          rw [hr2, base_diff' _ _ kb, ← eb, BitVec.toNat_add]
          have := (kb - R[j'].2.1).isLt
          omega
      · cases h
    · cases h

theorem misses_spec (s0 : State) {T F : Array Atom} (hw : wfTab F = true) (hT : Prefix T F)
    {R : List Region} (hR : RegionsOk R s0) {a b : Lin} {n w : Nat} (hn : n ≤ 8)
    (h : misses T R a n b w = true) :
    ∀ i < n, w ≤ (a.eval (vals s0 F) + BitVec.ofNat 64 i - b.eval (vals s0 F)).toNat :=
  missesWith_spec (entryAt_eval s0 hw hT) hR hn h

theorem dLoad_spec (s0 : State) {F : Array Atom} (hw : wfTab F = true) {R : List Region}
    (hR : RegionsOk R s0) (op : LdOp) (a : Lin) :
    ∀ (st : List (Lin × Nat × Lin)) (ds ds' : DS) (x : Lin), dLoad ds R op a st = some (ds', x) →
      Prefix ds.tab ds'.tab ∧ (Prefix ds'.tab F →
        x.eval (vals s0 F) = loadVal op (memOf (vals s0 F) st s0.mem) (a.eval (vals s0 F)))
  | [], ds, ds', x, h => by
    simp only [dLoad, Option.some.injEq] at h
    obtain ⟨hp, he⟩ := mkAtom_spec s0 hw ds (.init op a)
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
      exact ⟨Prefix.refl _, fun _ => by simp only [memOf, loadVal]; rw [read64_writeLE_same]⟩
    · split at h
      · rename_i hm
        obtain ⟨hp, he⟩ := dLoad_spec s0 hw hR op a rest ds ds' x h
        refine ⟨hp, fun hF => ?_⟩
        rw [he hF]
        simp only [memOf]
        apply loadVal_congr
        rw [readLE_writeLE_out]
        intro i hi
        exact misses_spec s0 hw (hp.trans hF) hR (by cases op <;> simp [LdOp.width]) hm i hi
      · cases h

/-! ## Sides and steps -/

/-- A side represents a machine state: registers are their forms' values, the memory is the
    entry memory with the side's stores. -/
def DRep (s0 : State) (V : Nat → Word) (σ : DSide) (s : State) : Prop :=
  s.exit = none ∧ s.trace = s0.trace ∧ (∀ r : Reg, s.reg r = (σ.get r).eval V) ∧
    s.mem = memOf V σ.stores s0.mem

theorem DSide.get_set (σ : DSide) (rd r : Reg) (x : Lin) :
    (σ.set rd x).get r = if r = 0 then .const 0 else if r = rd then x else σ.get r := by
  by_cases hr : r = 0
  · subst hr; unfold DSide.get; simp
  unfold DSide.set DSide.get
  · have hr' : r.val ≠ 0 := fun h => hr (Fin.ext h)
    by_cases hd : rd.val = 0
    · have : rd = 0 := Fin.ext hd
      subst this; simp [hr, hr']
    · simp only [hd, if_false, hr', hr]
      by_cases e : r = rd
      · subst e; simp
      · have : r.val ≠ rd.val := fun h => e (Fin.ext h)
        simp [e, this]

theorem DSide.set_stores (σ : DSide) (rd : Reg) (x : Lin) : (σ.set rd x).stores = σ.stores := by
  unfold DSide.set; split <;> rfl

theorem DRep.set {s0 : State} {V : Nat → Word} {σ : DSide} {s : State} (h : DRep s0 V σ s)
    (rd : Reg) (x : Lin) (v : Word) (hv : x.eval V = v) (p : Word) :
    DRep s0 V (σ.set rd x) ((s.setReg rd v).setPc p) := by
  obtain ⟨hx, ht, hr, hm⟩ := h
  refine ⟨by simp [hx], by simp [ht], ?_, by simp [hm, DSide.set_stores]⟩
  intro r
  rw [State.setPc_reg, State.reg_setReg, DSide.get_set]
  by_cases h0 : r = 0
  · simp [h0]
  · rw [if_neg h0, if_neg h0]
    by_cases h1 : r = rd
    · rw [if_pos h1, if_pos h1, hv]
    · rw [if_neg h1, if_neg h1, hr r]

section
variable (s0 : State) {F : Array Atom} (hw : wfTab F = true) {R : List Region} (hR : RegionsOk R s0)
include hw hR

theorem dStep_spec {ds ds' : DS} {pc : Word} {σ σ' : DSide} {i : Instr}
    (h : dStep ds R pc σ i = some (ds', σ')) :
    Prefix ds.tab ds'.tab ∧ (Prefix ds'.tab F → ∀ s s', DRep s0 (vals s0 F) σ s → s.pc = pc →
      exec i s = some s' → DRep s0 (vals s0 F) σ' s' ∧ s'.pc = pc + 4) := by
  have hreg := fun {σ s} (hr : DRep s0 (vals s0 F) σ s) (r : Reg) => hr.2.2.1 r
  cases i with
  | lui rd imm =>
    simp only [dStep, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨Prefix.refl _, fun _ s s' hr hpc hx => ?_⟩
    simp only [exec] at hx; cases hx
    exact ⟨hr.set _ _ _ (by simp) _, by simp [hpc]⟩
  | auipc rd imm =>
    simp only [dStep, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨Prefix.refl _, fun _ s s' hr hpc hx => ?_⟩
    simp only [exec] at hx; cases hx
    exact ⟨hr.set _ _ _ (by simp [hpc]) _, by simp [hpc]⟩
  | iop op rd rs1 imm =>
    simp only [dStep, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hp, he⟩ := dRop_spec s0 hw ds (iopR op) (σ.get rs1) (.const (imm.signExtend 64))
    refine ⟨hp, fun hF s s' hr hpc hx => ?_⟩
    simp only [exec] at hx; cases hx
    refine ⟨hr.set _ _ _ ?_ _, by simp [hpc]⟩
    rw [he hF, eval_const, ← hreg hr, evalI_iopR]
  | rop op rd rs1 rs2 =>
    simp only [dStep, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hp, he⟩ := dRop_spec s0 hw ds op (σ.get rs1) (σ.get rs2)
    refine ⟨hp, fun hF s s' hr hpc hx => ?_⟩
    simp only [exec] at hx; cases hx
    refine ⟨hr.set _ _ _ ?_ _, by simp [hpc]⟩
    rw [he hF, ← hreg hr, ← hreg hr]
  | rwop op rd rs1 rs2 =>
    simp only [dStep, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hp, he⟩ := mkAtom_spec s0 hw ds (.rwop op (σ.get rs1) (σ.get rs2))
    refine ⟨hp, fun hF s s' hr hpc hx => ?_⟩
    simp only [exec] at hx; cases hx
    refine ⟨hr.set _ _ _ ?_ _, by simp [hpc]⟩
    rw [he hF]; simp only [Atom.eval]; rw [← hreg hr, ← hreg hr]
  | addiw rd rs1 imm =>
    simp only [dStep, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hp, he⟩ := mkAtom_spec s0 hw ds (.rwop .addw (σ.get rs1) (.const (imm.signExtend 64)))
    refine ⟨hp, fun hF s s' hr hpc hx => ?_⟩
    simp only [exec] at hx; cases hx
    refine ⟨hr.set _ _ _ ?_ _, by simp [hpc]⟩
    rw [he hF]; simp only [Atom.eval]; rw [← hreg hr, eval_const, sext32_add]
  | uop op rd rs1 =>
    simp only [dStep, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hp, he⟩ := mkAtom_spec s0 hw ds (.uop op (σ.get rs1))
    refine ⟨hp, fun hF s s' hr hpc hx => ?_⟩
    simp only [exec] at hx; cases hx
    refine ⟨hr.set _ _ _ ?_ _, by simp [hpc]⟩
    rw [he hF]; simp only [Atom.eval]; rw [← hreg hr]
  | shift op rd rs1 sh =>
    simp only [dStep, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hp, he⟩ := dSh_spec s0 hw ds op (σ.get rs1) sh.toNat
    refine ⟨hp, fun hF s s' hr hpc hx => ?_⟩
    simp only [exec] at hx; cases hx
    refine ⟨hr.set _ _ _ ?_ _, by simp [hpc]⟩
    rw [he hF, ← hreg hr]
  | shiftw op rd rs1 sh =>
    simp only [dStep, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hp, he⟩ := mkAtom_spec s0 hw ds (.shw op (σ.get rs1) sh.toNat)
    refine ⟨hp, fun hF s s' hr hpc hx => ?_⟩
    simp only [exec] at hx; cases hx
    refine ⟨hr.set _ _ _ ?_ _, by simp [hpc]⟩
    rw [he hF]; simp only [Atom.eval]; rw [← hreg hr]
  | load op rd rs1 off =>
    simp only [dStep] at h
    split at h
    · rename_i r hl
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨hp, he⟩ := dLoad_spec s0 hw hR op _ _ ds r.1 r.2 hl
      refine ⟨hp, fun hF s s' hr hpc hx => ?_⟩
      simp only [exec] at hx
      split at hx
      · cases hx
        refine ⟨hr.set _ _ _ ?_ _, by simp [hpc]⟩
        rw [he hF, eval_add, eval_const, ← hreg hr, ← hr.2.2.2]; rfl
      · cases hx
    · cases h
  | store op rs1 rs2 off =>
    simp only [dStep, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨Prefix.refl _, fun _ s s' hr hpc hx => ?_⟩
    simp only [exec] at hx
    split at hx
    · cases hx
      obtain ⟨hx0, ht, hr', hm⟩ := hr
      refine ⟨⟨by simp [hx0], by simp [ht], fun r => by simp [hr' r, DSide.get], ?_⟩, by simp [hpc]⟩
      simp only [State.setPc_mem, State.setMem_mem, memOf, eval_add, eval_const]
      rw [← hr' rs1, ← hr' rs2, hm]; rfl
    · cases hx
  | jal | jalr | branch | ecall | unimp => simp [dStep] at h

theorem dRun_spec (c : Code) (D : Dom) (ira : Nat) :
    ∀ (fuel : Nat) (ds : DS) (σ : DSide) (pc : Word) (dsF : DS) (σF : DSide),
      dRun c D R ira fuel ds σ pc = some (dsF, σF) →
      Prefix ds.tab dsF.tab ∧ (Prefix dsF.tab F → F[ira]? = some (.entry 1) →
        aligned (regN s0 1) 4 → ¬ D.mem (regN s0 1) →
        ∀ n s sf, DRep s0 (vals s0 F) σ s → s.pc = pc → RunN c D n s sf →
          DRep s0 (vals s0 F) σF sf ∧ sf.pc = regN s0 1) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ h; simp [dRun] at h
  | succ fuel ih =>
    intro ds σ pc dsF σF h
    unfold dRun at h
    split at h
    · rename_i hD
      split at h
      · cases h
      · rename_i i hi
        -- the machine's step from a state at pc is the instruction's execution
        have hstep : ∀ n s sf, DRep s0 (vals s0 F) σ s → s.pc = pc → RunN c D n s sf →
            ∃ s1 m, exec i s = some s1 ∧ RunN c D m s1 sf ∧ m < n := by
          intro n s sf hr hpc hrun
          cases hrun with
          | done hf =>
            rcases hf with hf | hf
            · exact absurd (hpc ▸ hD) hf
            · exact absurd hr.1 hf
          | step _ hst hrun' =>
            cases hst with
            | exec _ hi' _ hx =>
              rw [hpc, hi] at hi'; cases hi'
              exact ⟨_, _, hx, hrun', by omega⟩
            | sys _ hi' _ _ =>
              rw [hpc, hi] at hi'; cases hi'
              simp [isRet, dStep] at h
        split at h
        · -- the return
          rename_i hret
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          refine ⟨Prefix.refl _, fun hF hira hal hout n s sf hr hpc hrun => ?_⟩
          obtain ⟨s1, m, hx, hrun', _⟩ := hstep n s sf hr hpc hrun
          cases i with
          | jalr rd rs1 off =>
            simp only [isRet, Bool.and_eq_true, beq_iff_eq] at hret
            obtain ⟨hrd, ht⟩ := hret
            have hra : s.reg rs1 + off.signExtend 64 = regN s0 1 := by
              have := congrArg (Lin.eval (vals s0 F)) ht
              rw [eval_add, eval_const, eval_atom, vals_spec s0 hw hira, ← hr.2.2.1] at this
              simpa [Atom.eval] using this
            have hrd0 : rd = 0 := Fin.ext hrd
            subst hrd0
            simp only [exec, jumpTo, hra, and_not_one_of_aligned hal, if_pos hal] at hx
            cases hx
            have hf : Final D ((s.setReg 0 (s.pc + 4)).setPc (regN s0 1)) := .inl (by simpa using hout)
            have := hrun'.final hf
            subst this
            refine ⟨⟨by simp [hr.1], by simp [hr.2.1], fun r => ?_, by simp [hr.2.2.2]⟩, by simp⟩
            rw [State.setPc_reg, State.reg_setReg]
            by_cases h0 : r = 0
            · simp [h0, DSide.get]
            · rw [if_neg h0, if_neg h0]; exact hr.2.2.1 r
          | _ => simp [isRet] at hret
        · split at h
          · rename_i ds' σ' hs
            obtain ⟨hp, hst⟩ := dStep_spec s0 hw hR hs
            obtain ⟨hp', hrest⟩ := ih ds' σ' (pc + 4) dsF σF h
            refine ⟨hp.trans hp', fun hF hira hal hout n s sf hr hpc hrun => ?_⟩
            obtain ⟨s1, m, hx, hrun', _⟩ := hstep n s sf hr hpc hrun
            obtain ⟨hr1, hpc1⟩ := hst (hp'.trans hF) s s1 hr hpc hx
            exact hrest hF hira hal hout m s1 sf hr1 hpc1 hrun'
          · cases h
    · cases h

end

/-! ## The memory outside the stack -/

theorem writeLE_congr {m m' : Mem} {x : Word} (h : m x = m' x) (n : Nat) :
    ∀ (a : Word) (v : Nat), writeLE m a v n x = writeLE m' a v n x := by
  induction n with
  | zero => intro _ _; exact h
  | succ n ih =>
    intro a v
    show (if x = a then BitVec.ofNat 8 v else writeLE m (a + 1) (v / 256) n x) =
      (if x = a then BitVec.ofNat 8 v else writeLE m' (a + 1) (v / 256) n x)
    rw [ih]

theorem sub_sub_eq (x S Z : Word) : x - (S - Z) = (x - S) + Z := by bv_omega
theorem add_sub_add (y k Z : Word) : y + Z - (k + Z) = y - k := by bv_omega
theorem sub_add_eq (x S k : Word) : x - (S + k) = (x - S) - k := by bv_omega

theorem stack_diff (x S k Z : Word) : x - (S + k) = (x - (S - Z)) - (k + Z) := by
  rw [sub_sub_eq, add_sub_add, sub_add_eq]

theorem memOf_outside (s0 : State) {F : Array Atom} (hw : wfTab F = true) (zone : Nat) (m : Mem)
    {x : Word} (hx : ¬ (Spec.stackRegion s0 zone).mem x) :
    ∀ st, memOf (vals s0 F) st m x = memOf (vals s0 F) (outside F zone st) m x
  | [] => rfl
  | (a, w, y) :: rest => by
    have ih := memOf_outside s0 hw zone m hx rest
    simp only [outside, List.filter_cons]
    split
    · simp only [memOf]
      exact writeLE_congr ih _ _ _
    · rename_i hk
      simp only [memOf]
      rw [writeLE_other]
      · exact ih
      · -- the store lies in the stack zone, `x` outside it
        split at hk
        · rename_i k hb
          simp only [Bool.not_eq_true', decide_eq_false_iff_not, Decidable.not_not] at hk
          have ea := baseOf_eval s0 hw (Prefix.refl F) hb
          simp only [Spec.stackRegion, Shared.Region.mem, Nat.not_lt] at hx
          rw [ea]
          have hsp : regN s0 2 = s0.reg Reg.sp := rfl
          rw [hsp, stack_diff x (s0.reg Reg.sp) k (BitVec.ofNat 64 zone), BitVec.toNat_sub]
          have h1 := (x - (s0.reg Reg.sp - BitVec.ofNat 64 zone)).isLt
          have h2 := (k + BitVec.ofNat 64 zone).isLt
          omega
        · simp at hk

/-! ## The theorem -/

theorem dag_sound {cL cR : Code} {DL DR : Dom} {eL eR : Word} {C : DagCert}
    (h : dagCheck cL DL eL cR DR eR C = true) :
    PartialEquiv cL DL eL cR DR eR (RegionsOk C.regions) ⟨C.outs, C.zone⟩ := by
  intro s sL sR hpc hent hpre hrL hrR
  obtain ⟨nL, hnL⟩ := hrL.toN
  obtain ⟨nR, hnR⟩ := hrR.toN
  unfold dagCheck at h
  split at h
  · cases h
  · rename_i ds1 σL hL
    split at h
    · cases h
    · rename_i ds σR hRun
      simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
      obtain ⟨⟨⟨hw, hent0⟩, houts⟩, hmem⟩ := h
      simp only [entryOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hent0
      obtain ⟨hira, hregs⟩ := hent0
      -- the entry side represents the entry state (and the right one's)
      have hent_rep : ∀ s' : State, s'.exit = none → s'.trace = s.trace → (∀ r, s'.reg r = s.reg r) →
          s'.mem = s.mem → DRep s (vals s ds.tab) { regs := entryDS.2 } s' := by
        intro s' hx ht hr hm
        refine ⟨hx, ht, fun r => ?_, by simp [hm, memOf]⟩
        rw [hr r]
        by_cases h0 : r = 0
        · subst h0; simp [DSide.get]
        · have := hregs r.val r.isLt
          simp only [beq_iff_eq, Bool.or_eq_true, show r.val ≠ 0 from fun e => h0 (Fin.ext e), false_or] at this
          simp only [DSide.get, show r.val ≠ 0 from fun e => h0 (Fin.ext e), if_false]
          revert this
          generalize entryDS.2 r.val = l
          intro this
          obtain ⟨c, t⟩ := l
          simp only at this
          split at this
          · rename_i i k ht
            simp only [Bool.and_eq_true, beq_iff_eq] at this
            obtain ⟨⟨hc, hk⟩, hti⟩ := this
            subst hc; subst hk
            simp only [Lin.eval, sumT]
            rw [vals_spec s hw hti]
            simp [Atom.eval, regN, r.isLt]
          · cases this
      have hal := hent.retAligned
      obtain ⟨hpL, hsL⟩ := dRun_spec s hw hpre cL DL _ C.fuel _ _ _ _ _ hL
      obtain ⟨hpR, hsR⟩ := dRun_spec s hw hpre cR DR _ C.fuel _ _ _ _ _ hRun
      have hraL : regN s 1 = s.reg Reg.ra := rfl
      have hal' : aligned (regN s 1) 4 := by rw [hraL]; exact hal
      have hoL : ¬ DL.mem (regN s 1) := by rw [hraL]; exact hent.retL
      have hoR : ¬ DR.mem (regN s 1) := by rw [hraL]; exact hent.retR
      have h1 := hsL hpR
      have h2 := h1 hira
      obtain ⟨repL, pcL⟩ := h2 hal'
        hoL nL s sL
        (hent_rep s hent.live rfl (fun _ => rfl) rfl) hpc hnL
      obtain ⟨repR, pcR⟩ := hsR (Prefix.refl _) hira hal'
        hoR nR (s.setPc eR) sR
        (hent_rep _ hent.live rfl (fun _ => rfl) rfl) rfl hnR
      refine ⟨by rw [pcL, pcR], by rw [repL.1, repR.1], by rw [repL.2.1, repR.2.1], ?_, ?_⟩
      · intro r hr
        rw [repL.2.2.1, repR.2.2.1, houts r hr]
      · intro x hx
        rw [repL.2.2.2, repR.2.2.2, memOf_outside s hw C.zone s.mem hx,
          memOf_outside s hw C.zone s.mem hx σR.stores, hmem]

end NoCompiler.Rel.Dag
