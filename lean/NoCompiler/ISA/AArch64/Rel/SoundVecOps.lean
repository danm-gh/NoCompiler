import NoCompiler.ISA.AArch64.Rel.SoundVec

/-!
Lanes of upstream's vector operations: a lane loop (`zipSimdLanes`, `mapSimdLanes`) lane by
lane, bitwise operations and the 64-bit truncation (`truncQ`) lane by lane, and the lanes of
integer additions, subtractions and products as the low bits of the words' (`mskT`).
-/
namespace NoCompiler.A64.Rel
open NoCompiler.Rel Arm64

theorem vreg_toNat (s : Arm64.State) (r : BitVec 5) : vreg s r.toNat = s.readVReg128 r := by
  simp [vreg, State.readVReg128]

theorem rep_wrV' {ρ : Env} {σ : Side} {s : Arm64.State} (h : Rep ρ σ s) (rd : BitVec 5) {e : Nat}
    (he : okE e = true) {f : Nat → Tm} {V : BitVec 128}
    (hf : ∀ i, i < 128 / e → (f i).W ρ = laneN V e i) :
    Rep ρ (wrV σ rd.toNat e f) (s.writeVReg128 rd V) := by
  have := rep_wrV h rd.isLt he hf
  simpa using this

/-- A vector register written, then the pc advanced. -/
theorem cov_wrV {ld : LdOp → Tm → Tm → Tm} {ρ : Env} {σ : Side} {s : Arm64.State} {p : Word}
    (C : Ctx ld ρ σ s p) (rd : BitVec 5) {e : Nat} (he : okE e = true) {f : Nat → Tm}
    {V : BitVec 128} (hf : ∀ i, i < 128 / e → (f i).W ρ = laneN V e i) :
    Cov ρ ((s.writeVReg128 rd V).advancePC) (.next { wrV σ rd.toNat e f with pc := some (p + 4) }) :=
  rep_advance (rep_wrV' C.rep rd he hf) C.pc

/-! ## Lane loops -/

theorem zip_eq_pack (q : Bool) (e : Nat) (vn vm : BitVec 128) (f : BitVec 128 → BitVec 128 → BitVec 128) :
    zipSimdLanes q e vn vm f =
      pack e (fun i => f (getSimdLane vn e i) (getSimdLane vm e i)) ((if q then 128 else 64) / e) := by
  unfold zipSimdLanes pack packStep getSimdLane
  simp [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size]

theorem map_eq_pack (q : Bool) (e : Nat) (v : BitVec 128) (f : BitVec 128 → BitVec 128) :
    mapSimdLanes q e v f = pack e (fun i => f (getSimdLane v e i)) ((if q then 128 else 64) / e) := by
  unfold mapSimdLanes pack packStep getSimdLane
  simp [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size]

theorem nlanes_le {e : Nat} (he : okE e = true) (q : Bool) : (if q then 128 else 64) / e * e ≤ 128 := by
  rcases okE_cases he with rfl | rfl | rfl | rfl <;> cases q <;> decide

/-- Lane `i` of a lane loop. -/
theorem laneN_zip {e : Nat} (he : okE e = true) (q : Bool) (vn vm : BitVec 128)
    (f : BitVec 128 → BitVec 128 → BitVec 128) (i : Nat) :
    laneN (zipSimdLanes q e vn vm f) e i =
      if i < (if q then 128 else 64) / e then
        BitVec.ofNat 64 ((f (getSimdLane vn e i) (getSimdLane vm e i)).toNat % 2 ^ e)
      else 0 := by
  rw [zip_eq_pack, laneN_pack (okE_pos he) (okE_le he) _ (nlanes_le he q)]

theorem laneN_map {e : Nat} (he : okE e = true) (q : Bool) (v : BitVec 128)
    (f : BitVec 128 → BitVec 128) (i : Nat) :
    laneN (mapSimdLanes q e v f) e i =
      if i < (if q then 128 else 64) / e then
        BitVec.ofNat 64 ((f (getSimdLane v e i)).toNat % 2 ^ e)
      else 0 := by
  rw [map_eq_pack, laneN_pack (okE_pos he) (okE_le he) _ (nlanes_le he q)]

theorem lowQ_W {ρ : Env} {q : Bool} {e : Nat} {f : Nat → Tm} {i : Nat} :
    (lowQ q e f i).W ρ = if q || i < 64 / e then (f i).W ρ else 0 := by
  unfold lowQ; split <;> simp [Tm.W_lit]

/-! ## Bitwise -/

theorem laneN_and (X Y : BitVec 128) (e i : Nat) : laneN (X &&& Y) e i = laneN X e i &&& laneN Y e i := by
  apply laneN_ext; intro j hj
  simp only [BitVec.getLsbD_and, laneN_getLsbD' _ _ _ _ hj]
  cases decide (j < e) <;> simp

theorem laneN_or (X Y : BitVec 128) (e i : Nat) : laneN (X ||| Y) e i = laneN X e i ||| laneN Y e i := by
  apply laneN_ext; intro j hj
  simp only [BitVec.getLsbD_or, laneN_getLsbD' _ _ _ _ hj]
  cases decide (j < e) <;> simp

theorem laneN_xor (X Y : BitVec 128) (e i : Nat) : laneN (X ^^^ Y) e i = laneN X e i ^^^ laneN Y e i := by
  apply laneN_ext; intro j hj
  simp only [BitVec.getLsbD_xor, laneN_getLsbD' _ _ _ _ hj]
  cases decide (j < e) <;> simp

theorem lane_fits {e i j : Nat} (he : okE e = true) (hi : i < 128 / e) (hj : j < e) : j + e * i < 128 := by
  rcases okE_cases he with rfl | rfl | rfl | rfl <;> omega

/-- The complement of a lane, as `mskT` of the word's complement. -/
theorem laneN_not_W (ρ : Env) {e i : Nat} (he : okE e = true) (hi : i < 128 / e) {X : BitVec 128}
    {b : Tm} (hb : b.W ρ = laneN X e i) :
    (mskT e (nf (.rop .xor b (.lit (-1))))).W ρ = laneN (~~~X) e i := by
  apply (laneN_ext _).symm
  intro j hj
  rw [mskT_getLsbD ρ (okE_le he) _ j hj, nf_W]
  simp only [Tm.W_rop, evalR, Tm.W_lit, BitVec.getLsbD_xor, hb, laneN_getLsbD' _ _ _ _ hj]
  by_cases hje : j < e
  · have h1 : (18446744073709551615#64)[j] = true := by
      rw [show (18446744073709551615#64) = BitVec.allOnes 64 by decide, BitVec.getElem_allOnes]
    simp [hje, lane_fits he hi hje, hj, BitVec.getLsbD_not, h1]
  · simp [hje]

theorem laneN_truncQ {e i : Nat} (he : okE e = true) (hi : i < 128 / e) (X : BitVec 128) :
    laneN ((X.truncate 64).zeroExtend 128) e i = if i < 64 / e then laneN X e i else 0 := by
  apply laneN_ext
  intro j hj
  split
  · rename_i h
    rw [laneN_getLsbD' _ _ _ _ hj]
    by_cases hje : j < e
    · have : j + e * i < 64 := by rcases okE_cases he with rfl | rfl | rfl | rfl <;> omega
      simp [hje, BitVec.getLsbD_setWidth, this, show j + e * i < 128 by omega]
    · simp [hje]
  · rename_i h
    by_cases hje : j < e
    · have : ¬ j + e * i < 64 := by rcases okE_cases he with rfl | rfl | rfl | rfl <;> omega
      simp [hje, BitVec.getLsbD_setWidth, this]
    · simp [hje]

/-! ## Arithmetic -/

/-- A lane as the low bits of a 128-bit value: the low bits of a word with the same value. -/
theorem ofNat_mod_congr {e : Nat} (he : e ≤ 64) {x : Word} {X : BitVec 128}
    (h : x.setWidth e = X.setWidth e) :
    BitVec.ofNat 64 (x.toNat % 2 ^ e) = BitVec.ofNat 64 (X.toNat % 2 ^ e) := by
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_setWidth] at this
  rw [this]

theorem setWidth_of_toNat {e : Nat} (he : e ≤ 64) {x : Word} {X : BitVec 128}
    (h : x.toNat = X.toNat) : x.setWidth e = X.setWidth e := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth, h]

theorem setWidth_sub' {w i : Nat} (x y : BitVec w) (h : i ≤ w) :
    (x - y).setWidth i = x.setWidth i - y.setWidth i := by
  rw [BitVec.sub_eq_add_neg, BitVec.setWidth_add _ _ h, BitVec.setWidth_neg_of_le h,
    ← BitVec.sub_eq_add_neg]

/-- A lane operand: a word with the 128-bit lane's low `e` bits. -/
def LaneArg (ρ : Env) (e : Nat) (t : Tm) (X : BitVec 128) : Prop := (t.W ρ).setWidth e = X.setWidth e

theorem laneArg_of {ρ : Env} {e : Nat} (he : okE e = true) {t : Tm} {v : BitVec 128} {i : Nat}
    (h : t.W ρ = laneN v e i) : LaneArg ρ e t (getSimdLane v e i) :=
  setWidth_of_toNat (okE_le he) (by rw [h, getSimdLane_laneN (okE_le he)])

/-- A lane given as the low bits of a 128-bit value. -/
theorem laneArg_getSimdLane {ρ : Env} {e : Nat} (he : okE e = true) {t : Tm} {v F : BitVec 128}
    {i : Nat} (h : laneN v e i = BitVec.ofNat 64 (F.toNat % 2 ^ e)) (ht : LaneArg ρ e t F) :
    LaneArg ρ e t (getSimdLane v e i) := by
  unfold LaneArg at *
  rw [ht]
  apply BitVec.eq_of_toNat_eq
  have h2 := congrArg BitVec.toNat h
  rw [← getSimdLane_laneN (okE_le he)] at h2
  have hlt : F.toNat % 2 ^ e < 2 ^ 64 :=
    Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos e)) (Nat.pow_le_pow_right (by omega) (okE_le he))
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at h2
  simp only [BitVec.toNat_setWidth, h2, Nat.mod_mod]

theorem laneArg_rop {ρ : Env} {e : Nat} (he : e ≤ 64) {a b : Tm} {A B : BitVec 128}
    (ha : LaneArg ρ e a A) (hb : LaneArg ρ e b B) (op : ROp) (hop : op = .add ∨ op = .sub ∨ op = .mul) :
    LaneArg ρ e (nf (.rop op a b)) (if op = .add then A + B else if op = .sub then A - B else A * B) := by
  unfold LaneArg at *
  rw [nf_W, Tm.W_rop]
  rcases hop with rfl | rfl | rfl <;> simp only [evalR, if_true, reduceCtorEq, if_false]
  · rw [BitVec.setWidth_add _ _ he, BitVec.setWidth_add _ _ (by omega), ha, hb]
  · rw [setWidth_sub' _ _ he, setWidth_sub' _ _ (by omega), ha, hb]
  · rw [BitVec.setWidth_mul _ _ he, BitVec.setWidth_mul _ _ (by omega), ha, hb]

theorem laneArg_mskT {ρ : Env} {e : Nat} (he : e ≤ 64) {t : Tm} {F : BitVec 128} (h : LaneArg ρ e t F) :
    (mskT e t).W ρ = BitVec.ofNat 64 (F.toNat % 2 ^ e) := by
  rw [mskT_W ρ he]; exact ofNat_mod_congr he h

end NoCompiler.A64.Rel
