import NoCompiler.ISA.AArch64.Rel.SoundVecOps

/-!
Lanes as integers: upstream computes signed and widening lanes on `Int` (`simdLaneSInt`,
`simdLaneUInt`, `intToSimdLane`); a word term whose low `w` bits are `BitVec.ofInt w A`
(`IArg`) stands for the integer `A` there. Sums, differences and products keep it, and a
zero- or sign-extended lane starts it.
-/
namespace NoCompiler.A64.Rel
open NoCompiler.Rel Arm64

theorem setWidth_ofInt_toInt {n w : Nat} (x : BitVec n) (h : w ≤ n) :
    x.setWidth w = BitVec.ofInt w x.toInt := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofInt, BitVec.toInt_eq_msb_cond]
  split
  · have e : (x.toNat : Int) - ((2 ^ n : Nat) : Int) =
        (x.toNat : Int) + (-((2 ^ (n - w) : Nat) : Int)) * ((2 ^ w : Nat) : Int) := by
      rw [show 2 ^ n = 2 ^ (n - w) * 2 ^ w by rw [← Nat.pow_add]; congr 1; omega, Int.natCast_mul,
        Int.neg_mul, ← Int.sub_eq_add_neg]
    rw [e, Int.add_mul_emod_self_right, ← Int.natCast_emod, Int.toNat_natCast]
  · rw [← Int.natCast_emod, Int.toNat_natCast]

/-- A word term whose low `w` bits are the integer `A`'s. -/
def IArg (ρ : Env) (w : Nat) (t : Tm) (A : Int) : Prop := (t.W ρ).setWidth w = BitVec.ofInt w A

theorem iarg_rop {ρ : Env} {w : Nat} (hw : w ≤ 64) {a b : Tm} {A B : Int} (ha : IArg ρ w a A)
    (hb : IArg ρ w b B) :
    IArg ρ w (nf (.rop .add a b)) (A + B) ∧ IArg ρ w (nf (.rop .sub a b)) (A - B) ∧
      IArg ρ w (nf (.rop .mul a b)) (A * B) := by
  unfold IArg at *
  simp only [nf_W, Tm.W_rop, evalR]
  refine ⟨?_, ?_, ?_⟩
  · rw [BitVec.setWidth_add _ _ hw, ha, hb, BitVec.ofInt_add]
  · rw [setWidth_sub' _ _ hw, ha, hb, Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg,
      BitVec.sub_eq_add_neg]
  · rw [BitVec.setWidth_mul _ _ hw, ha, hb, BitVec.ofInt_mul]

theorem iarg_zx {ρ : Env} {w : Nat} {t : Tm} {n : Nat} (h : (t.W ρ).toNat = n) :
    IArg ρ w t (n : Int) := by
  unfold IArg
  rw [BitVec.ofInt_natCast]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_setWidth, h]

theorem signExtend_twice {k e : Nat} (y : BitVec k) (hk : k ≤ e) (he : e ≤ 64) (hk0 : 0 < k) :
    ((y.signExtend 64).setWidth e).signExtend 64 = y.signExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [BitVec.getLsbD_signExtend, BitVec.getLsbD_setWidth, BitVec.msb_setWidth, hj, decide_true,
    Bool.true_and]
  have hmsb : y.msb = y.getLsbD (k - 1) := BitVec.msb_eq_getLsbD_last y
  by_cases h1 : j < e
  · simp only [h1, if_true, show j < 64 by omega, decide_true, Bool.true_and]
  · simp only [h1, if_false, show 0 < e by omega, decide_true, Bool.true_and, show e - 1 < 64 by omega]
    by_cases h2 : e - 1 < k
    · have : k = e := by omega
      subst this
      simp [h2, show ¬ j < k by omega, hmsb]
    · simp [h2, show ¬ j < k by omega]

/-- A sign extension from `k` bits. -/
theorem sxFrom_W (ρ : Env) {t : Tm} {k : Nat} (h : sxFrom t = some k) :
    ∃ y : BitVec k, t.W ρ = y.signExtend 64 ∧ 0 < k ∧ k ≤ 32 := by
  unfold sxFrom at h
  split at h <;> (try simp only [Option.some.injEq] at h) <;> (try subst h)
  all_goals first
    | exact ⟨_, rfl, by decide, by decide⟩
    | exact ⟨_, by simp [Tm.W_uop, evalU], by decide, by decide⟩
    | exact ⟨_, by simp [Tm.W_rwop, evalRW, w32, Tm.W_lit], by decide, by decide⟩
    | cases h

theorem sxWithin_W (ρ : Env) {e : Nat} (he : e ≤ 64) {t : Tm} (h : sxWithin e t = true) :
    ((t.W ρ).setWidth e).signExtend 64 = t.W ρ := by
  unfold sxWithin at h
  split at h
  · rename_i k hk
    obtain ⟨y, hy, hk0, _⟩ := sxFrom_W ρ hk
    rw [hy, signExtend_twice y (by simpa using h) he hk0]
  · cases h

theorem sLd_W (ρ : Env) {op op' : LdOp} {k : Nat} (hs : sLd op = some (op', k)) (M a : Tm) :
    (Tm.ld op' M a).W ρ = (((Tm.ld op M a).W ρ).setWidth k).signExtend 64 := by
  revert hs
  cases op <;> intro hs <;> simp only [sLd, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hs <;>
    obtain ⟨rfl, rfl⟩ := hs <;>
  · simp only [Tm.W_ld, loadVal, NoCompiler.read8, NoCompiler.read16, NoCompiler.read32]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_setWidth]

theorem sxT_W (ρ : Env) {e : Nat} (he : okE e = true) (t : Tm) :
    (sxT e t).W ρ = ((t.W ρ).setWidth e).signExtend 64 := by
  have hdflt : (if e = 8 then nf (.uop .sextb t) else if e = 16 then nf (.uop .sexth t)
      else if e = 32 then nf (.rwop .addw t (.lit 0)) else t).W ρ = ((t.W ρ).setWidth e).signExtend 64 := by
    rcases okE_cases he with rfl | rfl | rfl | rfl <;>
      simp [nf_W, Tm.W_uop, evalU, Tm.W_rwop, evalRW, Tm.W_lit, w32]
  have he64 := okE_le he
  unfold sxT
  simp only []
  split
  · rename_i h; exact (sxWithin_W ρ he64 h).symm
  split
  · rename_i op M a _
    split
    · rename_i op' k hs
      split
      · rename_i hk; subst hk
        exact sLd_W ρ hs M a
      · exact hdflt
    · exact hdflt
  · rename_i m x
    split
    · rename_i h
      obtain ⟨rfl, hx⟩ := h
      rw [← sxWithin_W ρ he64 hx]
      congr 1
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      simp only [BitVec.getLsbD_setWidth, Tm.W_rop, evalR, Tm.W_lit, BitVec.getLsbD_and]
      have : (lmaskW e).getLsbD j = true := by
        unfold lmaskW; rw [BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]; simp; omega
      simp [this]
    · exact hdflt
  · rename_i x m
    split
    · rename_i h
      obtain ⟨rfl, hx⟩ := h
      rw [← sxWithin_W ρ he64 hx]
      congr 1
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      simp only [BitVec.getLsbD_setWidth, Tm.W_rop, evalR, Tm.W_lit, BitVec.getLsbD_and]
      have : (lmaskW e).getLsbD j = true := by
        unfold lmaskW; rw [BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]; simp; omega
      simp [this]
    · exact hdflt
  · exact hdflt


theorem iarg_sx {ρ : Env} {w e : Nat} (hw : w ≤ 64) (he : okE e = true) (t : Tm) :
    IArg ρ w (sxT e t) ((t.W ρ).setWidth e).toInt := by
  unfold IArg
  rw [sxT_W ρ he, setWidth_ofInt_toInt _ hw, BitVec.toInt_signExtend_of_le (okE_le he)]

/-- A result lane: the low `w` bits of the integer, as upstream's `intToSimdLane`. -/
theorem intToSimdLane_toNat {w : Nat} (hw : w ≤ 64) (V : Int) :
    (intToSimdLane w V).toNat % 2 ^ w = (BitVec.ofInt w V).toNat := by
  unfold intToSimdLane
  rw [BitVec.toNat_and, lmask_toNat (by omega), Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod,
    BitVec.toNat_ofInt, BitVec.toNat_ofInt]
  have hd : ((2 ^ w : Nat) : Int) ∣ ((2 ^ 128 : Nat) : Int) :=
    Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow 2 (by omega))
  have hp : (0 : Int) ≤ V % ((2 ^ 128 : Nat) : Int) := Int.emod_nonneg _ (by decide)
  have hp2 : (0 : Int) ≤ V % ((2 ^ w : Nat) : Int) :=
    Int.emod_nonneg _ (by have := Nat.two_pow_pos w; omega)
  apply Int.ofNat.inj
  simp only [Int.ofNat_eq_natCast]
  rw [Int.natCast_emod, Int.toNat_of_nonneg hp, Int.toNat_of_nonneg hp2, Int.emod_emod_of_dvd _ hd]

theorem iarg_mskT {ρ : Env} {w : Nat} (hw : w ≤ 64) {T : Tm} {V : Int} (h : IArg ρ w T V) :
    (mskT w T).W ρ = BitVec.ofNat 64 ((intToSimdLane w V).toNat % 2 ^ w) := by
  rw [mskT_W ρ hw, intToSimdLane_toNat hw]
  unfold IArg at h
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_setWidth] at this
  rw [this]

/-! ## Upstream's integer lanes -/

theorem simdLaneUInt_lane {e : Nat} (he : okE e = true) (v : BitVec 128) (i : Nat) :
    simdLaneUInt e (getSimdLane v e i) = ((laneN v e i).toNat : Int) := by
  show Int.ofNat (getSimdLane v e i &&& lmask e).toNat = _
  rw [BitVec.toNat_and, lmask_toNat (by have := okE_le he; omega), Nat.and_two_pow_sub_one_eq_mod,
    getSimdLane_laneN (okE_le he), Nat.mod_eq_of_lt (laneN_lt v (okE_le he) i)]
  rfl

theorem simdLaneSInt_lane {e : Nat} (he : okE e = true) (v : BitVec 128) (i : Nat) :
    simdLaneSInt e (getSimdLane v e i) = ((laneN v e i).setWidth e).toInt := by
  unfold simdLaneSInt
  rw [simdLaneUInt_lane he, BitVec.toInt_eq_msb_cond, BitVec.msb_setWidth]
  have hpos := okE_pos he
  have hlt := laneN_lt v (okE_le he) i
  have hbit : (getSimdLane v e i).getLsbD (e - 1) = (laneN v e i).getLsbD (e - 1) := by
    rw [BitVec.getLsbD, BitVec.getLsbD, getSimdLane_laneN (okE_le he)]
  rw [hbit, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hlt]
  simp only [hpos, decide_true, Bool.true_and]
  split <;> simp [Nat.shiftLeft_eq]

end NoCompiler.A64.Rel
