import NoCompiler.ISA.AArch64.Rel.SoundVecDiff

/-!
Across lanes (`simdAcrossLanes`): `addv`, `saddlv` and `uaddlv`, the sum of the lanes (each
sign-extended for `saddlv`) in lane 0, are upstream's.
-/
namespace NoCompiler.A64.Rel
open NoCompiler.Rel Arm64

/-- Upstream's sum of the lanes, each sign-extended when `sx`. -/
def accS (e : Nat) (sx : Bool) (vn : BitVec 128) (n : Nat) : BitVec 128 :=
  (List.range' 0 n).foldl (fun acc i =>
    acc + (if sx && (getSimdLane vn e i &&& (1#128 <<< (e - 1))) != 0#128 then
      getSimdLane vn e i ||| ~~~(lmask e) else getSimdLane vn e i)) 0#128

theorem exec_across (s : Arm64.State) (q u : Bool) (size : BitVec 2) (opc rn rd : BitVec 5)
    (hs : ¬ (size = 3#2 ∨ (size = 2#2 ∧ q = false))) (ho : opc = 0b00011#5 ∨ (u = false ∧ opc = 0b11011#5)) :
    exec (.simdAcrossLanes q u size opc rn rd) s =
      (s.writeVReg128 rd (accS (8 <<< size.toNat) (decide (opc = 0b00011#5) && !u) (s.readVReg128 rn)
        ((if q then 128 else 64) / (8 <<< size.toNat)) &&&
        lmask (if opc = 0b00011#5 then 2 * (8 <<< size.toNat) else 8 <<< size.toNat))).advancePC := by
  rcases bv2_cases size with rfl | rfl | rfl | rfl <;> cases q <;> simp at hs <;>
    rcases ho with rfl | ⟨rfl, rfl⟩ <;> (try cases u) <;>
    simp [A64.exec, execInstWithSvc, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
      accS, getSimdLane, lmask]

/-- The lanes of the sum: lane 0 its low bits, the others zero. -/
theorem laneN_and_lmask {o : Nat} (ho : okE o = true) (X : BitVec 128) (i : Nat) :
    laneN (X &&& lmask o) o i = if i = 0 then BitVec.ofNat 64 (X.toNat % 2 ^ o) else 0 := by
  have hlt : o < 128 := by have := okE_le ho; omega
  split
  · rename_i h; subst h
    simp only [laneN, Nat.mul_zero, Nat.pow_zero, Nat.div_one, BitVec.toNat_and, lmask_toNat hlt,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod]
  · rename_i h
    apply laneN_ext; intro j hj
    rw [BitVec.getLsbD_and, lmask_getLsbD hlt]
    have : ¬ j + o * i < o := by
      have : o ≤ o * i := Nat.le_mul_of_pos_right o (by omega)
      omega
    simp [this]

theorem laneArg_of' {ρ : Env} {e o : Nat} (he : okE e = true) (ho : o ≤ 64) {t : Tm} {v : BitVec 128}
    {i : Nat} (h : t.W ρ = laneN v e i) : LaneArg ρ o t (getSimdLane v e i) :=
  setWidth_of_toNat ho (by rw [h, getSimdLane_laneN (okE_le he)])

theorem laneArg_sum {ρ : Env} {o : Nat} (ho : o ≤ 64) {f : Nat → Tm} {g : Nat → BitVec 128} :
    ∀ n, (∀ i, i < n → LaneArg ρ o (f i) (g i)) →
      LaneArg ρ o (lsumT f n) ((List.range' 0 n).foldl (fun acc i => acc + g i) 0#128)
  | 0, _ => by unfold LaneArg; simp [lsumT, Tm.W_lit]
  | n + 1, hf => by
    rw [List.range'_concat, List.foldl_append]
    have := laneArg_rop ho (laneArg_sum ho n (fun i hi => hf i (by omega))) (hf n (by omega)) .add (by simp)
    simpa [lsumT] using this

theorem and_shift_ne (x : BitVec 128) {k : Nat} (hk : k < 128) :
    ((x &&& (1#128 <<< k)) != 0#128) = x.getLsbD k := by
  cases h : x.getLsbD k
  · simp only [bne_eq_false_iff_eq]
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_one, BitVec.getLsbD_zero]
    by_cases e : j = k
    · subst e; simp [h]
    · simp; intro _ _ _; omega
  · simp only [bne_iff_ne, ne_eq]
    intro h0
    have h1 : (x &&& (1#128 <<< k)).getLsbD k = true := by
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_one, h]; simp [hk]
    rw [h0] at h1; simp at h1

/-- A lane sign-extended as upstream does it, at `2e` bits: `sxT`'s. -/
theorem laneArg_sx {ρ : Env} {e : Nat} (he : okE e = true) (he32 : e ≤ 32) {t : Tm} {v : BitVec 128}
    {i : Nat} (h : t.W ρ = laneN v e i) :
    LaneArg ρ (2 * e) (sxT e t)
      (if (getSimdLane v e i &&& (1#128 <<< (e - 1))) != 0#128 then
        getSimdLane v e i ||| ~~~(lmask e) else getSimdLane v e i) := by
  have hpos := okE_pos he
  have hlt : e < 128 := by omega
  have hG : ∀ k, (getSimdLane v e i).getLsbD k = (laneN v e i).getLsbD k := by
    intro k; rw [BitVec.getLsbD, BitVec.getLsbD, getSimdLane_laneN (okE_le he)]
  have hhi : ∀ k, e ≤ k → (laneN v e i).getLsbD k = false := by
    intro k hk; rw [laneN_getLsbD]; simp [show ¬ k < e by omega]
  rw [and_shift_ne _ (by omega), hG]
  unfold LaneArg
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  rw [sxT_W ρ he, h, BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend,
    BitVec.msb_setWidth, BitVec.getLsbD_setWidth]
  generalize hL : laneN v e i = L at hhi hG
  have hj64 : j < 64 := by omega
  by_cases hsgn : L.getLsbD (e - 1) = true
  · rw [if_pos hsgn]
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_not, lmask_getLsbD hlt, hG]
    by_cases hje : j < e
    · simp [hje, hj64, show j < 128 by omega]
    · simp [hje, hj64, show j < 128 by omega, hpos, hsgn, show e - 1 < 64 by omega]
  · rw [if_neg hsgn]
    simp only [hG]
    by_cases hje : j < e
    · simp [hje, hj64]
    · simp only [Bool.not_eq_true] at hsgn
      have h2 := hhi j (by omega)
      rw [BitVec.getLsbD_eq_getElem hj64] at h2
      simp [hje, hj64, hpos, hsgn, h2]

section
variable {ld : LdOp → Tm → Tm → Tm} {ρ : Env} {σ : Side} {s : Arm64.State} {p : Word}

theorem cov_simdAcrossLanes (C : Ctx ld ρ σ s p) (q u : Bool) (size : BitVec 2) (opc : BitVec 5)
    (rn rd : BitVec 5) :
    Cov ρ (exec (.simdAcrossLanes q u size opc rn rd) s)
      (step1 ld p (.simdAcrossLanes q u size opc rn rd) σ) := by
  simp only [step1]
  split
  · rename_i σ' hv
    unfold vAcross at hv
    split at hv
    · cases hv
    rename_i hs
    simp only [] at hv
    split at hv
    · cases hv
    rename_i hl
    simp only [Option.some.injEq] at hv
    subst hv
    have ho : opc = 0b00011#5 ∨ (u = false ∧ opc = 0b11011#5) := by
      by_cases h : opc = 0b00011#5
      · exact .inl h
      · simp [h] at hl; exact .inr hl
    rw [exec_across s q u size opc rn rd hs ho]
    have he := okE_size size
    have hsz : 8 <<< size.toNat ≤ 32 := by
      rcases bv2_cases size with rfl | rfl | rfl | rfl <;> simp_all
    generalize 8 <<< size.toNat = e at he hsz ⊢
    have hlong : okE (if opc = 0b00011#5 then 2 * e else e) = true := by
      split
      · rcases okE_cases he with rfl | rfl | rfl | rfl <;> first | decide | omega
      · exact he
    have hdec : (decide (opc = 0b00011#5) = true) = (opc = 0b00011#5) := by simp
    simp only [hdec]
    generalize ho' : (if opc = 0b00011#5 then 2 * e else e) = o at hlong ⊢
    apply cov_wrV C rd hlong
    intro i hi
    rw [laneN_and_lmask hlong]
    split
    · apply laneArg_mskT (okE_le hlong)
      apply laneArg_sum (okE_le hlong)
      intro k hkn
      have hk : k < 128 / e := by
        cases q <;> rcases okE_cases he with rfl | rfl | rfl | rfl <;> simp at hkn ⊢ <;> omega
      have hrd := rdL_V C rn he hk
      by_cases hsx : opc = 0b00011#5 ∧ u = false
      · obtain ⟨h1, h2⟩ := hsx
        subst h2
        simp only [h1, if_true, Bool.not_false, Bool.and_true, decide_true, Bool.true_and] at ho' ⊢
        subst ho'
        exact laneArg_sx he hsz hrd
      · have : (decide (opc = 0b00011#5) && !u) = false := by
          cases u <;> simp_all
        simp only [this, Bool.false_and, Bool.false_eq_true, if_false]
        have hle : e ≤ o := by subst ho'; split <;> omega
        exact laneArg_of' he (okE_le hlong) hrd
    · rfl
  · trivial

end

end NoCompiler.A64.Rel
