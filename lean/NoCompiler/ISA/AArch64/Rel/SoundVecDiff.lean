import NoCompiler.ISA.AArch64.Rel.SoundVecInt
import NoCompiler.ISA.AArch64.Rel.SoundVec3

/-!
Three registers of different arrangements (`simdThreeDiff`): the widening `saddl`, `saddw`,
`ssubl`, `ssubw`, `smlal`, `smlsl`, `smull` and their unsigned forms are upstream's
`evalSimdThreeDiff`, lane by lane as integers.
-/
namespace NoCompiler.A64.Rel
open NoCompiler.Rel Arm64

/-- The upper half's lanes: lanes past the low 64 bits. -/
theorem laneN_shr64 {e : Nat} (he : okE e = true) (v : BitVec 128) (i : Nat) :
    laneN (v >>> 64) e i = laneN v e (i + 64 / e) := by
  apply laneN_ext; intro j hj
  rw [laneN_getLsbD' _ _ _ _ hj, BitVec.getLsbD_ushiftRight]
  have : 64 + (j + e * i) = j + e * (i + 64 / e) := by
    rcases okE_cases he with rfl | rfl | rfl | rfl <;> omega
  rw [this]

/-- Upstream's narrow and wide integer lanes. -/
def nV (u : Bool) (e : Nat) (v : BitVec 128) (i : Nat) : Int :=
  if u then simdLaneUInt e (getSimdLane v e i) else simdLaneSInt e (getSimdLane v e i)

/-- The integer of each opcode, from the wide destination and first lanes and the narrow ones. -/
def diffI (opc : Nat) (D W N M : Int) : Int :=
  match opc with
  | 0 => N + M | 1 => W + M | 2 => N - M | 3 => W - M | 8 => D + N * M | 10 => D - N * M
  | _ => N * M

/-- Upstream's lane integer of each opcode. -/
def diffV (opc : Nat) (u : Bool) (e : Nat) (q : Bool) (vd vn vm : BitVec 128) (i : Nat) : Int :=
  diffI opc (nV u (2 * e) vd i) (nV u (2 * e) vn i) (nV u e (if q then vn >>> 64 else vn) i)
    (nV u e (if q then vm >>> 64 else vm) i)

theorem diffT_some {opc : Nat} {t : Tm} (h : diffT opc (.lit 0) (.lit 0) (.lit 0) (.lit 0) = some t) :
    opc = 0 ∨ opc = 1 ∨ opc = 2 ∨ opc = 3 ∨ opc = 8 ∨ opc = 10 ∨ opc = 12 := by
  unfold diffT at h; split at h <;> simp_all

theorem evalSimdThreeDiff_fold {opc : BitVec 4} (q u : Bool) (size : BitVec 2) (vd vn vm : BitVec 128)
    (ho : opc.toNat = 0 ∨ opc.toNat = 1 ∨ opc.toNat = 2 ∨ opc.toNat = 3 ∨ opc.toNat = 8 ∨
      opc.toNat = 10 ∨ opc.toNat = 12) :
    evalSimdThreeDiff q u size opc vd vn vm =
      (List.range (64 / (8 <<< size.toNat))).foldl (fun acc i => acc |||
        (intToSimdLane (2 * (8 <<< size.toNat)) (diffV opc.toNat u (8 <<< size.toNat) q vd vn vm i)
          <<< (i * (2 * (8 <<< size.toNat))))) 0#128 := by
  have hop : ∀ n, n < 16 → opc.toNat = n → opc = BitVec.ofNat 4 n := fun n hn h => by
    apply BitVec.eq_of_toNat_eq; simp [h, Nat.mod_eq_of_lt hn]
  rcases ho with h | h | h | h | h | h | h <;> rw [hop _ (by decide) h] <;> rfl

theorem fold_pack (w : Nat) (g : Nat → Int) (n : Nat) :
    (List.range n).foldl (fun acc i => acc ||| (intToSimdLane w (g i) <<< (i * w))) 0#128 =
      pack w (fun i => intToSimdLane w (g i)) n := by
  unfold pack packStep
  rw [List.range_eq_range']
  congr 1
  funext acc i
  simp [intToSimdLane, BitVec.and_assoc]

section
variable {ld : LdOp → Tm → Tm → Tm} {ρ : Env} {σ : Side} {s : Arm64.State} {p : Word}

/-- A lane read and extended as upstream's integer. -/
theorem iarg_lane (C : Ctx ld ρ σ s p) (r : BitVec 5) (u : Bool) {e w : Nat} (he : okE e = true)
    (hw : w ≤ 64) {i : Nat} (hi : i < 128 / e) {v : BitVec 128} {k : Nat}
    (hv : laneN v e k = laneN (s.readVReg128 r) e i) :
    IArg ρ w (if u then rdL σ r.toNat e i else sxT e (rdL σ r.toNat e i)) (nV u e v k) := by
  have hl := rdL_V C r he hi
  unfold nV
  cases u
  · simp only [Bool.false_eq_true, if_false]
    rw [simdLaneSInt_lane he, hv, ← hl]
    exact iarg_sx hw he _
  · simp only [if_true]
    rw [simdLaneUInt_lane he, hv]
    exact iarg_zx (by rw [hl])

theorem iarg_diffT {ρ : Env} {w : Nat} (hw : w ≤ 64) {opc : Nat} {t d wd n m : Tm} {D W N M : Int}
    (h : diffT opc (.lit 0) (.lit 0) (.lit 0) (.lit 0) = some t)
    (hd : IArg ρ w d D) (hwd : IArg ρ w wd W) (hn : IArg ρ w n N) (hm : IArg ρ w m M) :
    IArg ρ w ((diffT opc d wd n m).getD (.lit 0)) (diffI opc D W N M) := by
  rcases diffT_some h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [diffT, diffI, Option.getD_some]
  · exact (iarg_rop hw hn hm).1
  · exact (iarg_rop hw hwd hm).1
  · exact (iarg_rop hw hn hm).2.1
  · exact (iarg_rop hw hwd hm).2.1
  · exact (iarg_rop hw hd (iarg_rop hw hn hm).2.2).1
  · exact (iarg_rop hw hd (iarg_rop hw hn hm).2.2).2.1
  · exact (iarg_rop hw hn hm).2.2

theorem cov_simdThreeDiff (C : Ctx ld ρ σ s p) (q u : Bool) (size : BitVec 2) (rm : BitVec 5)
    (opc : BitVec 4) (rn rd : BitVec 5) :
    Cov ρ (exec (.simdThreeDiff q u size rm opc rn rd) s)
      (step1 ld p (.simdThreeDiff q u size rm opc rn rd) σ) := by
  simp only [step1]
  split
  · rename_i σ' hv
    unfold vThreeDiff at hv
    split at hv
    · cases hv
    rename_i hsz
    simp only [] at hv
    split at hv
    · cases hv
    rename_i t ht
    simp only [Option.some.injEq] at hv
    subst hv
    have ho := diffT_some ht
    have hsz' : ¬ size.toNat = 3 := fun h => hsz (BitVec.eq_of_toNat_eq h)
    have hvalid : validSimdThreeDiff size opc = true := by
      unfold validSimdThreeDiff
      have h1 : (size != 3#2) = true := by simp [hsz]
      rw [h1, Bool.true_and]
      rcases ho with h | h | h | h | h | h | h <;> simp [BitVec.le_def, h, ← BitVec.toNat_inj]
    rw [show exec (.simdThreeDiff q u size rm opc rn rd) s = (s.writeVReg128 rd
        (evalSimdThreeDiff q u size opc (s.readVReg128 rd) (s.readVReg128 rn) (s.readVReg128 rm))).advancePC by
        simp [A64.exec, execInstWithSvc, hvalid]]
    have he := okE_size size
    have he3 : 8 <<< size.toNat ≤ 32 := by
      rcases bv2_cases size with rfl | rfl | rfl | rfl <;> simp_all
    generalize hE : 8 <<< size.toNat = e at he he3
    have hw : okE (2 * e) = true := by
      rcases okE_cases he with rfl | rfl | rfl | rfl <;> first | decide | omega
    rw [evalSimdThreeDiff_fold q u size _ _ _ ho, hE, fold_pack]
    refine cov_wrV C rd hw ?_
    intro i hi
    have hn : 64 / e * (2 * e) ≤ 128 := by rcases okE_cases he with rfl | rfl | rfl | rfl <;> omega
    have hlt : i < 64 / e := by
      rcases okE_cases he with rfl | rfl | rfl | rfl <;> simp at hi ⊢ <;> omega
    rw [laneN_pack (okE_pos hw) (okE_le hw) _ hn, if_pos hlt]
    have hio : i + (if q then 64 / e else 0) < 128 / e := by
      cases q <;> rcases okE_cases he with rfl | rfl | rfl | rfl <;> simp at hi ⊢ <;> omega
    have hiw : i < 128 / (2 * e) := hi
    have hhalf : ∀ v : BitVec 128,
        laneN (if q then v >>> 64 else v) e i = laneN v e (i + if q then 64 / e else 0) := by
      intro v; cases q
      · simp
      · simp [laneN_shr64 he]
    apply iarg_mskT (okE_le hw)
    have := iarg_diffT (ρ := ρ) (okE_le hw) ht
      (iarg_lane C rd u hw (okE_le hw) hiw (v := s.readVReg128 rd) rfl)
      (iarg_lane C rn u hw (okE_le hw) hiw (v := s.readVReg128 rn) rfl)
      (iarg_lane C rn u he (okE_le hw) hio (hhalf _))
      (iarg_lane C rm u he (okE_le hw) hio (hhalf _))
    exact this
  · trivial

end

end NoCompiler.A64.Rel
