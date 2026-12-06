import NoCompiler.ISA.AArch64.Rel.SoundVecShift
import NoCompiler.ISA.AArch64.Ext.Lemmas

/-!
Dot product (`SDOT`/`UDOT`, the extension layer's `Ext/Dot.lean`): `vDot`'s lanes are
`Ext.Dot.result`'s.
-/
namespace NoCompiler.A64.Rel
open NoCompiler.Rel Arm64

theorem laneN_byte (v : BitVec 128) (k : Nat) : laneN v 8 k = (Ext.Dot.byte v k).setWidth 64 := by
  apply BitVec.eq_of_toNat_eq
  simp [laneN, Ext.Dot.byte, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]

theorem laneN_word (v : BitVec 128) (e : Nat) : laneN v 32 e = (v.extractLsb' (32 * e) 32).setWidth 64 := by
  apply BitVec.eq_of_toNat_eq
  simp [laneN, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]

/-- The lanes of `Ext.Dot.result`. -/
theorem laneN_result (d : Ext.Dot.Instr) (n m D : BitVec 128) {e : Nat} (he : e < 4) :
    laneN (Ext.Dot.result d n m D) 32 e =
      if e < (if d.q then 4 else 2) then (Ext.Dot.lane d n m D e).setWidth 64 else 0 := by
  have h0 := (Ext.Dot.lane d n m D 0).isLt
  have h1 := (Ext.Dot.lane d n m D 1).isLt
  have h2 := (Ext.Dot.lane d n m D 2).isLt
  have h3 := (Ext.Dot.lane d n m D 3).isLt
  have hs : ∀ x : BitVec 32, (x.setWidth 64).toNat = x.toNat := fun x => by
    simp [BitVec.toNat_setWidth]; have := x.isLt; omega
  unfold Ext.Dot.result
  apply BitVec.eq_of_toNat_eq
  cases hq : d.q <;> simp only [laneN, toNat_app, hq, if_true, Bool.false_eq_true, if_false,
      hs, BitVec.toNat_ofNat, BitVec.toNat_zero] <;>
    rcases (show e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 by omega) with rfl | rfl | rfl | rfl <;>
    simp only [Nat.reducePow, Nat.reduceMul, Nat.pow_zero, Nat.div_one, Nat.reduceLT, if_true,
      if_false, Nat.zero_mod, BitVec.toNat_zero, hs, Nat.zero_add, show (0 : Word).toNat = 0 from rfl] <;> omega

section
variable {ld : LdOp → Tm → Tm → Tm} {ρ : Env} {σ : Side} {s : Arm64.State} {p : Word}

theorem iarg_byte (C : Ctx ld ρ σ s p) (u : Bool) (r : BitVec 5) {k : Nat} (hk : k < 16) :
    IArg ρ 32 (dotX u (rdL σ r.toNat 8 k)) (Ext.Dot.int8 u (Ext.Dot.byte (s.readVReg128 r) k)) := by
  have hl := rdL_V C r (e := 8) (by decide) (by simpa using hk)
  unfold dotX Ext.Dot.int8
  cases u
  · simp only [Bool.false_eq_true, if_false]
    have h := iarg_sx (ρ := ρ) (w := 32) (by decide) (show okE 8 = true by decide) (rdL σ r.toNat 8 k)
    rw [hl, laneN_byte] at h
    simpa [BitVec.setWidth_setWidth_of_le] using h
  · simp only [if_true]
    apply iarg_zx
    rw [hl, laneN_byte]; simp [BitVec.toNat_setWidth]
    have := (Ext.Dot.byte (s.readVReg128 r) k).isLt; omega

theorem cov_dot (C : Ctx ld ρ σ s p) (d : Ext.Dot.Instr) :
    Cov ρ (Ext.Dot.exec d s) (.next { vDot σ d with pc := some (p + 4) }) := by
  unfold Ext.Dot.exec
  apply cov_wrV C d.rd (by decide)
  intro e he
  have he4 : e < 4 := by simpa using he
  rw [laneN_result d _ _ _ he4]
  show (if e < (if d.q then 4 else 2) then dotLane σ d e else .lit 0).W ρ = _
  by_cases hq : e < (if d.q then 4 else 2)
  · rw [if_pos hq, if_pos hq]
    have hj : (match d.index with | none => 4 * e | some x => 4 * x.val) + 3 < 16 := by
      split
      · cases hqq : d.q <;> simp [hqq] at hq <;> omega
      · rename_i x _; have := x.isLt; omega
    have hb := fun k (hk : k < 4) => iarg_byte C d.unsigned d.rn (k := 4 * e + k) (by omega)
    have hm := fun k (hk : k < 4) => iarg_byte C d.unsigned d.rm
      (k := (match d.index with | none => 4 * e | some x => 4 * x.val) + k) (by omega)
    have hp := fun k (hk : k < 4) => (iarg_rop (by decide) (hb k hk) (hm k hk)).2.2
    have hD : IArg ρ 32 (rdL σ d.rd.toNat 32 e) ((s.readVReg128 d.rd).extractLsb' (32 * e) 32).toNat := by
      apply iarg_zx; rw [rdL_V C d.rd (by decide) he, laneN_word]; simp [BitVec.toNat_setWidth]
      have := ((s.readVReg128 d.rd).extractLsb' (32 * e) 32).isLt; omega
    have hsum := (iarg_rop (by decide) hD (iarg_rop (by decide) (iarg_rop (by decide)
      (iarg_rop (by decide) (hp 0 (by decide)) (hp 1 (by decide))).1 (hp 2 (by decide))).1
      (hp 3 (by decide))).1).1
    have key : ∀ {T : Tm} {V : Int}, IArg ρ 32 T V → (mskT 32 T).W ρ = (BitVec.ofInt 32 V).setWidth 64 := by
      intro T V h
      rw [mskT_W ρ (by decide)]
      unfold IArg at h
      apply BitVec.eq_of_toNat_eq
      have h2 := congrArg BitVec.toNat h
      simp only [BitVec.toNat_setWidth] at h2
      simp only [BitVec.toNat_ofNat, BitVec.toNat_setWidth, h2]
    refine (key hsum).trans ?_
    congr 1
    unfold Ext.Dot.lane
    dsimp only
    rw [BitVec.ofInt_add, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rfl
  · rw [if_neg hq, if_neg hq]; rfl

end

end NoCompiler.A64.Rel
