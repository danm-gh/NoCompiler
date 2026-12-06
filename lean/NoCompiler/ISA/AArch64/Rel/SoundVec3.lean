import NoCompiler.ISA.AArch64.Rel.SoundVecOps

/-!
Three registers of the same arrangement (`simdThreeSame`): the bitwise operations and the
lane-wise `add`, `sub`, `mul`, `mla` and `mls` are upstream's.
-/
namespace NoCompiler.A64.Rel
open NoCompiler.Rel Arm64

theorem bv2_cases (x : BitVec 2) : x = 0#2 ∨ x = 1#2 ∨ x = 2#2 ∨ x = 3#2 := by
  have := x.isLt
  have h : x.toNat = 0 ∨ x.toNat = 1 ∨ x.toNat = 2 ∨ x.toNat = 3 := by omega
  rcases h with h | h | h | h
  · exact .inl (BitVec.eq_of_toNat_eq h)
  · exact .inr (.inl (BitVec.eq_of_toNat_eq h))
  · exact .inr (.inr (.inl (BitVec.eq_of_toNat_eq h)))
  · exact .inr (.inr (.inr (BitVec.eq_of_toNat_eq h)))

/-- Upstream's `truncQ`. -/
def tq (q : Bool) (X : BitVec 128) : BitVec 128 := if q then X else (X.truncate 64).zeroExtend 128

section
variable {ld : LdOp → Tm → Tm → Tm} {ρ : Env} {σ : Side} {s : Arm64.State} {p : Word}

theorem rdL_V (C : Ctx ld ρ σ s p) (r : BitVec 5) {e i : Nat} (he : okE e = true) (hi : i < 128 / e) :
    (rdL σ r.toNat e i).W ρ = laneN (s.readVReg128 r) e i := by
  rw [rdL_W C.rep.vrep r.isLt he hi, vreg_toNat]

theorem cov_tq (C : Ctx ld ρ σ s p) (rd : BitVec 5) {e : Nat} (he : okE e = true) (q : Bool)
    {f : Nat → Tm} {X : BitVec 128} (hf : ∀ i, i < 128 / e → (f i).W ρ = laneN X e i) :
    Cov ρ ((s.writeVReg128 rd (tq q X)).advancePC)
      (.next { wrV σ rd.toNat e (lowQ q e f) with pc := some (p + 4) }) := by
  apply cov_wrV C rd he
  intro i hi
  rw [lowQ_W]
  cases q
  · simp only [tq, Bool.false_eq_true, if_false, Bool.false_or, laneN_truncQ he hi]
    by_cases h : i < 64 / e <;> simp [h, hf i hi]
  · simp [tq, hf i hi]

/-- A lane loop's result written. -/
theorem cov_zip (C : Ctx ld ρ σ s p) (rd : BitVec 5) {e : Nat} (he : okE e = true) (q : Bool)
    {f : Nat → Tm} {vn vm : BitVec 128} {F : BitVec 128 → BitVec 128 → BitVec 128}
    (hf : ∀ i, i < 128 / e → (q || i < 64 / e) →
      (f i).W ρ = BitVec.ofNat 64 ((F (getSimdLane vn e i) (getSimdLane vm e i)).toNat % 2 ^ e)) :
    Cov ρ ((s.writeVReg128 rd (zipSimdLanes q e vn vm F)).advancePC)
      (.next { wrV σ rd.toNat e (lowQ q e f) with pc := some (p + 4) }) := by
  apply cov_wrV C rd he
  intro i hi
  rw [lowQ_W, laneN_zip he]
  cases q
  · by_cases h : i < 64 / e
    · simp [h, hf i hi (by simp [h])]
    · simp [h]
  · simp [hi, hf i hi rfl]

theorem lane_arg (C : Ctx ld ρ σ s p) (r : BitVec 5) {e i : Nat} (he : okE e = true) (hi : i < 128 / e) :
    LaneArg ρ e (rdL σ r.toNat e i) (getSimdLane (s.readVReg128 r) e i) :=
  laneArg_of he (rdL_V C r he hi)

/-! ## Bitwise -/

theorem cov_logic (C : Ctx ld ρ σ s p) (q u : Bool) (size : BitVec 2) (rm rn rd : BitVec 5) {σ' : Side}
    (hv : (match vlogicT u size (esOf (σ.regs (vL rn.toNat))) (.lit 0) (.lit 0) with
      | none => none
      | some _ => some (wrV σ rd.toNat (esOf (σ.regs (vL rn.toNat)))
          (lowQ q (esOf (σ.regs (vL rn.toNat))) fun i =>
            (vlogicT u size (esOf (σ.regs (vL rn.toNat))) (rdL σ rn.toNat (esOf (σ.regs (vL rn.toNat))) i)
              (rdL σ rm.toNat (esOf (σ.regs (vL rn.toNat))) i)).getD (.lit 0)))) = some σ') :
    Cov ρ (exec (.simdThreeSame q u size rm 3#5 rn rd) s) (.next { σ' with pc := some (p + 4) }) := by
  generalize hE : esOf (σ.regs (vL rn.toNat)) = e at hv
  have he : okE e = true := hE ▸ esOf_ok _
  have hn := fun i (hi : i < 128 / e) => rdL_V C rn he hi
  have hm := fun i (hi : i < 128 / e) => rdL_V C rm he hi
  rcases bv2_cases size with rfl | rfl | rfl | rfl <;> cases u <;>
    simp only [vlogicT, BitVec.toNat_ofNat, Nat.reduceMod, Option.some.injEq,
      Option.getD_some, reduceCtorEq] at hv <;> subst hv
  · rw [show exec (.simdThreeSame q false 0#2 rm 3#5 rn rd) s =
        (s.writeVReg128 rd (tq q (s.readVReg128 rn &&& s.readVReg128 rm))).advancePC by
        cases q <;> rfl]
    exact cov_tq C rd he q fun i hi => by
      rw [nf_W, Tm.W_rop, evalR, hn i hi, hm i hi, laneN_and]
  · rw [show exec (.simdThreeSame q true 0#2 rm 3#5 rn rd) s =
        (s.writeVReg128 rd (tq q (s.readVReg128 rn ^^^ s.readVReg128 rm))).advancePC by
        cases q <;> rfl]
    exact cov_tq C rd he q fun i hi => by
      rw [nf_W, Tm.W_rop, evalR, hn i hi, hm i hi, laneN_xor]
  · rw [show exec (.simdThreeSame q false 1#2 rm 3#5 rn rd) s =
        (s.writeVReg128 rd (tq q (s.readVReg128 rn &&& ~~~s.readVReg128 rm))).advancePC by
        cases q <;> rfl]
    exact cov_tq C rd he q fun i hi => by
      rw [nf_W, Tm.W_rop, evalR, hn i hi, laneN_not_W ρ he hi (hm i hi), laneN_and]
  · rw [show exec (.simdThreeSame q false 2#2 rm 3#5 rn rd) s =
        (s.writeVReg128 rd (tq q (s.readVReg128 rn ||| s.readVReg128 rm))).advancePC by
        cases q <;> rfl]
    exact cov_tq C rd he q fun i hi => by
      rw [nf_W, Tm.W_rop, evalR, hn i hi, hm i hi, laneN_or]
  · rw [show exec (.simdThreeSame q false 3#2 rm 3#5 rn rd) s =
        (s.writeVReg128 rd (tq q (s.readVReg128 rn ||| ~~~s.readVReg128 rm))).advancePC by
        cases q <;> rfl]
    exact cov_tq C rd he q fun i hi => by
      rw [nf_W, Tm.W_rop, evalR, hn i hi, laneN_not_W ρ he hi (hm i hi), laneN_or]

/-! ## Arithmetic -/

theorem okE_size (size : BitVec 2) : okE (8 <<< size.toNat) = true := by
  rcases bv2_cases size with rfl | rfl | rfl | rfl <;> decide

theorem exec_addsub (q u : Bool) (size : BitVec 2) (rm rn rd : BitVec 5) (s : Arm64.State)
    (hs : ¬ (size = 3#2 ∧ q = false)) :
    exec (.simdThreeSame q u size rm 0b10000#5 rn rd) s =
      (s.writeVReg128 rd (zipSimdLanes q (8 <<< size.toNat) (s.readVReg128 rn) (s.readVReg128 rm)
        (fun a b => if u then a - b else a + b))).advancePC := by
  rcases bv2_cases size with rfl | rfl | rfl | rfl <;> cases q <;> cases u <;>
    first | rfl | (exfalso; exact hs ⟨rfl, rfl⟩)

theorem exec_mla (q u : Bool) (size : BitVec 2) (rm rn rd : BitVec 5) (s : Arm64.State)
    (hs : size ≠ 3#2) :
    exec (.simdThreeSame q u size rm 0b10010#5 rn rd) s =
      (s.writeVReg128 rd (zipSimdLanes q (8 <<< size.toNat) (s.readVReg128 rd)
        (zipSimdLanes q (8 <<< size.toNat) (s.readVReg128 rn) (s.readVReg128 rm) (fun a b => a * b))
        (fun acc p => if u then acc - p else acc + p))).advancePC := by
  rcases bv2_cases size with rfl | rfl | rfl | rfl <;> cases q <;> cases u <;>
    first | rfl | (exfalso; exact hs rfl)

theorem exec_mul (q : Bool) (size : BitVec 2) (rm rn rd : BitVec 5) (s : Arm64.State)
    (hs : size ≠ 3#2) :
    exec (.simdThreeSame q false size rm 0b10011#5 rn rd) s =
      (s.writeVReg128 rd (zipSimdLanes q (8 <<< size.toNat) (s.readVReg128 rn) (s.readVReg128 rm)
        (fun a b => a * b))).advancePC := by
  rcases bv2_cases size with rfl | rfl | rfl | rfl <;> cases q <;>
    first | rfl | (exfalso; exact hs rfl)

theorem bv5_of_toNat {x : BitVec 5} {n : Nat} (h : x.toNat = n) (hn : n < 32) : x = BitVec.ofNat 5 n := by
  apply BitVec.eq_of_toNat_eq; simp [h, Nat.mod_eq_of_lt hn]

theorem cov_simdThreeSame (C : Ctx ld ρ σ s p) (q u : Bool) (size : BitVec 2) (rm : BitVec 5)
    (opc : BitVec 5) (rn rd : BitVec 5) :
    Cov ρ (exec (.simdThreeSame q u size rm opc rn rd) s)
      (step1 ld p (.simdThreeSame q u size rm opc rn rd) σ) := by
  simp only [step1]
  split
  · rename_i σ' hv
    unfold vThreeSame at hv
    split at hv
    · rename_i h3; subst h3; exact cov_logic C q u size rm rn rd hv
    split at hv
    · cases hv
    rename_i h3 hsz
    have he := okE_size size
    generalize hE : 8 <<< size.toNat = e at hv he
    simp only [] at hv
    split at hv
    · cases hv
    rename_i t ht
    have hn := fun i (hi : i < 128 / e) => lane_arg C rn he hi
    have hm := fun i (hi : i < 128 / e) => lane_arg C rm he hi
    have hd := fun i (hi : i < 128 / e) => lane_arg C rd he hi
    unfold varith3T at ht hv
    by_cases o16 : opc.toNat = 16
    · simp only [o16, if_true, Option.some.injEq, Option.getD_some] at hv
      subst hv
      rw [bv5_of_toNat o16 (by decide)] at hsz ⊢
      rw [exec_addsub q u size rm rn rd s (fun h => hsz ⟨h.1, .inl h.2⟩), hE]
      apply cov_zip C rd he q
      intro i hi _
      try simp (config := { decide := true }) only [ite_true, ite_false, Option.getD_some]
      rw [laneArg_mskT (okE_le he) (laneArg_rop (okE_le he) (hn i hi) (hm i hi) _
        (by cases u <;> simp))]
      cases u <;> rfl
    by_cases o18 : opc.toNat = 18
    · simp only [o16, o18, if_true, if_false, Option.some.injEq, Option.getD_some] at hv
      subst hv
      rw [bv5_of_toNat o18 (by decide)] at hsz ⊢
      rw [exec_mla q u size rm rn rd s (fun h => hsz ⟨h, .inr (by decide)⟩), hE]
      apply cov_zip C rd he q
      intro i hi hq
      simp (config := { decide := true }) only [ite_true, ite_false, Option.getD_some]
      have hP := laneN_zip he q (s.readVReg128 rn) (s.readVReg128 rm) (fun a b => a * b) i
      have hlt : i < (if q then 128 else 64) / e := by cases q <;> simp_all
      rw [if_pos hlt] at hP
      have hmul := laneArg_rop (okE_le he) (hn i hi) (hm i hi) .mul (by simp)
      simp only [reduceCtorEq, if_false] at hmul
      rw [laneArg_mskT (okE_le he) (laneArg_rop (okE_le he) (hd i hi)
        (laneArg_getSimdLane he hP hmul) _ (by cases u <;> simp))]
      cases u <;> rfl
    by_cases o19 : opc.toNat = 19 ∧ u = false
    · obtain ⟨o19, rfl⟩ := o19
      simp only [o16, o18, o19, if_true, if_false, and_self, Option.some.injEq, Option.getD_some] at hv
      subst hv
      rw [bv5_of_toNat o19 (by decide)] at hsz ⊢
      rw [exec_mul q size rm rn rd s (fun h => hsz ⟨h, .inr (by decide)⟩), hE]
      apply cov_zip C rd he q
      intro i hi _
      simp (config := { decide := true }) only [ite_true, ite_false, Option.getD_some]
      rw [laneArg_mskT (okE_le he) (laneArg_rop (okE_le he) (hn i hi) (hm i hi) .mul (by simp))]
      rfl
    · simp only [o16, o18, o19, if_false] at ht; cases ht
  · trivial

end

end NoCompiler.A64.Rel
