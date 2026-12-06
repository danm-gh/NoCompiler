import NoCompiler.Armv7em.Lower.Shift
namespace NoCompiler.Armv7em.Lower
open NoCompiler.Shared

private def shiftAmount (r : Reg4) : VExp 32 Reg :=
  .bin .and (readReg r) (.lit 255#32)

private def bitAt (x index : VExp 32 Reg) : CExp 32 Reg :=
  .eq (.bin .and (.bin .lshr x index) (.lit 1#32)) (.lit 1#32)

private theorem bitAt_sound (m : MState 32 Reg Aux) (x index : VExp 32 Reg) :
    (bitAt x index).eval m = (x.eval m).getLsbD (index.eval m).toNat := by
  simp only [bitAt, CExp.eval, VExp.eval, BinOp.eval]
  rw [BitVec.and_one_eq_setWidth_ofBool_getLsbD, BitVec.getLsbD_ushiftRight]
  cases (x.eval m).getLsbD (index.eval m).toNat <;> rfl

private def smallShift (st : ShiftType) (x amount : VExp 32 Reg) :
    VExp 32 Reg × CExp 32 Reg :=
  match st with
  | .lsl => (.bin .shl x amount, bitAt x (.bin .sub (.lit 32) amount))
  | .lsr => (.bin .lshr x amount, bitAt x (.bin .sub amount (.lit 1)))
  | .asr => (.bin .ashr x amount, bitAt x (.bin .sub amount (.lit 1)))
  | .ror =>
    let m := VExp.bin .and amount (.lit 31)
    let rotated := VExp.bin .or (.bin .lshr x m) (.bin .shl x (.bin .sub (.lit 32) m))
    (rotated, bitSet rotated 31)

private def largeShift (st : ShiftType) (x : VExp 32 Reg) (exact32 : Bool) :
    VExp 32 Reg × CExp 32 Reg :=
  match st with
  | .lsl => (.lit 0, if exact32 then bitSet x 0 else .not .tt)
  | .lsr => (.lit 0, if exact32 then bitSet x 31 else .not .tt)
  | .asr => (.bin .ashr x (.lit 31), bitSet x 31)
  | .ror => smallShift .ror x (.lit 32)

def registerShift (st : ShiftType) (rd rn rm : Reg4) (sf sup : Bool) (width : Nat) : List Op :=
  let x := readReg rn
  let a := shiftAmount rm
  let write (p : VExp 32 Reg × CExp 32 Reg) := writeWithCarry rd p.1 p.2 sf sup width
  let shift := if st = .ror then write (smallShift st x a) else
    [.ite (.ult a (.lit 32)) (write (smallShift st x a))
      [.ite (.eq a (.lit 32)) (write (largeShift st x true)) (write (largeShift st x false))]]
  [.ite (.eq a (.lit 0)) (write (x, .flag .c)) shift]

private theorem StableOperand.bin {s : State} {a b : VExp 32 Reg}
    (ha : StableOperand s a) (hb : StableOperand s b) (op : BinOp) : StableOperand s (.bin op a b) := by
  intro scratch flags
  simp only [VExp.eval, ha scratch flags, hb scratch flags]

private theorem StableOperand.lit (s : State) (a : Word32) : StableOperand s (.lit a) := fun _ _ => rfl

private theorem smallShift_stable (st : ShiftType) (s : State) (x amount : VExp 32 Reg)
    (hx : StableOperand s x) (ha : StableOperand s amount) :
    StableOperand s (smallShift st x amount).1 := by
  cases st <;> change StableOperand s _ <;> repeat' first | apply StableOperand.bin | apply StableOperand.lit | exact hx | exact ha

private theorem largeShift_stable (st : ShiftType) (s : State) (x : VExp 32 Reg) (exact32 : Bool)
    (hx : StableOperand s x) : StableOperand s (largeShift st x exact32).1 := by
  cases st <;> first | exact StableOperand.lit _ _ | exact hx.bin (StableOperand.lit _ _) _ |
    exact smallShift_stable _ _ _ _ hx (StableOperand.lit _ _)

private theorem moveScratch_flagC (s : State) (k : Word32) :
    (CExp.flag .c : CExp 32 Reg).eval ((view s).setReg none k) = s.flagC := rfl

private theorem bitSet_stableCarry (s : State) (x : VExp 32 Reg) (i : Nat)
    (hx : StableOperand s x) (hi : i < 2 ^ 32) (k : Word32) :
    (bitSet x i).eval ((view s).setReg none k) = (bitSet x i).eval (view s) := by
  rw [bitSet_sound _ _ _ hi, bitSet_sound _ _ _ hi]
  exact congrArg (fun v : Word32 => v.getLsbD i) (hx k (view s).flags)

private theorem bitAt_stableCarry (s : State) (x index : VExp 32 Reg)
    (hx : StableOperand s x) (hi : StableOperand s index) (k : Word32) :
    (bitAt x index).eval ((view s).setReg none k) = (bitAt x index).eval (view s) := by
  rw [bitAt_sound, bitAt_sound]
  have hx' : x.eval ((view s).setReg none k) = x.eval (view s) := hx k (view s).flags
  have hi' : index.eval ((view s).setReg none k) = index.eval (view s) := hi k (view s).flags
  rw [hx', hi']

private theorem smallShift_stableCarry (st : ShiftType) (s : State) (x amount : VExp 32 Reg)
    (hx : StableOperand s x) (ha : StableOperand s amount) (k : Word32) :
    (smallShift st x amount).2.eval ((view s).setReg none k) = (smallShift st x amount).2.eval (view s) := by
  cases st
  · exact bitAt_stableCarry _ _ _ hx ((StableOperand.lit _ _).bin ha _) k
  · exact bitAt_stableCarry _ _ _ hx (ha.bin (StableOperand.lit _ _) _) k
  · exact bitAt_stableCarry _ _ _ hx (ha.bin (StableOperand.lit _ _) _) k
  · exact bitSet_stableCarry _ _ _ (smallShift_stable .ror _ _ _ hx ha) (by decide) k

private theorem largeShift_stableCarry (st : ShiftType) (s : State) (x : VExp 32 Reg) (exact32 : Bool)
    (hx : StableOperand s x) (k : Word32) :
    (largeShift st x exact32).2.eval ((view s).setReg none k) = (largeShift st x exact32).2.eval (view s) := by
  cases st <;> cases exact32 <;> first | rfl |
    exact bitSet_stableCarry _ _ _ hx (by decide) k |
    exact smallShift_stableCarry _ _ _ _ hx (StableOperand.lit _ _) k

private theorem nat_sub_eq (a b : Word32) (h : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat :=
  BitVec.toNat_sub_of_le (show b ≤ a from h)

private theorem shiftAmount_nat (s : State) (rm : Reg4) :
    ((shiftAmount rm).eval (view s)).toNat = (s.reg rm).toNat &&& 255 := by
  simp [shiftAmount, VExp.eval, BinOp.eval, evalReadReg, BitVec.toNat_and]

private theorem mod32_amount (a : Word32) :
    (a &&& 31#32).toNat = a.toNat % 32 := by
  rw [BitVec.toNat_and, show (31#32).toNat = 2 ^ 5 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

private theorem smallShift_correct (st : ShiftType) (m : MState 32 Reg Aux)
    (x amount : VExp 32 Reg) (h0 : (amount.eval m).toNat ≠ 0)
    (hrange : st ≠ .ror → (amount.eval m).toNat < 32) :
    let p := smallShift st x amount
    (p.1.eval m, p.2.eval m) = shiftC (x.eval m) st (amount.eval m).toNat m.flags.c := by
  let a := amount.eval m
  change a.toNat ≠ 0 at h0
  have hzero : (a.toNat == 0) = false := beq_false_of_ne h0
  have hlow : (a - 1#32).toNat = a.toNat - 1 := nat_sub_eq a 1 (by change 1 ≤ a.toNat; omega)
  cases st with
  | lsl =>
    have hlt : a.toNat < 32 := hrange (by decide)
    have hsub : (32#32 - a).toNat = 32 - a.toNat := nat_sub_eq 32 a (by change a.toNat ≤ 32; omega)
    simp only [smallShift, bitAt_sound, VExp.eval, BinOp.eval, shiftC, hzero, hlt, Bool.false_eq_true,
      ↓reduceIte]
    change (x.eval m <<< a.toNat, (x.eval m).getLsbD (32#32 - a).toNat) = _
    rw [hsub]
    simp only [a] at hzero hlt
    simp [hzero, hlt, a]
  | lsr =>
    have hlt := hrange (by decide)
    simp [smallShift, bitAt_sound, VExp.eval, BinOp.eval, shiftC, h0, hzero, hlow, hlt, a] at *
  | asr =>
    have hlt := hrange (by decide)
    simp [smallShift, bitAt_sound, VExp.eval, BinOp.eval, shiftC, h0, hzero, hlow, hlt, a] at *
  | ror =>
    have hmod : (a &&& 31#32).toNat < 32 := by rw [mod32_amount]; exact Nat.mod_lt _ (by decide)
    have hsub : (32#32 - (a &&& 31#32)).toNat = 32 - (a &&& 31#32).toNat :=
      nat_sub_eq 32 _ (by change (a &&& 31#32).toNat ≤ 32; omega)
    have hmask : a.toNat &&& 31 = a.toNat % 32 := mod32_amount _
    simp only [a] at hmask
    by_cases hm : a.toNat % 32 = 0
    · simp [smallShift, bitSet_sound, VExp.eval, BinOp.eval, shiftC, h0, hzero, hsub,
        mod32_amount, hmask, hm, BitVec.msb_eq_getLsbD_last, a]
    · simp [smallShift, bitSet_sound, VExp.eval, BinOp.eval, shiftC, h0, hzero, hsub,
        mod32_amount, hmask, hm, BitVec.msb_eq_getLsbD_last, a]

private theorem largeShift_correct (st : ShiftType) (m : MState 32 Reg Aux)
    (x : VExp 32 Reg) (n : Nat) (h : 32 ≤ n) (hn : st ≠ .ror) :
    let p := largeShift st x (n == 32)
    (p.1.eval m, p.2.eval m) = shiftC (x.eval m) st n m.flags.c := by
  have h0 : n ≠ 0 := by omega
  have hlt : ¬n < 32 := by omega
  by_cases h32 : n = 32 <;>
  cases st <;>
    simp [largeShift, shiftC, h0, hlt, h32, hn, VExp.eval, CExp.eval, BinOp.eval, bitSet_sound,
      asr31, BitVec.msb_eq_getLsbD_last] <;> exact (hn rfl).elim

theorem registerShift_run (prof : Profile) (st : ShiftType) (rd rn rm : Reg4)
    (sf sup : Bool) (width : Nat) (s : State) :
    MOp.run sem (registerShift st rd rn rm sf sup width) (view s) =
      ((exec prof (.shiftReg st rd rn rm sf sup width) s).elim .fault (fun t => .ok (view t)), []) := by
  let x := readReg rn
  let a := shiftAmount rm
  let n := (a.eval (view s)).toNat
  let actual := shiftC (s.reg rn) st n s.flagC
  let write (p : VExp 32 Reg × CExp 32 Reg) := writeWithCarry rd p.1 p.2 sf sup width
  let out : Out 32 Reg Aux × List (Ev 32) :=
    ((moveResult rd actual.1 sf sup (some actual.2) width s).elim .fault (fun t => .ok (view t)), [])
  have ha : StableOperand s a :=
    (stableReadReg s rm).bin (StableOperand.lit _ _) _
  have hx : StableOperand s x := stableReadReg s rn
  have hwrite (p : VExp 32 Reg × CExp 32 Reg)
      (hv : StableOperand s p.1)
      (hc : ∀ k, p.2.eval ((view s).setReg none k) = p.2.eval (view s))
      (he : (p.1.eval (view s), p.2.eval (view s)) = actual) :
      MOp.run sem (write p) (view s) = out := by
    have h1 : p.1.eval (view s) = actual.1 := congrArg Prod.fst he
    have h2 : p.2.eval (view s) = actual.2 := congrArg Prod.snd he
    unfold write
    rw [writeWithCarry_run _ _ _ _ _ _ _ hv hc, h1, h2]
  have hrun : MOp.run sem (registerShift st rd rn rm sf sup width) (view s) = out := by
    unfold registerShift
    change MOp.run sem [.ite (.eq a (.lit 0)) (write (x, .flag .c)) _] (view s) = out
    rw [runSingleCond]
    by_cases hz : n = 0
    · have hword : a.eval (view s) = 0#32 := BitVec.eq_of_toNat_eq hz
      simp only [CExp.eval, VExp.eval, hword, beq_self_eq_true, ↓reduceIte]
      apply hwrite _ hx (by intros; rfl)
      simp [actual, evalReadReg, hz, shiftC, CExp.eval, Flags.get, x]
      rfl
    · have ha0 : a.eval (view s) ≠ 0#32 := fun h => hz (congrArg BitVec.toNat h)
      have hword : (CExp.eq a (.lit 0)).eval (view s) = false := beq_false_of_ne ha0
      rw [hword]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have small (hl : st ≠ .ror → n < 32) :
          MOp.run sem (write (smallShift st x a)) (view s) = out := by
        apply hwrite _ (smallShift_stable _ _ _ _ hx ha) (smallShift_stableCarry _ _ _ _ hx ha)
        have h := smallShift_correct st (view s) x a hz hl
        change (VExp.eval (view s) (smallShift st x a).1, CExp.eval (view s) (smallShift st x a).2) =
          shiftC (s.reg rn) st n (view s).flags.c
        change (VExp.eval (view s) (smallShift st x a).1, CExp.eval (view s) (smallShift st x a).2) =
          shiftC ((readReg rn).eval (view s)) st n (view s).flags.c at h
        rw [evalReadReg] at h
        exact h
      by_cases hr : st = .ror
      · simp only [hr, ↓reduceIte]
        simpa only [hr] using small (fun h => (h hr).elim)
      simp only [hr, ↓reduceIte]
      rw [runSingleCond]
      by_cases hl : n < 32
      · have ht : (CExp.ult a (.lit 32)).eval (view s) = true := by simpa [CExp.eval, VExp.eval, BitVec.ult, n] using hl
        rw [ht]
        simp only [↓reduceIte]
        exact small (fun _ => hl)
      · have ht : (CExp.ult a (.lit 32)).eval (view s) = false := by simpa [CExp.eval, VExp.eval, BitVec.ult, n] using hl
        rw [ht]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [runSingleCond]
        have he : (CExp.eq a (.lit 32)).eval (view s) = (n == 32) := by
          apply Bool.eq_iff_iff.mpr
          simp only [CExp.eval, VExp.eval, beq_iff_eq, n]
          exact ⟨congrArg BitVec.toNat, fun hh => BitVec.eq_of_toNat_eq (show _ = (32#32).toNat from hh)⟩
        rw [he]
        have byWidth : MOp.run sem (write (largeShift st x (n == 32))) (view s) = out := by
          apply hwrite _ (largeShift_stable _ _ _ _ hx) (largeShift_stableCarry _ _ _ _ hx)
          have h := largeShift_correct st (view s) x n (Nat.le_of_not_gt hl) hr
          change (VExp.eval (view s) (largeShift st x (n == 32)).1,
            CExp.eval (view s) (largeShift st x (n == 32)).2) = shiftC (s.reg rn) st n (view s).flags.c
          change (VExp.eval (view s) (largeShift st x (n == 32)).1,
            CExp.eval (view s) (largeShift st x (n == 32)).2) =
              shiftC ((readReg rn).eval (view s)) st n (view s).flags.c at h
          rw [evalReadReg] at h
          exact h
        cases hn : n == 32 <;> simp [hn] at byWidth ⊢ <;> exact byWidth
  rw [hrun]
  simp [out, actual, n, a, shiftAmount_nat, moveResult, exec, Instr.feature, Profile.allowsFeature,
    itIllegal, Instr.isBranch, spWriteGuard, Instr.width]

end NoCompiler.Armv7em.Lower
