import NoCompiler.A64.Sound.Basic
import NoCompiler.Typed.Sound.Word

/-
How the rules' value types follow the evaluator: reading an operand, writing a register,
AddWithCarry's result and Z flag, and the state updates that leave the invariant alone.
-/
namespace NoCompiler.A64
open NoCompiler.Typed Arm64

/-! ### AddWithCarry -/

theorem awc_sub (x y : Word) : (AddWithCarry64 x (~~~y) true).1 = x - y := by
  simp only [AddWithCarry64]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_not, BitVec.toNat_sub]
  omega

theorem awc_add (x y : Word) : (AddWithCarry64 x y false).1 = x + y := by
  simp only [AddWithCarry64]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_setWidth, BitVec.toNat_add]
  omega

theorem awc_z (x y : Word) (c : Bool) :
    (AddWithCarry64 x y c).2.z = ((AddWithCarry64 x y c).1 == 0#64) := by
  simp [AddWithCarry64]

/-- The result of an add or subtract: `x − y` or `x + y`. -/
theorem awc_res (sub : Bool) (x y : Word) :
    (AddWithCarry64 x (if sub then ~~~y else y) sub).1 = if sub then x - y else x + y := by
  cases sub
  · simp [awc_add]
  · simp [awc_sub]

theorem hasInt_awc {ι : Val} {sub : Bool} {x y : Word} {a b : IExpr} (ha : HasInt ι x a)
    (hb : HasInt ι y b) :
    HasInt ι (AddWithCarry64 x (if sub then ~~~y else y) sub).1 (if sub then a.sub b else a.add b) := by
  rw [awc_res]; cases sub
  · exact hasInt_add ha hb
  · exact hasInt_sub ha hb

/-- A word is zero exactly when its type is 0 modulo 2^64. -/
theorem zero_iff {ι : Val} {w : Word} {e : IExpr} (h : HasInt ι w e) :
    w = 0#64 ↔ (Constr.eqMod e (.lit 0)).holds ι := by
  simp only [Constr.holds, Constr.eqMod, Constr.eval, IExpr.eval_sub, IExpr.eval_lit, Int.sub_zero,
    decide_eq_true_eq]
  unfold HasInt at h
  have := w.isLt
  constructor
  · intro e0; subst e0; simp at h; omega
  · intro hz
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, Nat.zero_mod]
    have : ((w.toNat : Int)) % 2 ^ 64 = 0 := by omega
    omega

/-! ### At 32 bits -/

theorem awc32_sub (x y : BitVec 32) : (AddWithCarry32 x (~~~y) true).1 = x - y := by
  simp only [AddWithCarry32]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_not, BitVec.toNat_sub]
  omega

theorem awc32_add (x y : BitVec 32) : (AddWithCarry32 x y false).1 = x + y := by
  simp only [AddWithCarry32]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_setWidth, BitVec.toNat_add]
  omega

theorem awc32_z (x y : BitVec 32) (c : Bool) :
    (AddWithCarry32 x y c).2.z = ((AddWithCarry32 x y c).1 == 0#32) := by
  simp [AddWithCarry32]

theorem awc32_res (sub : Bool) (x y : BitVec 32) :
    (AddWithCarry32 x (if sub then ~~~y else y) sub).1 = if sub then x - y else x + y := by
  cases sub
  · simp [awc32_add]
  · simp [awc32_sub]

/-- The low word of a 32-bit add or subtract, as a number: `a ± b` modulo 2^32. -/
theorem awc32_toNat {ι : Val} {sub : Bool} {x y : Word} {a b : IExpr} (ha : HasInt ι x a)
    (hb : HasInt ι y b) :
    let r := (AddWithCarry32 (x.setWidth 32) (if sub then ~~~(y.setWidth 32) else y.setWidth 32) sub).1
    (r.toNat : Int) < 2 ^ 32 ∧
      ((if sub then a.sub b else a.add b).eval ι - r.toNat) % 2 ^ 32 = 0 := by
  intro r
  have hr : r = if sub then x.setWidth 32 - y.setWidth 32 else x.setWidth 32 + y.setWidth 32 :=
    awc32_res sub _ _
  unfold HasInt at ha hb
  have := r.isLt
  refine ⟨by omega, ?_⟩
  rw [hr]
  cases sub <;> simp [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_setWidth, IExpr.eval_sub,
    IExpr.eval_add] <;> omega

/-! ### What the flags say -/

/-- The Z flag of `a − b` (or `a + b`), at the flags' width, as `eqZ` says it. -/
theorem flagZ_iff {ι : Val} {fl : Flags} {s : Arm64.State} (h : FlagsOk ι (some fl) s) :
    s.pstate.z = true ↔ (eqZ fl).holds ι := by
  obtain ⟨wa, wb, ha, hb, hp⟩ := h
  rw [hp]
  unfold flagsOf eqZ Flags.modulus
  cases hw : fl.w32
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [awc_z, beq_iff_eq]
    have hr := hasInt_awc (sub := fl.sub) ha hb
    rw [zero_iff hr]
    cases hs : fl.sub <;>
      simp [hs, Constr.holds, Constr.eqMod, Constr.eval, IExpr.eval_sub, IExpr.eval_add,
        IExpr.eval_lit] at * <;> constructor <;> intro h <;> omega
  · simp only [↓reduceIte]
    rw [awc32_z, beq_iff_eq]
    have ⟨hlt, hc⟩ := awc32_toNat (sub := fl.sub) ha hb
    have e0 : ∀ r : BitVec 32, r = 0#32 ↔ (r.toNat : Int) = 0 := fun r =>
      ⟨fun e => by subst e; rfl, fun e => BitVec.eq_of_toNat_eq (by simp; omega)⟩
    rw [e0]
    cases hs : fl.sub <;> simp only [hs] at hc ⊢ <;>
      simp [Constr.holds, Constr.eval, IExpr.eval_sub, IExpr.eval_add, IExpr.eval_lit] at hc ⊢ <;>
      constructor <;> intro h <;> omega

theorem toInt_not64 (y : Word) : (~~~y).toInt = -y.toInt - 1 := by
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond (x := y), BitVec.toNat_not]
  have := y.isLt
  split <;> split <;> omega

theorem toInt_not32 (y : BitVec 32) : (~~~y).toInt = -y.toInt - 1 := by
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond (x := y), BitVec.toNat_not]
  have := y.isLt
  split <;> split <;> omega

/-- C after `x − y`: no borrow, `y ≤ x` unsigned. -/
theorem sub_c (x y : Word) :
    (AddWithCarry64 x (~~~y) true).2.c = decide (y.toNat ≤ x.toNat) := by
  simp only [AddWithCarry64, BitVec.msb_eq_decide]
  congr 1
  apply propext
  simp [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_not]
  omega

theorem sub_c32 (x y : BitVec 32) :
    (AddWithCarry32 x (~~~y) true).2.c = decide (y.toNat ≤ x.toNat) := by
  simp only [AddWithCarry32, BitVec.msb_eq_decide]
  congr 1
  apply propext
  simp [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_not]
  omega

/-- N ≠ V after `x − y`: `x < y` signed. -/
theorem sub_nv (x y : Word) :
    ((AddWithCarry64 x (~~~y) true).2.n != (AddWithCarry64 x (~~~y) true).2.v) =
      decide (x.toInt < y.toInt) := by
  simp only [AddWithCarry64]
  have hb : ∀ a b : Bool, (a != (b != a)) = b := by decide
  rw [hb, BitVec.msb_eq_toInt]
  congr 1
  apply propext
  have h1 : (1#65 : BitVec 65).toInt = 1 := by decide
  simp only [ite_true]
  rw [BitVec.toInt_add, BitVec.toInt_add, h1, BitVec.toInt_signExtend_of_le (by omega),
    BitVec.toInt_signExtend_of_le (by omega), toInt_not64]
  have := x.toInt_lt; have := x.le_toInt; have := y.toInt_lt; have := y.le_toInt
  simp only [Nat.reducePow] at *
  have e1 : (-y.toInt - 1 + x.toInt).bmod 36893488147419103232 = -y.toInt - 1 + x.toInt :=
    Int.bmod_eq_of_le (by omega) (by omega)
  rw [e1]
  have e2 : (1 + (-y.toInt - 1 + x.toInt)).bmod 36893488147419103232 = 1 + (-y.toInt - 1 + x.toInt) :=
    Int.bmod_eq_of_le (by omega) (by omega)
  rw [e2]
  omega

theorem sub_nv32 (x y : BitVec 32) :
    ((AddWithCarry32 x (~~~y) true).2.n != (AddWithCarry32 x (~~~y) true).2.v) =
      decide (x.toInt < y.toInt) := by
  simp only [AddWithCarry32]
  have hb : ∀ a b : Bool, (a != (b != a)) = b := by decide
  rw [hb, BitVec.msb_eq_toInt]
  congr 1
  apply propext
  have h1 : (1#33 : BitVec 33).toInt = 1 := by decide
  simp only [ite_true]
  rw [BitVec.toInt_add, BitVec.toInt_add, h1, BitVec.toInt_signExtend_of_le (by omega),
    BitVec.toInt_signExtend_of_le (by omega), toInt_not32]
  have := x.toInt_lt; have := x.le_toInt; have := y.toInt_lt; have := y.le_toInt
  simp only [Nat.reducePow] at *
  have e1 : (-y.toInt - 1 + x.toInt).bmod 8589934592 = -y.toInt - 1 + x.toInt :=
    Int.bmod_eq_of_le (by omega) (by omega)
  rw [e1]
  have e2 : (1 + (-y.toInt - 1 + x.toInt)).bmod 8589934592 = 1 + (-y.toInt - 1 + x.toInt) :=
    Int.bmod_eq_of_le (by omega) (by omega)
  rw [e2]
  omega

theorem sub_z64 (x y : Word) : (AddWithCarry64 x (~~~y) true).2.z = decide (x = y) := by
  rw [awc_z, awc_sub]
  by_cases h : x = y
  · subst h; simp
  · have : x - y ≠ 0#64 := fun e => h (by bv_omega)
    simp [h, this]

theorem sub_z32 (x y : BitVec 32) : (AddWithCarry32 x (~~~y) true).2.z = decide (x = y) := by
  rw [awc32_z, awc32_sub]
  by_cases h : x = y
  · subst h; simp
  · have : x - y ≠ 0#32 := fun e => h (by bv_omega)
    simp [h, this]

/-- After a subtraction, the flags as comparisons of the operands' unsigned (`ua`, `ub`) and
    signed (`sa`, `sb`) values at the flags' width `M`: what every condition code reads. -/
theorem flag_core {ι : Val} {fl : Flags} {s : Arm64.State} (h : FlagsOk ι (some fl) s)
    (hsub : fl.sub = true) :
    ∃ ua ub sa sb : Int,
      0 ≤ ua ∧ ua < (fl.modulus : Int) ∧ (fl.a.eval ι - ua) % (fl.modulus : Int) = 0 ∧
      0 ≤ ub ∧ ub < (fl.modulus : Int) ∧ (fl.b.eval ι - ub) % (fl.modulus : Int) = 0 ∧
      -(((fl.modulus / 2 : Nat) : Int)) ≤ sa ∧ sa < ((fl.modulus / 2 : Nat) : Int) ∧
        (fl.a.eval ι - sa) % (fl.modulus : Int) = 0 ∧
      -(((fl.modulus / 2 : Nat) : Int)) ≤ sb ∧ sb < ((fl.modulus / 2 : Nat) : Int) ∧
        (fl.b.eval ι - sb) % (fl.modulus : Int) = 0 ∧
      (s.pstate.c = true ↔ ub ≤ ua) ∧ (s.pstate.z = true ↔ ua = ub) ∧
      ((s.pstate.n != s.pstate.v) = true ↔ sa < sb) ∧ (ua = ub ↔ sa = sb) := by
  obtain ⟨wa, wb, ha, hb, hp⟩ := h
  unfold HasInt at ha hb
  rw [hp]
  unfold flagsOf Flags.modulus
  rw [hsub]
  cases hw : fl.w32
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hM : ((2 ^ 64 : Nat) : Int) = 18446744073709551616 := rfl
    have hH : ((2 ^ 64 / 2 : Nat) : Int) = 9223372036854775808 := rfl
    rw [hM, hH]
    have := wa.isLt; have := wb.isLt
    have h1 := wa.toInt_lt; have h2 := wa.le_toInt; have h3 := wb.toInt_lt; have h4 := wb.le_toInt
    try simp only [Nat.reduceSub, Nat.reducePow, Int.reducePow] at h1 h2 h3 h4 ha hb
    have ca : (wa.toInt - wa.toNat) % 18446744073709551616 = 0 := by
      rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
    have cb : (wb.toInt - wb.toNat) % 18446744073709551616 = 0 := by
      rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
    have hti : wa = wb ↔ wa.toInt = wb.toInt := ⟨fun e => e ▸ rfl, fun e => BitVec.eq_of_toInt_eq e⟩
    have htn : wa = wb ↔ wa.toNat = wb.toNat := ⟨fun e => e ▸ rfl, fun e => BitVec.eq_of_toNat_eq e⟩
    refine ⟨wa.toNat, wb.toNat, wa.toInt, wb.toInt, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, ?_, ?_, ?_, ?_⟩
    · rw [sub_c, decide_eq_true_iff]; omega
    · rw [sub_z64, decide_eq_true_iff, htn]; omega
    · rw [sub_nv, decide_eq_true_iff]
    · rw [Int.natCast_inj, ← htn, hti]
  · simp only [↓reduceIte]
    have hM : ((2 ^ 32 : Nat) : Int) = 4294967296 := rfl
    have hH : ((2 ^ 32 / 2 : Nat) : Int) = 2147483648 := rfl
    rw [hM, hH]
    have ha32 : (wa.setWidth 32).toNat = wa.toNat % 4294967296 := by simp
    have hb32 : (wb.setWidth 32).toNat = wb.toNat % 4294967296 := by simp
    have := wa.isLt; have := wb.isLt
    have := (wa.setWidth 32).isLt; have := (wb.setWidth 32).isLt
    have h1 := (wa.setWidth 32).toInt_lt; have h2 := (wa.setWidth 32).le_toInt
    have h3 := (wb.setWidth 32).toInt_lt; have h4 := (wb.setWidth 32).le_toInt
    try simp only [Nat.reduceSub, Nat.reducePow, Int.reducePow] at h1 h2 h3 h4 ha hb
    have ca : ((wa.setWidth 32).toInt - (wa.setWidth 32).toNat) % 4294967296 = 0 := by
      rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
    have cb : ((wb.setWidth 32).toInt - (wb.setWidth 32).toNat) % 4294967296 = 0 := by
      rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
    have hti : wa.setWidth 32 = wb.setWidth 32 ↔ (wa.setWidth 32).toInt = (wb.setWidth 32).toInt :=
      ⟨fun e => e ▸ rfl, fun e => BitVec.eq_of_toInt_eq e⟩
    have htn : wa.setWidth 32 = wb.setWidth 32 ↔ (wa.setWidth 32).toNat = (wb.setWidth 32).toNat :=
      ⟨fun e => e ▸ rfl, fun e => BitVec.eq_of_toNat_eq e⟩
    refine ⟨(wa.setWidth 32).toNat, (wb.setWidth 32).toNat, (wa.setWidth 32).toInt,
      (wb.setWidth 32).toInt, by omega, by omega, by rw [ha32]; omega, by omega, by omega,
      by rw [hb32]; omega, by omega, by omega, by rw [ha32] at ca; omega, by omega, by omega,
      by rw [hb32] at cb; omega, ?_, ?_, ?_, ?_⟩
    · rw [sub_c32, decide_eq_true_iff]; omega
    · rw [sub_z32, decide_eq_true_iff, htn]; omega
    · rw [sub_nv32, decide_eq_true_iff]
    · rw [Int.natCast_inj, ← htn, hti]

/-! ### After an addition (`adds`, `cmn`) -/

theorem add_c (x y : Word) :
    (AddWithCarry64 x y false).2.c = decide (2 ^ 64 ≤ x.toNat + y.toNat) := by
  simp only [AddWithCarry64, BitVec.msb_eq_decide]
  congr 1
  apply propext
  simp [BitVec.toNat_add, BitVec.toNat_setWidth]
  omega

theorem add_c32 (x y : BitVec 32) :
    (AddWithCarry32 x y false).2.c = decide (2 ^ 32 ≤ x.toNat + y.toNat) := by
  simp only [AddWithCarry32, BitVec.msb_eq_decide]
  congr 1
  apply propext
  simp [BitVec.toNat_add, BitVec.toNat_setWidth]
  omega

theorem add_nv (x y : Word) :
    ((AddWithCarry64 x y false).2.n != (AddWithCarry64 x y false).2.v) =
      decide (x.toInt + y.toInt < 0) := by
  simp only [AddWithCarry64]
  have hb : ∀ a b : Bool, (a != (b != a)) = b := by decide
  rw [hb, BitVec.msb_eq_toInt]
  congr 1
  apply propext
  have h0 : (0#65 : BitVec 65).toInt = 0 := by decide
  simp only [Bool.false_eq_true, ite_false]
  rw [BitVec.toInt_add, BitVec.toInt_add, h0, BitVec.toInt_signExtend_of_le (by omega),
    BitVec.toInt_signExtend_of_le (by omega)]
  have := x.toInt_lt; have := x.le_toInt; have := y.toInt_lt; have := y.le_toInt
  simp only [Nat.reducePow] at *
  have e1 : (y.toInt + x.toInt).bmod 36893488147419103232 = y.toInt + x.toInt :=
    Int.bmod_eq_of_le (by omega) (by omega)
  rw [e1]
  have e2 : (0 + (y.toInt + x.toInt)).bmod 36893488147419103232 = 0 + (y.toInt + x.toInt) :=
    Int.bmod_eq_of_le (by omega) (by omega)
  rw [e2]
  omega

theorem add_nv32 (x y : BitVec 32) :
    ((AddWithCarry32 x y false).2.n != (AddWithCarry32 x y false).2.v) =
      decide (x.toInt + y.toInt < 0) := by
  simp only [AddWithCarry32]
  have hb : ∀ a b : Bool, (a != (b != a)) = b := by decide
  rw [hb, BitVec.msb_eq_toInt]
  congr 1
  apply propext
  have h0 : (0#33 : BitVec 33).toInt = 0 := by decide
  simp only [Bool.false_eq_true, ite_false]
  rw [BitVec.toInt_add, BitVec.toInt_add, h0, BitVec.toInt_signExtend_of_le (by omega),
    BitVec.toInt_signExtend_of_le (by omega)]
  have := x.toInt_lt; have := x.le_toInt; have := y.toInt_lt; have := y.le_toInt
  simp only [Nat.reducePow] at *
  have e1 : (y.toInt + x.toInt).bmod 8589934592 = y.toInt + x.toInt :=
    Int.bmod_eq_of_le (by omega) (by omega)
  rw [e1]
  have e2 : (0 + (y.toInt + x.toInt)).bmod 8589934592 = 0 + (y.toInt + x.toInt) :=
    Int.bmod_eq_of_le (by omega) (by omega)
  rw [e2]
  omega

theorem add_z64 (x y : Word) :
    (AddWithCarry64 x y false).2.z = decide ((x.toNat + y.toNat) % 2 ^ 64 = 0) := by
  rw [awc_z, awc_add]
  by_cases h : (x.toNat + y.toNat) % 2 ^ 64 = 0
  · have : x + y = 0#64 := by apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, h]
    simp [h, this]
  · have : x + y ≠ 0#64 := fun e => h (by have := congrArg BitVec.toNat e; simpa [BitVec.toNat_add] using this)
    simp [h, this]

theorem add_z32 (x y : BitVec 32) :
    (AddWithCarry32 x y false).2.z = decide ((x.toNat + y.toNat) % 2 ^ 32 = 0) := by
  rw [awc32_z, awc32_add]
  by_cases h : (x.toNat + y.toNat) % 2 ^ 32 = 0
  · have : x + y = 0#32 := by apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, h]
    simp [h, this]
  · have : x + y ≠ 0#32 := fun e => h (by have := congrArg BitVec.toNat e; simpa [BitVec.toNat_add] using this)
    simp [h, this]

/-- After an addition, the flags as sums of the operands' unsigned (`ua + ub`) and signed
    (`sa + sb`) values at the flags' width `M`. -/
theorem flag_core_add {ι : Val} {fl : Flags} {s : Arm64.State} (h : FlagsOk ι (some fl) s)
    (hsub : fl.sub = false) :
    ∃ ua ub sa sb : Int,
      0 ≤ ua ∧ ua < (fl.modulus : Int) ∧ (fl.a.eval ι - ua) % (fl.modulus : Int) = 0 ∧
      0 ≤ ub ∧ ub < (fl.modulus : Int) ∧ (fl.b.eval ι - ub) % (fl.modulus : Int) = 0 ∧
      -(((fl.modulus / 2 : Nat) : Int)) ≤ sa ∧ sa < ((fl.modulus / 2 : Nat) : Int) ∧
        (fl.a.eval ι - sa) % (fl.modulus : Int) = 0 ∧
      -(((fl.modulus / 2 : Nat) : Int)) ≤ sb ∧ sb < ((fl.modulus / 2 : Nat) : Int) ∧
        (fl.b.eval ι - sb) % (fl.modulus : Int) = 0 ∧
      (s.pstate.c = true ↔ (fl.modulus : Int) ≤ ua + ub) ∧
      (s.pstate.z = true ↔ (ua + ub = 0 ∨ ua + ub = fl.modulus)) ∧
      (s.pstate.z = true ↔ (sa + sb = 0 ∨ sa + sb = -(fl.modulus : Int))) ∧
      ((s.pstate.n != s.pstate.v) = true ↔ sa + sb < 0) := by
  obtain ⟨wa, wb, ha, hb, hp⟩ := h
  unfold HasInt at ha hb
  rw [hp]
  unfold flagsOf Flags.modulus
  rw [hsub]
  cases hw : fl.w32
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hM : ((2 ^ 64 : Nat) : Int) = 18446744073709551616 := rfl
    have hH : ((2 ^ 64 / 2 : Nat) : Int) = 9223372036854775808 := rfl
    rw [hM, hH]
    have := wa.isLt; have := wb.isLt
    have h1 := wa.toInt_lt; have h2 := wa.le_toInt; have h3 := wb.toInt_lt; have h4 := wb.le_toInt
    try simp only [Nat.reduceSub, Nat.reducePow, Int.reducePow] at h1 h2 h3 h4 ha hb
    have ca : (wa.toInt - wa.toNat) % 18446744073709551616 = 0 := by
      rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
    have cb : (wb.toInt - wb.toNat) % 18446744073709551616 = 0 := by
      rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
    refine ⟨wa.toNat, wb.toNat, wa.toInt, wb.toInt, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, ?_, ?_, ?_, ?_⟩
    · rw [add_c, decide_eq_true_iff]; omega
    · rw [add_z64, decide_eq_true_iff]; omega
    · rw [add_z64, decide_eq_true_iff]; omega
    · rw [add_nv, decide_eq_true_iff]
  · simp only [↓reduceIte, Bool.false_eq_true, ite_false]
    have hM : ((2 ^ 32 : Nat) : Int) = 4294967296 := rfl
    have hH : ((2 ^ 32 / 2 : Nat) : Int) = 2147483648 := rfl
    rw [hM, hH]
    have ha32 : (wa.setWidth 32).toNat = wa.toNat % 4294967296 := by simp
    have hb32 : (wb.setWidth 32).toNat = wb.toNat % 4294967296 := by simp
    have := wa.isLt; have := wb.isLt
    have := (wa.setWidth 32).isLt; have := (wb.setWidth 32).isLt
    have h1 := (wa.setWidth 32).toInt_lt; have h2 := (wa.setWidth 32).le_toInt
    have h3 := (wb.setWidth 32).toInt_lt; have h4 := (wb.setWidth 32).le_toInt
    try simp only [Nat.reduceSub, Nat.reducePow, Int.reducePow] at h1 h2 h3 h4 ha hb
    have ca : ((wa.setWidth 32).toInt - (wa.setWidth 32).toNat) % 4294967296 = 0 := by
      rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
    have cb : ((wb.setWidth 32).toInt - (wb.setWidth 32).toNat) % 4294967296 = 0 := by
      rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
    refine ⟨(wa.setWidth 32).toNat, (wb.setWidth 32).toNat, (wa.setWidth 32).toInt,
      (wb.setWidth 32).toInt, by omega, by omega, by rw [ha32]; omega, by omega, by omega,
      by rw [hb32]; omega, by omega, by omega, by rw [ha32] at ca; omega, by omega, by omega,
      by rw [hb32] at cb; omega, ?_, ?_, ?_, ?_⟩
    · rw [add_c32, decide_eq_true_iff]; omega
    · rw [add_z32, decide_eq_true_iff]; omega
    · rw [add_z32, decide_eq_true_iff]; omega
    · rw [add_nv32, decide_eq_true_iff]

/-! ### Reading and writing registers -/

theorem readTy_sound {f : Fn} {E : Env} {S : Ty} {s : Arm64.State} {ι : Val} (h : Holds f E S s ι)
    {r : Arm64.Reg} {e : IExpr} (hr : readTy S r = some e) : HasInt ι (s.readReg64 r) e := by
  cases r with
  | xzr => simp only [readTy] at hr; cases hr; exact hasInt_zero ι
  | sp =>
    simp only [readTy, src?, Option.bind_some] at hr
    rw [readReg64_src? (show src? .sp = some Reg.sp from rfl)]
    exact h.regs _ (lookup_mem hr)
  | gpr i =>
    simp only [readTy] at hr
    cases hq : src? (.gpr i) with
    | none => rw [hq] at hr; cases hr
    | some q =>
      rw [hq, Option.bind_some] at hr
      rw [readReg64_src? hq]
      exact h.regs _ (lookup_mem hr)

theorem FlagsOk.of_pstate {ι : Val} {fl : Option Flags} {s s' : Arm64.State}
    (h : FlagsOk ι fl s) (hp : s'.pstate = s.pstate) : FlagsOk ι fl s' := by
  cases fl with
  | none => trivial
  | some fl => obtain ⟨wa, wb, ha, hb, e⟩ := h; exact ⟨wa, wb, ha, hb, hp ▸ e⟩

/-- Writing a register (or the zero register) as the rules' `write` says. -/
theorem Holds.write {f : Fn} {E : Env} {S S' : Ty} {s : Arm64.State} {ι : Val}
    (h : Holds f E S s ι) {rd : Arm64.Reg} {e : IExpr} {v : Word} (hw : write S rd e = some S')
    (hv : HasInt ι v e) : Holds f E S' (s.writeReg64 rd v) ι := by
  cases rd with
  | xzr => simp only [A64.write] at hw; cases hw; rw [writeReg64_xzr]; exact h
  | sp =>
    simp only [A64.write, Option.some.injEq] at hw; subst hw
    have hreg : ∀ p : Reg, reg (s.writeReg64 .sp v) p = if p = Reg.sp then v else reg s p := by
      intro p
      unfold reg
      by_cases hp : p = Reg.sp
      · subst hp; simp [Arm64.State.writeReg64]; intro h; exact absurd h (by decide)
      · have : p.val < 31 := by
          have := p.isLt; have : p.val ≠ 31 := fun e => hp (Fin.ext e); omega
        simp [hp, this, Arm64.State.writeReg64]
    exact h.setReg (by rw [hreg]; simpa using hv) (fun r hr => by rw [hreg]; simp [hr])
      (h.flags.of_pstate rfl) rfl rfl h.run
  | gpr i =>
    simp only [A64.write] at hw
    cases hq : gpr? (.gpr i) with
    | none => rw [hq] at hw; cases hw
    | some q =>
      rw [hq] at hw; simp only [Option.map_some] at hw; cases hw
      obtain ⟨hm, hvr, hsp, hrun, -, hps⟩ := writeReg64_gpr_fields (s := s) hq v
      exact h.setReg (by rw [reg_writeReg64 hq]; simpa using hv)
        (fun r hr => by rw [reg_writeReg64 hq]; simp [hr]) (h.flags.of_pstate hps) hm hvr (hrun.trans h.run)

theorem Holds.advancePC {f : Fn} {E : Env} {S : Ty} {s : Arm64.State} {ι : Val}
    (h : Holds f E S s ι) : Holds f E S s.advancePC ι :=
  ⟨fun p hp => h.regs p hp, h.facts, h.flags.of_pstate rfl, h.prot, h.mem, h.vregs, h.slots, h.slots4, h.run, h.own⟩

theorem Holds.setPC {f : Fn} {E : Env} {S : Ty} {s : Arm64.State} {ι : Val}
    (h : Holds f E S s ι) (p : Word) : Holds f E S (s.setPC p) ι :=
  ⟨fun q hq => h.regs q hq, h.facts, h.flags.of_pstate rfl, h.prot, h.mem, h.vregs, h.slots, h.slots4, h.run, h.own⟩

theorem Holds.setPState {f : Fn} {E : Env} {S : Ty} {s : Arm64.State} {ι : Val}
    (h : Holds f E S s ι) (ps : PState) {fl : Option Flags} (hf : FlagsOk ι fl (s.setPState ps)) :
    Holds f E { S with flags := fl } (s.setPState ps) ι :=
  ⟨fun q hq => h.regs q hq, h.facts, hf, h.prot, h.mem, h.vregs, h.slots, h.slots4, h.run, h.own⟩

theorem Holds.writeAny {f : Fn} {E : Env} {S S' : Ty} {s : Arm64.State} {ι : Val}
    (h : Holds f E S s ι) {rd : Arm64.Reg} {x : Var} (hw : writeAny S rd x = some S') {v : Word}
    (hv : ι x = v.toNat) : Holds f E S' (s.writeReg64 rd v) ι := by
  unfold A64.writeAny at hw
  cases hw' : A64.write S rd (.var x) with
  | none => rw [hw'] at hw; cases hw
  | some S1 =>
    rw [hw', Option.map_some] at hw; cases hw
    refine (h.write hw' (by simp [HasInt, hv])).addFacts ?_
    have := v.isLt
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;>
      simp [Constr.holds, Constr.eval, Constr.lt, hv, IExpr.eval, IExpr.var, IExpr.lit, IExpr.add] <;> omega

theorem target_sound {f : Fn} {k j : Nat} {off : Word} (h : f.target k off = some j) :
    f.pcOf k + off = f.pcOf j ∧ j < f.size := by
  unfold Fn.target at h
  dsimp only at h
  split at h
  · cases h; rename_i hc; exact ⟨hc.1.symm, hc.2⟩
  · cases h

theorem pcOf_succ (f : Fn) (k : Nat) : f.pcOf k + 4#64 = f.pcOf (k + 1) := by
  unfold Fn.pcOf
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add]
  omega

end NoCompiler.A64
