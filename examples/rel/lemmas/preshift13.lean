/-
Lean proofs of lemmas in `preshift13.lem`, named there with `(proof lean preshift13.lean THEOREM)`.
`nocompiler-rel lemmas preshift13.lem --lean-check` (or `check … --lean-check`) has Lean check
each named theorem at its lemma's statement (variables, then the bound hypotheses, in order).
-/
import NoCompiler.ISA.RV64.Machine
import Std.Tactic.BVDecide

open NoCompiler

/-- Products modulo 2^64 are bilinear: (64·x)·(128·y) = 8192·(x·y). The SMT solvers time out
    on this one (a 64-bit multiplication on each side). -/
theorem mul_pre13 (x y : BitVec 64) :
    (((64 : BitVec 64) * x) * ((128 : BitVec 64) * y)) = ((8192 : BitVec 64) * (x * y)) := by
  rw [BitVec.mul_assoc, ← BitVec.mul_assoc x, BitVec.mul_comm x 128, BitVec.mul_assoc 128,
    ← BitVec.mul_assoc]
  rfl

/-- The high word of a product of pre-shifted operands: `(64x·128y) >> 64 = (xy) >> 51`, written
    as the high word of `xy` shifted up by 13 plus its low word shifted down by 51. -/
theorem mulhu_pre13 (x y : BitVec 64) (hx : x.toNat < 288230376151711744)
    (hy : y.toNat < 144115188075855872) :
    (mulhUU ((64 : BitVec 64) * x) ((128 : BitVec 64) * y)) =
      (((8192 : BitVec 64) * (mulhUU x y)) + ((x * y) >>> 51)) := by
  apply BitVec.eq_of_toNat_eq
  have hx' := x.isLt; have hy' := y.isLt
  simp only [mulhUU, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_mul,
    BitVec.toNat_add, Nat.shiftRight_eq_div_pow,
    show (64 : BitVec 64).toNat = 64 from rfl, show (128 : BitVec 64).toNat = 128 from rfl,
    show (8192 : BitVec 64).toNat = 8192 from rfl]
  generalize x.toNat = a at *
  generalize y.toNat = b at *
  have ha : 64 * a % 2 ^ 64 = 64 * a := Nat.mod_eq_of_lt (by omega)
  have hb : 128 * b % 2 ^ 64 = 128 * b := Nat.mod_eq_of_lt (by omega)
  have hp : a * b < 2 ^ 115 := by
    calc a * b < 2 ^ 58 * 2 ^ 57 := Nat.mul_lt_mul'' (by omega) (by omega)
      _ = 2 ^ 115 := by rw [← Nat.pow_add]
  have h1 : 64 * a * (128 * b) = 8192 * (a * b) := by
    rw [Nat.mul_mul_mul_comm]
  rw [ha, hb, Nat.mod_eq_of_lt (show 64 * a < 2 ^ 128 by omega),
    Nat.mod_eq_of_lt (show 128 * b < 2 ^ 128 by omega), h1,
    Nat.mod_eq_of_lt (show a < 2 ^ 128 by omega), Nat.mod_eq_of_lt (show b < 2 ^ 128 by omega)]
  generalize a * b = P at *
  have : (2 : Nat) ^ 128 = 340282366920938463463374607431768211456 := rfl
  have : (2 : Nat) ^ 115 = 41538374868278621028243970633760768 := rfl
  have : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
  have : (2 : Nat) ^ 51 = 2251799813685248 := rfl
  simp only [*] at *
  omega

/-- Shifting back: `(8192·x mod 2^64) >> 13` keeps the low 51 bits of `x`. -/
theorem srl_shl13 (x : BitVec 64) :
    (((8192 : BitVec 64) * x) >>> 13) = (x &&& (2251799813685247 : BitVec 64)) := by
  bv_decide
