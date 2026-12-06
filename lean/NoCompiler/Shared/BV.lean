import NoCompiler.Typed.Lang

/-!
Layer 1 of `docs/implementation/layered-soundness.md`: integer values of machine words, for a width `n`.

`HasIntW n ι x e` (`x : int(e)` at width `n`): the word is `e` modulo `2^n`. RV64 and AArch64
type 64-bit registers with `Typed.HasInt` (`n = 64`), ARMv7E-M 32-bit ones with
`Armv7em.HasInt32` (`n = 32`); both are this definition, and their arithmetic lemmas are the
ones below, proved once for every width.
-/
namespace NoCompiler.Shared
open NoCompiler.Typed

/-- Truncation commutes with modular subtraction. -/
theorem setWidth_sub {n w : Nat} (h : n ≤ w) (a b : BitVec w) :
    (a - b).setWidth n = a.setWidth n - b.setWidth n := by
  have eq : (a - b).setWidth n + b.setWidth n = a.setWidth n := by
    rw [← BitVec.setWidth_add _ b h, BitVec.sub_add_cancel]
  simpa only [BitVec.add_sub_cancel] using congrArg (· - b.setWidth n) eq

/-- The word `x` is `e` modulo `2^n`. -/
def HasIntW (n : Nat) (ι : Val) (x : BitVec n) (e : IExpr) : Prop :=
  (x.toNat : Int) % 2 ^ n = e.eval ι % 2 ^ n

namespace HasIntW
variable {n : Nat} {ι : Val}

theorem two_pow_pos (n : Nat) : (0 : Int) < 2 ^ n := Int.pow_pos (by decide)

theorem toNat_lt (x : BitVec n) : (x.toNat : Int) < 2 ^ n := by
  have := x.isLt
  have e : ((2 ^ n : Nat) : Int) = 2 ^ n := by rw [Int.natCast_pow]; rfl
  omega

theorem iff_sub {x : BitVec n} {e : IExpr} :
    HasIntW n ι x e ↔ ((x.toNat : Int) - e.eval ι) % 2 ^ n = 0 :=
  Int.emod_eq_emod_iff_emod_sub_eq_zero

/-- The word is the residue of `e`. -/
theorem iff_emod {x : BitVec n} {e : IExpr} :
    HasIntW n ι x e ↔ (x.toNat : Int) = e.eval ι % 2 ^ n := by
  unfold HasIntW
  rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (toNat_lt x)]

theorem congr {x : BitVec n} {e e' : IExpr} (h : HasIntW n ι x e)
    (he : (e.eval ι - e'.eval ι) % 2 ^ n = 0) : HasIntW n ι x e' := by
  unfold HasIntW at *
  rw [h]; exact Int.emod_eq_emod_iff_emod_sub_eq_zero.2 he

theorem of_eq {ι' : Val} {x : BitVec n} {e e' : IExpr} (h : HasIntW n ι x e)
    (he : e.eval ι = e'.eval ι') : HasIntW n ι' x e' := by
  unfold HasIntW at *; rw [h, he]

/-- A word in `[0, 2^n)` is its own value. -/
theorem toNat_eq {x : BitVec n} {e : IExpr} (h : HasIntW n ι x e) (h0 : 0 ≤ e.eval ι)
    (h1 : e.eval ι < 2 ^ n) : (x.toNat : Int) = e.eval ι := by
  rw [iff_emod, Int.emod_eq_of_lt h0 h1] at h; exact h

theorem word_eq {x y : BitVec n} {e : IExpr} (h : HasIntW n ι x e) (h' : HasIntW n ι y e) :
    x = y := by
  rw [iff_emod] at h h'
  apply BitVec.eq_of_toNat_eq
  have : (x.toNat : Int) = y.toNat := by rw [h, h']
  exact_mod_cast this

theorem of_toNat {x : BitVec n} {e : IExpr} (h : e.eval ι = x.toNat) : HasIntW n ι x e := by
  unfold HasIntW; rw [h]

theorem of_var {x : BitVec n} {v : Var} (h : ι v = x.toNat) : HasIntW n ι x (.var v) := by
  unfold HasIntW; rw [IExpr.eval_var, h]

theorem lit_toNat (x : BitVec n) : HasIntW n ι x (.lit (x.toNat : Int)) := by
  unfold HasIntW; rw [IExpr.eval_lit]

theorem add {x y : BitVec n} {a b : IExpr} (h1 : HasIntW n ι x a) (h2 : HasIntW n ι y b) :
    HasIntW n ι (x + y) (a.add b) := by
  unfold HasIntW at *
  rw [BitVec.toNat_add, IExpr.eval_add, Int.natCast_emod, Int.natCast_add,
    show ((2 ^ n : Nat) : Int) = 2 ^ n by rw [Int.natCast_pow]; rfl, Int.emod_emod_of_dvd _
      (Int.dvd_refl _), Int.add_emod, h1, h2, ← Int.add_emod]

theorem sub {x y : BitVec n} {a b : IExpr} (h1 : HasIntW n ι x a) (h2 : HasIntW n ι y b) :
    HasIntW n ι (x - y) (a.sub b) := by
  unfold HasIntW at *
  have hy := toNat_lt y
  have hy0 := Int.natCast_nonneg y.toNat
  rw [BitVec.toNat_sub, IExpr.eval_sub, Int.natCast_emod, Int.natCast_add, Int.natCast_sub
      (by have := y.isLt; omega),
    show ((2 ^ n : Nat) : Int) = 2 ^ n by rw [Int.natCast_pow]; rfl,
    Int.emod_emod_of_dvd _ (Int.dvd_refl _)]
  rw [show (2 : Int) ^ n - y.toNat + x.toNat = x.toNat - y.toNat + 2 ^ n by omega,
    Int.add_emod_right, Int.sub_emod, h1, h2, ← Int.sub_emod]

theorem smul {x y : BitVec n} {a : IExpr} {k : Int} (h : HasIntW n ι x a)
    (hy : HasIntW n ι y (.lit k)) : HasIntW n ι (x * y) (a.smul k) := by
  unfold HasIntW at *
  rw [BitVec.toNat_mul, IExpr.eval_smul]
  simp only [IExpr.eval_lit] at hy
  rw [Int.natCast_emod, Int.natCast_mul,
    show ((2 ^ n : Nat) : Int) = 2 ^ n by rw [Int.natCast_pow]; rfl,
    Int.emod_emod_of_dvd _ (Int.dvd_refl _), Int.mul_emod, h, hy, ← Int.mul_emod, Int.mul_comm]

theorem shl {x : BitVec n} {a : IExpr} (h : HasIntW n ι x a) (s : Nat) :
    HasIntW n ι (x <<< s) (a.smul (2 ^ s)) := by
  unfold HasIntW at *
  rw [BitVec.toNat_shiftLeft, IExpr.eval_smul, Nat.shiftLeft_eq]
  rw [Int.natCast_emod, Int.natCast_mul,
    show ((2 ^ n : Nat) : Int) = 2 ^ n by rw [Int.natCast_pow]; rfl, Int.natCast_pow,
    Int.emod_emod_of_dvd _ (Int.dvd_refl _),
    Int.mul_emod, h, ← Int.mul_emod, Int.mul_comm]
  rfl

theorem bitnot {n : Nat} {ι : Val} {x : BitVec n} {a : IExpr}
    (hx : HasIntW n ι x a) : HasIntW n ι (~~~x) ((.lit (-1) : IExpr).sub a) := by
  rw [iff_emod] at hx
  have hu := toNat_lt x
  have hn : (2 : Int) ^ n = ((2 ^ n : Nat) : Int) := by rw [Int.natCast_pow]; rfl
  have hp : (0 : Int) < 2 ^ n := two_pow_pos n
  rw [iff_emod, BitVec.toNat_not, Int.natCast_sub (by have := x.isLt; omega),
      Int.natCast_sub (Nat.one_le_pow n 2 (by decide)), hn.symm, IExpr.eval_sub, IExpr.eval_lit]
  have hxmod : (x.toNat : Int) % 2 ^ n = x.toNat :=
    Int.emod_eq_of_lt (Int.natCast_nonneg _) hu
  calc
    _ = (2 ^ n - 1 - (x.toNat : Int)) % 2 ^ n :=
      (Int.emod_eq_of_lt (by omega) (by omega)).symm
    _ = (-1 - (x.toNat : Int)) % 2 ^ n := by
      rw [show (2 : Int) ^ n - 1 - x.toNat = -1 - x.toNat + 2 ^ n by omega, Int.add_emod_right]
    _ = _ := by
      rw [Int.sub_emod (-1) (x.toNat : Int), Int.sub_emod (-1) (a.eval ι), hxmod, hx]

theorem ofInt (k : Int) : HasIntW n ι (BitVec.ofInt n k) (.lit k) := by
  unfold HasIntW
  rw [IExpr.eval_lit, BitVec.toNat_ofInt, Int.toNat_of_nonneg (Int.emod_nonneg _ (by
    have := two_pow_pos n
    have e : ((2 ^ n : Nat) : Int) = 2 ^ n := by rw [Int.natCast_pow]; rfl
    omega))]
  rw [show ((2 ^ n : Nat) : Int) = 2 ^ n by rw [Int.natCast_pow]; rfl, Int.emod_emod_of_dvd _
    (Int.dvd_refl _)]

theorem zero : HasIntW n ι 0 (.lit 0) := by
  unfold HasIntW; simp

end HasIntW

end NoCompiler.Shared
