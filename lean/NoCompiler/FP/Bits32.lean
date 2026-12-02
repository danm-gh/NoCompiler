import Arm64.Trusted.ISA.Float
import NoCompiler.FP.Err

/-
Prototype (docs/typed/fp-equivalence.md, section 6): the error analysis of `FP/Err.lean`
applied to upstream's bit-level binary32 operations (`Arm64/Trusted/ISA/Float.lean`: `fpMul32`,
`fpAdd32`, `fpFma32`, round to nearest even, `FPCR = 0`).

Proved: given the rounding lemma for the three operations (`Rounding32`, a hypothesis here),
any two expressions over the same summands, run on bits by upstream's functions with finite
intermediate results, differ by at most the computed bound.

Assumed (the hypothesis `Rounding32`): each of `fpMul32`, `fpAdd32`, `fpFma32`, when its operands
and its result are finite, returns a value within `2^-24·|exact| + 2^-150` of the exact result.
This is the standard bound for binary32 round-to-nearest; proving it of `roundDyadic` is step 1
of the plan (docs/typed/fp-equivalence.md, section 7). `RelTests/FpProto.lean` tests it on
chosen operands by kernel evaluation.
-/
namespace NoCompiler.FP
open Arm64

/-- The exact value of an unpacked operand: finite numbers and zeros (either sign is `0`);
    `none` for infinities and NaNs. -/
def valU : UnpackedFp → Option Rat
  | .finite s sig e => some ((if s then -1 else 1) * (sig : Rat) * (2 : Rat) ^ e)
  | .zero _ => some 0
  | _ => none

/-- The value of a binary32 bit pattern, as upstream unpacks it. -/
def val32 (x : BitVec 32) : Option Rat := valU (fpFormat32.unpackFp x)

/-- binary32, round to nearest: `u = 2^-24`, `η = 2^-150` (half the smallest subnormal). -/
def m32 : Model where
  u := 1 / 16777216
  η := 1 / 2 ^ 150
  hu := by decide +kernel
  hη := by decide +kernel

/-- The rounding lemma for upstream's binary32 multiply, add and fused multiply-add. -/
structure Rounding32 : Prop where
  mul : ∀ a b x y r, val32 a = some x → val32 b = some y → val32 (fpMul32 a b) = some r →
    Near m32 (x * y) r
  add : ∀ a b x y r, val32 a = some x → val32 b = some y → val32 (fpAdd32 a b) = some r →
    Near m32 (x + y) r
  /-- `fpFma32 c a b` is `c + a·b` rounded once. -/
  fma : ∀ c a b z x y r, val32 c = some z → val32 a = some x → val32 b = some y →
    val32 (fpFma32 c a b) = some r → Near m32 (x * y + z) r

/-- Run an expression on bits: `xs i`, `ys i` the factors of product `i`, `zs i` input `i`. -/
def run32 (xs ys zs : Nat → BitVec 32) : Ex → BitVec 32
  | .var i => zs i
  | .prod i => fpMul32 (xs i) (ys i)
  | .add a b => fpAdd32 (run32 xs ys zs a) (run32 xs ys zs b)
  | .fma i c => fpFma32 (run32 xs ys zs c) (xs i) (ys i)

/-- Every intermediate result is finite (no overflow, no NaN). -/
def Finite32 (xs ys zs : Nat → BitVec 32) : Ex → Prop
  | .var i => (val32 (zs i)).isSome
  | .prod i => (val32 (fpMul32 (xs i) (ys i))).isSome
  | .add a b => Finite32 xs ys zs a ∧ Finite32 xs ys zs b ∧
      (val32 (run32 xs ys zs (.add a b))).isSome
  | .fma i c => Finite32 xs ys zs c ∧ (val32 (run32 xs ys zs (.fma i c))).isSome

/-- The exact summands of a run: products of the factors' values, the inputs' values. -/
def q32 (vx vy vz : Nat → Rat) : Leaf → Rat
  | .p i => vx i * vy i
  | .v i => vz i

theorem isSome_iff {o : Option Rat} : o.isSome ↔ ∃ r, o = some r := by
  cases o <;> simp

/-- A finite run on bits is a rounded execution in the sense of `Ex.Comp`. -/
theorem run32_comp (H : Rounding32) {xs ys zs : Nat → BitVec 32} {vx vy vz : Nat → Rat}
    (hx : ∀ i, val32 (xs i) = some (vx i)) (hy : ∀ i, val32 (ys i) = some (vy i))
    (hz : ∀ i, val32 (zs i) = some (vz i)) :
    ∀ e, Finite32 xs ys zs e →
      ∃ r, val32 (run32 xs ys zs e) = some r ∧ Ex.Comp m32 (q32 vx vy vz) e r := by
  intro e
  induction e with
  | var i => intro _; exact ⟨vz i, hz i, rfl⟩
  | prod i =>
    intro hf
    obtain ⟨r, hr⟩ := isSome_iff.mp hf
    exact ⟨r, hr, H.mul _ _ _ _ _ (hx i) (hy i) hr⟩
  | add a b iha ihb =>
    intro ⟨fa, fb, fr⟩
    obtain ⟨ra, hra, ca⟩ := iha fa
    obtain ⟨rb, hrb, cb⟩ := ihb fb
    obtain ⟨r, hr⟩ := isSome_iff.mp fr
    exact ⟨r, hr, ra, rb, ca, cb, H.add _ _ _ _ _ hra hrb hr⟩
  | fma i c ih =>
    intro ⟨fc, fr⟩
    obtain ⟨rc, hrc, cc⟩ := ih fc
    obtain ⟨r, hr⟩ := isSome_iff.mp fr
    refine ⟨r, hr, rc, cc, ?_⟩
    have := H.fma _ _ _ _ _ _ _ hrc (hx i) (hy i) hr
    simpa [q32, Rat.add_comm] using this

/-- **The relational theorem on bits.** Two expressions over the same summands, run by
    upstream's binary32 operations from the same inputs, all intermediate results finite:
    their results differ by at most the sum of the two bounds. -/
theorem approx32 (H : Rounding32) {xs ys zs : Nat → BitVec 32} {vx vy vz : Nat → Rat}
    (hx : ∀ i, val32 (xs i) = some (vx i)) (hy : ∀ i, val32 (ys i) = some (vy i))
    (hz : ∀ i, val32 (zs i) = some (vz i)) (eL eR : Ex)
    (hp : eL.leaves.isPerm eR.leaves = true)
    (fL : Finite32 xs ys zs eL) (fR : Finite32 xs ys zs eR) :
    ∃ rL rR, val32 (run32 xs ys zs eL) = some rL ∧ val32 (run32 xs ys zs eR) = some rR ∧
      (rL - rR).abs ≤ ((Ex.coef m32.u eL).1 + (Ex.coef m32.u eR).1) *
          eL.mag (fun l => (q32 vx vy vz l).abs)
        + ((Ex.coef m32.u eL).2 + (Ex.coef m32.u eR).2) * m32.η := by
  obtain ⟨rL, hL, cL⟩ := run32_comp H hx hy hz eL fL
  obtain ⟨rR, hR, cR⟩ := run32_comp H hx hy hz eR fR
  exact ⟨rL, rR, hL, hR, Ex.approx_of_perm m32 _ eL eR hp rL rR cL cR⟩

/-- Weaken the bound to rational constants `κ ≥ αL + αR`, `ε ≥ (βL + βR)·η`. -/
theorem approx32_le (H : Rounding32) {xs ys zs : Nat → BitVec 32} {vx vy vz : Nat → Rat}
    (hx : ∀ i, val32 (xs i) = some (vx i)) (hy : ∀ i, val32 (ys i) = some (vy i))
    (hz : ∀ i, val32 (zs i) = some (vz i)) (eL eR : Ex)
    (hp : eL.leaves.isPerm eR.leaves = true) (κ ε : Rat)
    (hκ : (Ex.coef m32.u eL).1 + (Ex.coef m32.u eR).1 ≤ κ)
    (hε : ((Ex.coef m32.u eL).2 + (Ex.coef m32.u eR).2) * m32.η ≤ ε)
    (fL : Finite32 xs ys zs eL) (fR : Finite32 xs ys zs eR) :
    ∃ rL rR, val32 (run32 xs ys zs eL) = some rL ∧ val32 (run32 xs ys zs eR) = some rR ∧
      (rL - rR).abs ≤ κ * eL.mag (fun l => (q32 vx vy vz l).abs) + ε := by
  obtain ⟨rL, rR, hL, hR, hb⟩ := approx32 H hx hy hz eL eR hp fL fR
  refine ⟨rL, rR, hL, hR, ?_⟩
  have hm := Ex.sumOver_nonneg (fun l => (q32 vx vy vz l).abs) (fun l => abs_nonneg _) eL.leaves
  have := mul_le_mul_r hκ hm
  simp only [Ex.mag] at *
  grind

/-! ## Instances -/

/-- `((p0 + p1) + p2) + p3`: the scalar loop's order. -/
def dotSeq : Ex := .add (.add (.add (.prod 0) (.prod 1)) (.prod 2)) (.prod 3)
/-- `(p0 + p2) + (p1 + p3)`: two vector lanes, then the pairwise add (`faddp`). -/
def dotPair : Ex := .add (.add (.prod 0) (.prod 2)) (.add (.prod 1) (.prod 3))
/-- `fma(x3, y3, fma(x2, y2, fma(x1, y1, x0·y0)))`: the contracted loop. -/
def dotFma : Ex := .fma 3 (.fma 2 (.fma 1 (.prod 0)))
/-- `a·b + c` with two roundings (`fmul; fadd`). -/
def mulAdd : Ex := .add (.prod 0) (.var 0)
/-- `a·b + c` with one rounding (`fmadd`). -/
def fmaOne : Ex := .fma 0 (.var 0)

/-- **4-element dot product, two summation orders**, on upstream's binary32 bits. With the
    rounding lemma and finite intermediates: `|seq - pair| ≤ 2^-21.19·Σ|x_i·y_i| + 2^-145`
    (`κ = 7·2^-24 + 2^-42`, the exact coefficient is `(1+u)^4 + (1+u)^3 - 2`). -/
theorem dot4_seq_pair (H : Rounding32) {xs ys : Nat → BitVec 32} {vx vy : Nat → Rat}
    (hx : ∀ i, val32 (xs i) = some (vx i)) (hy : ∀ i, val32 (ys i) = some (vy i))
    (fL : Finite32 xs ys xs dotSeq) (fR : Finite32 xs ys xs dotPair) :
    ∃ rL rR, val32 (run32 xs ys xs dotSeq) = some rL ∧ val32 (run32 xs ys xs dotPair) = some rR ∧
      (rL - rR).abs ≤ (7 / 2 ^ 24 + 1 / 2 ^ 42) *
          ((vx 0 * vy 0).abs + ((vx 1 * vy 1).abs + ((vx 2 * vy 2).abs + (vx 3 * vy 3).abs)))
        + 1 / 2 ^ 145 := by
  obtain ⟨rL, rR, hL, hR, hb⟩ :=
    approx32_le H hx hy hx dotSeq dotPair (by decide) (7 / 2 ^ 24 + 1 / 2 ^ 42) (1 / 2 ^ 145)
      (by decide +kernel) (by decide +kernel) fL fR
  refine ⟨rL, rR, hL, hR, ?_⟩
  simpa [Ex.mag, dotSeq, Ex.leaves, Ex.sumOver, q32, Rat.add_assoc, Rat.add_zero] using hb

/-- **`fmadd` against `fmul; fadd`** on upstream's binary32 bits:
    `|fl(fl(a·b) + c) - fma(a, b, c)| ≤ (3u + u²)(|a·b| + |c|) + (3 + u)·2^-150`. -/
theorem fma_mul_add (H : Rounding32) {xs ys zs : Nat → BitVec 32} {vx vy vz : Nat → Rat}
    (hx : ∀ i, val32 (xs i) = some (vx i)) (hy : ∀ i, val32 (ys i) = some (vy i))
    (hz : ∀ i, val32 (zs i) = some (vz i))
    (fL : Finite32 xs ys zs mulAdd) (fR : Finite32 xs ys zs fmaOne) :
    ∃ rL rR, val32 (fpAdd32 (fpMul32 (xs 0) (ys 0)) (zs 0)) = some rL ∧
      val32 (fpFma32 (zs 0) (xs 0) (ys 0)) = some rR ∧
      (rL - rR).abs ≤ (3 / 2 ^ 24 + 1 / 2 ^ 48) * ((vx 0 * vy 0).abs + (vz 0).abs)
        + (3 + 1 / 2 ^ 24) / 2 ^ 150 := by
  obtain ⟨rL, rR, hL, hR, hb⟩ :=
    approx32_le H hx hy hz mulAdd fmaOne (by decide) (3 / 2 ^ 24 + 1 / 2 ^ 48)
      ((3 + 1 / 2 ^ 24) / 2 ^ 150) (by decide +kernel) (by decide +kernel) fL fR
  refine ⟨rL, rR, hL, hR, ?_⟩
  simpa [Ex.mag, mulAdd, Ex.leaves, Ex.sumOver, q32, Rat.add_zero] using hb

end NoCompiler.FP
