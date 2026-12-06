import NoCompiler.A64.Lower.Base

namespace NoCompiler.A64.Lower

open Shared

def shl (x : Exp) (k : Nat) : Exp := .bin .shl x (.lit (BitVec.ofNat 64 (min k 64)))
def lshr (x : Exp) (k : Nat) : Exp := .bin .lshr x (.lit (BitVec.ofNat 64 (min k 64)))
def ashr (x : Exp) (k : Nat) : Exp := .bin .ashr x (.lit (BitVec.ofNat 64 (min k 64)))

private theorem boundedCount (k : Nat) :
    (BitVec.ofNat 64 (min k 64)).toNat = min k 64 := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

@[simp] theorem eval_shl (m : MState 64 Slot Arm64.State) (x : Exp) (k : Nat) :
    (shl x k).eval m = x.eval m <<< min k 64 := by
  simp only [shl, VExp.eval, BinOp.eval, boundedCount]

@[simp] theorem eval_lshr (m : MState 64 Slot Arm64.State) (x : Exp) (k : Nat) :
    (lshr x k).eval m = x.eval m >>> min k 64 := by
  simp only [lshr, VExp.eval, BinOp.eval, boundedCount]

@[simp] theorem eval_ashr (m : MState 64 Slot Arm64.State) (x : Exp) (k : Nat) :
    (ashr x k).eval m = (x.eval m).sshiftRight (min k 64) := by
  simp only [ashr, VExp.eval, BinOp.eval, boundedCount]

def shift (w : Arm64.RegWidth) (x : Exp) (kind : Arm64.ShiftType) (amount : Nat) : Exp :=
  let n := match w with | .W32 => 32 | .W64 => 64
  let k := amount % n
  let low := width w x
  match kind with
  | .LSL => width w (shl low k)
  | .LSR => lshr low k
  | .ASR =>
    match w with
    | .W32 => width w (ashr (shl low 32) (32 + k))
    | .W64 => ashr low k
  | .ROR => width w (.bin .or (lshr low k) (shl low (n - k)))

private theorem shift32_lshr (x : BitVec 64) (k : Nat) :
    ((x.truncate 32).zeroExtend 64) >>> k = ((x.truncate 32) >>> k).zeroExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i
  simp only [BitVec.truncate_eq_setWidth, BitVec.zeroExtend, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_ushiftRight]
  by_cases h : k + i < 32 <;> by_cases hi : i < 64 <;> simp_all <;> omega

private theorem shift32_ashr (x : BitVec 64) (k : Nat) :
    ((((x.truncate 32).zeroExtend 64) <<< 32).sshiftRight (32 + k)).truncate 32 =
      (x.truncate 32).sshiftRight k := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i
  simp only [BitVec.truncate_eq_setWidth, BitVec.zeroExtend, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_sshiftRight, BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_shiftLeft]
  by_cases hi : i < 32
  · by_cases hki : k + i < 32
    · simp [hi, hki, show 32 + k + i < 64 by omega, show ¬64 ≤ i by omega,
        show ¬32 + k + i < 32 by omega, show ¬32 ≤ i by omega, show 32 + k + i - 32 = k + i by omega,
        show k + i < 64 by omega]
    · simp [hi, hki, show ¬32 + k + i < 64 by omega, show ¬64 ≤ i by omega]
  · simp [hi, show 32 ≤ i by omega]

set_option maxHeartbeats 600000 in
theorem eval_shift (m : MState 64 Slot Arm64.State) (w : Arm64.RegWidth) (x : Exp)
    (kind : Arm64.ShiftType) (amount : Nat) :
    (shift w x kind amount).eval m = Arm64.shiftVal w (x.eval m) kind amount := by
  have h32 : amount % 32 < 32 := Nat.mod_lt _ (by decide)
  have h64 : amount % 64 < 64 := Nat.mod_lt _ (by decide)
  cases w <;> cases kind <;>
    simp only [shift, eval_width, eval_shl, eval_lshr, eval_ashr, Arm64.shiftVal,
      Arm64.shift32, Arm64.shift64, VExp.eval, BinOp.eval, BitVec.rotateRight_def,
      Nat.min_eq_left (show amount % 32 ≤ 64 by omega),
      Nat.min_eq_left (show 32 + amount % 32 ≤ 64 by omega),
      Nat.min_eq_left (show amount % 64 ≤ 64 by omega),
      Nat.min_eq_left (show 32 - amount % 32 ≤ 64 by omega),
      Nat.min_eq_left (show 64 - amount % 64 ≤ 64 by omega),
      Nat.mod_eq_of_lt h32, Nat.mod_eq_of_lt h64]
  case W32.LSL =>
    simp [BitVec.truncate_eq_setWidth, BitVec.zeroExtend, show 32 ≤ 64 by decide]
  case W32.LSR => exact shift32_lshr _ _
  case W32.ASR => rw [show min 32 64 = 32 by decide, shift32_ashr]
  case W32.ROR =>
    rw [shift32_lshr]
    simp only [BitVec.truncate_eq_setWidth, BitVec.zeroExtend, BitVec.setWidth_or,
      BitVec.setWidth_shiftLeft_of_le (show 32 ≤ 64 by decide),
      BitVec.setWidth_setWidth_of_le _ (show 32 ≤ 64 by decide), BitVec.setWidth_eq]
  all_goals rfl

end NoCompiler.A64.Lower
