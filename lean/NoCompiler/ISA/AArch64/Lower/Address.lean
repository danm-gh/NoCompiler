import NoCompiler.ISA.AArch64.Lower.Shift

namespace NoCompiler.A64.Lower

open Shared

def extend (x : Exp) : Arm64.ExtendType → Exp
  | .UXTB => .zext 8 x
  | .UXTH => .zext 16 x
  | .UXTW => .zext 32 x
  | .SXTB => .sext 8 x
  | .SXTH => .sext 16 x
  | .SXTW => .sext 32 x
  | .UXTX | .SXTX => x

def extendShift (w : Arm64.RegWidth) (r : Arm64.Reg) (ext : Arm64.ExtendType) (amount : Nat) :
    Exp :=
  width w (shl (extend (read r) ext) amount)

theorem eval_extendShift_raw (m : MState 64 Slot Arm64.State) (w r ext amount) :
    (extendShift w r ext amount).eval m = Arm64.extendVal w ((read r).eval m) ext amount := by
  have hshift (x : Word) : x <<< min amount 64 = x <<< amount := by
    by_cases h : amount ≤ 64
    · rw [Nat.min_eq_left h]
    · rw [Nat.min_eq_right (by omega), BitVec.shiftLeft_eq_zero (by decide),
        BitVec.shiftLeft_eq_zero (by omega)]
  cases w <;> cases ext <;>
    simp [extendShift, extend, Arm64.extendVal, eval_width, hshift,
      VExp.eval, BitVec.truncate_eq_setWidth, BitVec.zeroExtend]

@[simp] theorem eval_extendShift (s : Arm64.State) (w r ext amount) :
    (extendShift w r ext amount).eval (view s) = Arm64.extendVal w (s.readReg64 r) ext amount := by
  rw [eval_extendShift_raw, eval_read]

def baseOffset (r : Arm64.Reg) (off : Word) : Exp :=
  .bin .add (read r) (.lit off)

def address : Arm64.AddrMode → Exp × Option (Arm64.Reg × Exp)
  | .Offset base off | .UnscaledOffset base off => (baseOffset base off, none)
  | .PreIndex base off => (baseOffset base off, some (base, baseOffset base off))
  | .PostIndex base off => (read base, some (base, baseOffset base off))
  | .RegOffset base ix ext amount => (.bin .add (read base) (extendShift .W64 ix ext amount), none)

theorem eval_address (s : Arm64.State) (addr : Arm64.AddrMode) :
    ((address addr).1.eval (view s),
      (address addr).2.map fun (r, e) => (r, e.eval (view s))) = Arm64.evalAddrMode s addr := by
  cases addr <;> simp [address, baseOffset, Arm64.evalAddrMode, VExp.eval, BinOp.eval]

def spAligned (r : Arm64.Reg) : Cond :=
  match r with
  | .sp => .eq (.bin .and (read .sp) (.lit 15)) (.lit 0)
  | _ => .tt

@[simp] theorem eval_spAligned (s : Arm64.State) (r : Arm64.Reg) :
    (spAligned r).eval (view s) = Arm64.checkRegSPAligned s r := by
  cases r <;> simp [spAligned, Arm64.checkRegSPAligned, Arm64.State.spAligned,
    CExp.eval, VExp.eval, BinOp.eval, read, view] <;> rfl

end NoCompiler.A64.Lower
