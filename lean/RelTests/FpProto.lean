import NoCompiler.A64.Machine
import NoCompiler.FP.Bits32

/-
Prototype checks for docs/typed/fp-equivalence.md, section 6. Not part of the core library.

1. Bit-exact equivalence fails for the rewrites of interest (kernel evaluation of upstream's
   binary32 operations on chosen inputs).
2. The hypothesis `Rounding32` holds on a grid of chosen operands (kernel evaluation). This is
   testing, not a proof of `Rounding32`.
3. The decoded AArch64 instructions `fmul s4, s1, s2; fadd s0, s4, s3` and
   `fmadd s0, s1, s2, s3` compute `fpAdd32 (fpMul32 s1 s2) s3` and `fpFma32 s3 s1 s2` on every
   state (proved), so `fma_mul_add` bounds the two instruction sequences' results.
-/
namespace NoCompiler.FP.Tests
open Arm64 NoCompiler.FP

/-! ## 1. The rewrites change bits -/

/-- `a = b = 1 + 2^-23`, `c = -(1 + 2^-22)`: `a·b = 1 + 2^-22 + 2^-46`. `fmul` rounds the
    `2^-46` away and `fadd` gives `+0`; `fmadd` keeps it. -/
example : fpAdd32 (fpMul32 0x3f800001#32 0x3f800001#32) 0xbf800002#32 = 0x00000000#32 := by
  decide +kernel
example : fpFma32 0xbf800002#32 0x3f800001#32 0x3f800001#32 = 0x28800000#32 := by
  decide +kernel
example : val32 0x28800000#32 = some ((1 : Rat) / 2 ^ 46) := by decide +kernel

/-- `x = (1, 2^-24, 2^-24, -1)`, `y = (1, 1, 1, 1)`: the sequential sum gives `0`, the pairwise
    one `2^-24`. -/
def xs4 : Nat → BitVec 32
  | 0 => 0x3f800000#32 | 1 => 0x33800000#32 | 2 => 0x33800000#32 | 3 => 0xbf800000#32
  | _ => 0#32
def ones : Nat → BitVec 32 := fun _ => 0x3f800000#32

example : run32 xs4 ones xs4 dotSeq = 0x00000000#32 := by decide +kernel
example : run32 xs4 ones xs4 dotPair = 0x33800000#32 := by decide +kernel
example : run32 xs4 ones xs4 dotFma = 0x00000000#32 := by decide +kernel

/-- Signed zero: `a = 2^-100`, `b = -2^-100`. The product underflows to `-0`; `fma(a, b, +0)` keeps
    it, `fl(fl(a·b) + 0)` gives `+0`. Both values are `0`. -/
example : fpFma32 0x00000000#32 0x0d800000#32 0x8d800000#32 = 0x80000000#32 := by decide +kernel
example : fpAdd32 (fpMul32 0x0d800000#32 0x8d800000#32) 0x00000000#32 = 0x00000000#32 := by
  decide +kernel
example : val32 0x80000000#32 = some 0 := by decide +kernel

/-- The 16×16 layer's shapes for one output (docs, section 1.2): the scalar loop `acc = b;
    acc = fl(acc + fl(W·x))` sixteen times, and four FMA lanes (lane 0 starts from the bias)
    reduced pairwise. Same summands; coefficients `17u + O(u²)` and `6u + O(u²)`. -/
def layerScalar : Nat → Ex
  | 0 => .var 0
  | n + 1 => .add (layerScalar n) (.prod n)
def layerLane (j : Nat) : Ex :=
  .fma (12 + j) (.fma (8 + j) (.fma (4 + j) (if j = 0 then .fma 0 (.var 0) else .prod j)))
def layerVec : Ex := .add (.add (layerLane 0) (layerLane 1)) (.add (layerLane 2) (layerLane 3))

example : (layerScalar 16).leaves.isPerm layerVec.leaves = true := by decide +kernel
example : (Ex.coef m32.u (layerScalar 16)).1 ≤ 17 / 2 ^ 24 + 1 / 2 ^ 40 := by decide +kernel
example : (Ex.coef m32.u layerVec).1 ≤ 6 / 2 ^ 24 + 1 / 2 ^ 42 := by decide +kernel
example : (Ex.coef m32.u (layerScalar 16)).2 + (Ex.coef m32.u layerVec).2 ≤ 52 := by decide +kernel

/-- The sequential dot product against the FMA chain: `8u + O(u²)`, more than `2^-21`. -/
example : 8 / 2 ^ 24 < (Ex.coef m32.u dotSeq).1 + (Ex.coef m32.u dotFma).1 := by decide +kernel
example : (Ex.coef m32.u dotSeq).1 + (Ex.coef m32.u dotFma).1 ≤ 8 / 2 ^ 24 + 1 / 2 ^ 40 := by
  decide +kernel

/-! ## 2. The rounding hypothesis on chosen operands -/

def nearB (x r : Rat) : Bool := decide ((r - x).abs ≤ m32.u * x.abs + m32.η)

def mulOk (a b : BitVec 32) : Bool :=
  match val32 a, val32 b, val32 (fpMul32 a b) with
  | some x, some y, some r => nearB (x * y) r
  | _, _, _ => true

def addOk (a b : BitVec 32) : Bool :=
  match val32 a, val32 b, val32 (fpAdd32 a b) with
  | some x, some y, some r => nearB (x + y) r
  | _, _, _ => true

def fmaOk (c a b : BitVec 32) : Bool :=
  match val32 c, val32 a, val32 b, val32 (fpFma32 c a b) with
  | some z, some x, some y, some r => nearB (x * y + z) r
  | _, _, _, _ => true

/-- Zeros, the smallest and largest subnormals, the smallest normal, numbers next to 1, ties,
    1/3, -π, large and small powers of two, the largest finite number. -/
def grid : List (BitVec 32) :=
  [0x00000000#32, 0x80000000#32, 0x00000001#32, 0x80000001#32, 0x007fffff#32, 0x00400000#32,
   0x00800000#32, 0x3f800000#32, 0x3f800001#32, 0xbf800001#32, 0x3f7fffff#32, 0x3fffffff#32,
   0x33800000#32, 0xb4000000#32, 0x3eaaaaab#32, 0xc0490fdb#32, 0x1f800000#32, 0x5f800000#32,
   0x4b7fffff#32, 0x7f7fffff#32]

example : grid.all (fun a => grid.all (fun b => mulOk a b)) = true := by decide +kernel
example : grid.all (fun a => grid.all (fun b => addOk a b)) = true := by decide +kernel
example : grid.all (fun c => grid.all (fun a => grid.all (fun b => fmaOk c a b))) = true := by
  decide +kernel

/-! ## 3. The instructions -/

-- `fmadd s0, s1, s2, s3`, `fmul s4, s1, s2`, `fadd s0, s4, s3` (llvm-mc encodings)
def iFmadd : Arm64.Instr := .fpDataProc3 0 false 2 false 3 1 0
def iFmul : Arm64.Instr := .fpDataProc2 0 2 0 1 4
def iFadd : Arm64.Instr := .fpDataProc2 0 3 2 4 0

example : Arm64.decode 0x1f020c20#32 = some iFmadd := by decide +kernel
example : Arm64.decode 0x1e220824#32 = some iFmul := by decide +kernel
example : Arm64.decode 0x1e232880#32 = some iFadd := by decide +kernel

theorem setWidth_zeroExtend (x : BitVec 32) : BitVec.setWidth 32 (BitVec.zeroExtend 128 x) = x := by
  apply BitVec.eq_of_toNat_eq; simp

theorem exec_fmadd (s : Arm64.State) :
    (A64.exec iFmadd s).readVReg32 0 = fpFma32 (s.readVReg32 3) (s.readVReg32 1) (s.readVReg32 2) := by
  simp [iFmadd, A64.exec, execInstWithSvc, Arm64.State.readVReg32, Arm64.State.writeVReg32,
    Arm64.State.readVReg128, Arm64.State.writeVReg128, Arm64.State.orFpsr, Arm64.State.advancePC, VRegFile.read,
    VRegFile.write, evalFp3Op32, fp3Op, fpFma32]
  exact setWidth_zeroExtend _

theorem exec_fmul_4 (s : Arm64.State) :
    (A64.exec iFmul s).readVReg32 4 = fpMul32 (s.readVReg32 1) (s.readVReg32 2) := by
  simp [iFmul, A64.exec, execInstWithSvc, Arm64.State.readVReg32, Arm64.State.writeVReg32,
    Arm64.State.readVReg128, Arm64.State.writeVReg128, Arm64.State.orFpsr, Arm64.State.advancePC,
    VRegFile.read, VRegFile.write, evalFp2Op32, fp2Op, fpMul32]
  exact setWidth_zeroExtend _

theorem exec_fmul_3 (s : Arm64.State) : (A64.exec iFmul s).readVReg32 3 = s.readVReg32 3 := by
  simp [iFmul, A64.exec, execInstWithSvc, Arm64.State.readVReg32, Arm64.State.writeVReg32,
    Arm64.State.readVReg128, Arm64.State.writeVReg128, Arm64.State.orFpsr, Arm64.State.advancePC,
    VRegFile.read, VRegFile.write]

theorem exec_fadd (s : Arm64.State) :
    (A64.exec iFadd s).readVReg32 0 = fpAdd32 (s.readVReg32 4) (s.readVReg32 3) := by
  simp [iFadd, A64.exec, execInstWithSvc, Arm64.State.readVReg32, Arm64.State.writeVReg32,
    Arm64.State.readVReg128, Arm64.State.writeVReg128, Arm64.State.orFpsr, Arm64.State.advancePC,
    VRegFile.read, VRegFile.write, evalFp2Op32, fp2Op, fpAdd32]
  exact setWidth_zeroExtend _

theorem exec_fmul_fadd (s : Arm64.State) :
    (A64.exec iFadd (A64.exec iFmul s)).readVReg32 0 =
      fpAdd32 (fpMul32 (s.readVReg32 1) (s.readVReg32 2)) (s.readVReg32 3) := by
  rw [exec_fadd, exec_fmul_4, exec_fmul_3]

/-- **End to end on instructions**: from any state whose s1, s2, s3 hold finite numbers `a`,
    `b`, `c`, with `a·b`, `fl(a·b) + c` and `fma` finite, the `s0` of `fmul; fadd` and of
    `fmadd` differ by at most `(3u + u²)(|a·b| + |c|) + (3 + u)·2^-150`, `u = 2^-24`.
    Assumed: `Rounding32`. -/
theorem fmadd_vs_fmul_fadd (H : Rounding32) (s : Arm64.State) {a b c : Rat}
    (ha : val32 (s.readVReg32 1) = some a) (hb : val32 (s.readVReg32 2) = some b)
    (hc : val32 (s.readVReg32 3) = some c)
    (fL : Finite32 (fun _ => s.readVReg32 1) (fun _ => s.readVReg32 2) (fun _ => s.readVReg32 3) mulAdd)
    (fR : Finite32 (fun _ => s.readVReg32 1) (fun _ => s.readVReg32 2) (fun _ => s.readVReg32 3) fmaOne) :
    ∃ rL rR, val32 ((A64.exec iFadd (A64.exec iFmul s)).readVReg32 0) = some rL ∧
      val32 ((A64.exec iFmadd s).readVReg32 0) = some rR ∧
      (rL - rR).abs ≤ (3 / 2 ^ 24 + 1 / 2 ^ 48) * ((a * b).abs + c.abs) + (3 + 1 / 2 ^ 24) / 2 ^ 150 := by
  rw [exec_fmul_fadd, exec_fmadd]
  exact fma_mul_add (xs := fun _ => s.readVReg32 1) (ys := fun _ => s.readVReg32 2)
    (zs := fun _ => s.readVReg32 3) (vx := fun _ => a) (vy := fun _ => b) (vz := fun _ => c) H
    (fun _ => ha) (fun _ => hb) (fun _ => hc) fL fR

/-! ## Axioms -/

/-- info: 'NoCompiler.FP.Tests.fmadd_vs_fmul_fadd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms fmadd_vs_fmul_fadd
/-- info: 'NoCompiler.FP.dot4_seq_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms NoCompiler.FP.dot4_seq_pair
/-- info: 'NoCompiler.FP.Ex.approx_of_perm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms NoCompiler.FP.Ex.approx_of_perm

end NoCompiler.FP.Tests
