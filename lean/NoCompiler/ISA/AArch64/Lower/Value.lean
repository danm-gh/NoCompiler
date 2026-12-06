import NoCompiler.ISA.AArch64.Machine

namespace NoCompiler.A64.Lower

/-- ISA value operations that need more than the shared bit-vector expressions.
Each operation receives only its explicit scalar inputs. -/
inductive ValueOp where
  | bitfield (w : Arm64.RegWidth) (op : Arm64.BitfieldOp) (r s : Nat)
  | unary (w : Arm64.RegWidth) (op : Arm64.DataProc1Op)
  | binary (w : Arm64.RegWidth) (op : Arm64.DataProc2Op)
  | multiplyHigh (w : Arm64.RegWidth) (signed : Bool)
  | crc (crc32c : Bool) (size : Arm64.MemWidth)

/-- Reuse the native value evaluator when it is exposed through a register-writing
function. Only its result register is projected back into the lowering. -/
def scalarInputs (xs : List Word) : Arm64.State :=
  { regs := ⟨fun i => xs[i.toNat]?.getD 0⟩ }

def ValueOp.eval (op : ValueOp) (xs : List Word) : Word :=
  let x := xs[0]?.getD 0
  let y := xs[1]?.getD 0
  let inputs := scalarInputs xs
  match op with
  | .bitfield w o r s => (Arm64.execBitfield w o .sp (.gpr 1) r s { inputs with sp := x }).sp
  | .unary w o => (Arm64.execDataProc1 w o .sp (.gpr 0) inputs).sp
  | .binary w o => (Arm64.execDataProc2 w o .sp (.gpr 0) (.gpr 1) inputs).sp
  | .multiplyHigh w signed =>
    (Arm64.execDataProc3 w (if signed then .SMULH else .UMULH) .sp (.gpr 0) (.gpr 1) .xzr inputs).sp
  | .crc c sz => (Arm64.evalCrc32 c sz (x.truncate 32) y).zeroExtend 64

end NoCompiler.A64.Lower
