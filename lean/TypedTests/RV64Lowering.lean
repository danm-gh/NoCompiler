import NoCompiler.ISA.RV64.Lower

/-!
Kernel tests of the RV64 lowering (`NoCompiler/RV64/Lower.lean`): lowered runs on concrete
states, each checked against the value the RV64 semantics gives and against `exec` itself.
-/
namespace TypedTests.RV64Lowering

open NoCompiler NoCompiler.Shared

/-- Little-endian bytes 0x11, 0x22, … from address 0x2000; 0xee elsewhere. -/
private def mem0 : Word → NoCompiler.Byte := fun a =>
  if 0x2000#64 ≤ a && a < 0x2010#64 then BitVec.ofNat 8 (0x11 * ((a - 0x2000#64).toNat + 1)) else 0xee

private def entry : State :=
  { regs := fun r => if r = 1 then 0x2000#64 else if r = 2 then 0xfffffffffffffffd#64
      else if r = 3 then 7#64 else 0,
    pc := 0x1000#64, mem := mem0, trace := [], exit := none }

/-- The lowered run, projected on the pc and registers x0 … x5. -/
private def run (i : Instr) (s : State := entry) : Option (Option (Word × List Word)) :=
  (RV64.Lower.lower i).map fun ops =>
    (MOp.run RV64.Lower.sem ops (RV64.Lower.view s)).1.toOption.map fun m =>
      (m.pc, (List.range 6).map fun n => m.reg (some (Fin.ofNat 32 n)))

/-- The same projection of the RV64 step. -/
private def step (i : Instr) (s : State := entry) : Option (Word × List Word) :=
  (exec i s).map fun s' => (s'.pc, (List.range 6).map fun n => s'.reg (Fin.ofNat 32 n))

private def regs (r4 : Word) : List Word := [0, 0x2000, 0xfffffffffffffffd, 7, r4, 0]

-- Arithmetic stated directly.
example : run (.iop .addi 4 3 0x7ff) = some (some (0x1004, regs 0x806)) := by decide +kernel
example : run (.iop .addi 4 3 0x7ff) = some (step (.iop .addi 4 3 0x7ff)) := by decide +kernel
example : run (.rop .sh3add 4 3 1) = some (some (0x1004, regs 0x2038)) := by decide +kernel
example : run (.rop .sra 4 2 3) = some (some (0x1004, regs 0xffffffffffffffff)) := by decide +kernel
example : run (.shift .srli 4 2 60) = some (some (0x1004, regs 0xf)) := by decide +kernel
example : run (.lui 4 0x80000) = some (some (0x1004, regs 0xffffffff80000000)) := by decide +kernel
example : run (.auipc 4 1) = some (some (0x1004, regs 0x2000)) := by decide +kernel

-- Opaque operations (Machine.lean's own functions).
example : run (.rop .mulhu 4 2 2) = some (some (0x1004, regs 0xfffffffffffffffa)) := by decide +kernel
example : run (.rop .divu 4 1 3) = some (step (.rop .divu 4 1 3)) := by decide +kernel
example : run (.rop .div 4 1 0) = some (some (0x1004, regs 0xffffffffffffffff)) := by decide +kernel
example : run (.rop .slt 4 2 3) = some (some (0x1004, regs 1)) := by decide +kernel
example : run (.rwop .addw 4 2 3) = some (some (0x1004, regs 4)) := by decide +kernel
example : run (.uop .cpop 4 2) = some (some (0x1004, regs 63)) := by decide +kernel
example : run (.uop .rev8 4 1) = some (step (.uop .rev8 4 1)) := by decide +kernel
example : run (.shiftw .sraiw 4 2 1) = some (some (0x1004, regs 0xfffffffffffffffe)) := by decide +kernel

-- Writes to x0 are dropped; reads of x0 give 0.
example : run (.iop .addi 0 3 1) = some (some (0x1004, regs 0)) := by decide +kernel
example : run (.rop .add 4 0 3) = some (some (0x1004, regs 7)) := by decide +kernel
example : run (.uop .clz 0 3) = some (step (.uop .clz 0 3)) := by decide +kernel

-- Loads: width, sign extension, alignment.
example : run (.load .lw 4 1 4) = some (some (0x1004, regs 0xffffffff88776655)) := by decide +kernel
example : run (.load .lb 4 1 8) = some (some (0x1004, regs 0xffffffffffffff99)) := by decide +kernel
example : run (.load .ld 4 1 0) = some (step (.load .ld 4 1 0)) := by decide +kernel
example : run (.load .lh 4 1 1) = some none := by decide +kernel
example : step (.load .lh 4 1 1) = none := by decide +kernel
example : run (.load .ld 0 1 0) = some (some (0x1004, regs 0)) := by decide +kernel

-- Stores: the bytes written, read back.
private def storeBytes : Option (List NoCompiler.Byte) :=
  (RV64.Lower.lower (.store .sh 1 2 2)).bind fun ops =>
    (MOp.run RV64.Lower.sem ops (RV64.Lower.view entry)).1.toOption.map fun m =>
      (List.range 5).map fun n => m.mem (0x2000#64 + BitVec.ofNat 64 n)

example : storeBytes = some [0x11, 0x22, 0xfd, 0xff, 0x55] := by decide +kernel
example : run (.store .sw 1 2 2) = some none := by decide +kernel

-- Control: the jalr target is read before rd is written (rd = rs1).
example : run (.jalr 1 1 0x10) = some (some (0x2010, [0, 0x1004, 0xfffffffffffffffd, 7, 0, 0])) := by
  decide +kernel
example : run (.jalr 1 1 0x11) = some (step (.jalr 1 1 0x11)) := by decide +kernel
example : run (.jalr 1 1 0x12) = some none := by decide +kernel
example : run (.jal 5 0x20) = some (some (0x1020, [0, 0x2000, 0xfffffffffffffffd, 7, 0, 0x1004])) := by
  decide +kernel
example : run (.jal 5 0x2) = some none := by decide +kernel
example : run (.branch .blt 2 3 0x40) = some (some (0x1040, regs 0)) := by decide +kernel
example : run (.branch .bltu 2 3 0x40) = some (some (0x1004, regs 0)) := by decide +kernel
example : run (.branch .beq 0 0 0x6) = some none := by decide +kernel

-- unimp faults; ecall hands the state to the environment unchanged (a trap, no accesses).
example : run .unimp = some none := by decide +kernel
example : run .ecall = some none := by decide +kernel

/-- The state handed over by the lowered run, projected like `run`. -/
private def trapAt (i : Instr) (s : State := entry) : Option (Option (Word × List Word)) :=
  (RV64.Lower.lower i).map fun ops =>
    (MOp.run RV64.Lower.sem ops (RV64.Lower.view s)).1.handoff.map fun m =>
      (m.pc, (List.range 6).map fun n => m.reg (some (Fin.ofNat 32 n)))

example : trapAt .ecall = some (some (0x1000, regs 0)) := by decide +kernel
example : (RV64.Lower.lower .ecall).map (fun ops => (MOp.run RV64.Lower.sem ops (RV64.Lower.view entry)).2.length)
    = some 0 := by decide +kernel
example : trapAt (.iop .addi 4 3 1) = some none := by decide +kernel

end TypedTests.RV64Lowering
