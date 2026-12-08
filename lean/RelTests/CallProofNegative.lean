import NoCompiler.Rel.Composition
import NoCompiler.ISA.RV64.Mixed

/-! Independent negative tests for the shared call contract (`Core.CallContract`).
Each rejected boundary differs from an accepted one in a single field: the entry target,
a delegated or stack permission, or the return link. A last test shows that a callee
which leaves through another register cannot meet the return contract. -/
namespace RelTests.CallProofNegative
open NoCompiler NoCompiler.Rel

/-! ### RV64 (fixed width): concrete states, decided by the kernel -/

private def parent : Perm := ⟨[⟨0x9000, 64⟩], [⟨0xa000, 64⟩, ⟨0x7f00, 0x100⟩]⟩

private def contract : Core.CallContract rv64Target where
  target := 0x2000
  returnAddr := some 0x1004
  callee := [(0x2000, 16)]
  arguments := [(10, 0x9000), (11, 0xa000)]
  stackBytes := 32
  loans := ⟨[⟨0x9000, 8⟩], [⟨0xa000, 16⟩]⟩

private def regs (ra sp : Word) (r : Reg) : Word :=
  if r = Reg.ra then ra else if r = Reg.sp then sp
  else if r = 10 then 0x9000 else if r = 11 then 0xa000 else 0

private def entry (pc ra sp : Word) : State := ⟨regs ra sp, pc, fun _ => 0, [], none⟩

-- Accepted boundary.
example : contract.check parent (entry 0x2000 0x1004 0x8000) = true := by decide +kernel
-- Wrong target: the transfer reached the next word, not the callee entry.
example : contract.check parent (entry 0x2004 0x1004 0x8000) = false := by decide +kernel
-- Wrong return: a different link, and a link inside the callee.
example : contract.check parent (entry 0x2000 0x1008 0x8000) = false := by decide +kernel
example : ({contract with returnAddr := none}).check parent (entry 0x2000 0x2008 0x8000) = false :=
  by decide +kernel
-- Missing permissions: the write loan exceeds the parent, the read loan is absent,
-- and the 32-byte frame below `sp` is not writable.
example : ({contract with loans := ⟨[⟨0x9000, 8⟩], [⟨0xa000, 65⟩]⟩}).check parent
    (entry 0x2000 0x1004 0x8000) = false := by decide +kernel
example : contract.check ⟨[], [⟨0xa000, 64⟩, ⟨0x7f00, 0x100⟩]⟩
    (entry 0x2000 0x1004 0x8000) = false := by decide +kernel
example : contract.check parent (entry 0x2000 0x1004 0x7f10) = false := by decide +kernel
-- Exited process and wrong argument.
example : contract.check parent {entry 0x2000 0x1004 0x8000 with exit := some 0} = false := by
  decide +kernel
example : ({contract with arguments := [(10, 0x9001)]}).check parent
    (entry 0x2000 0x1004 0x8000) = false := by decide +kernel

/-! ### Target-side ABI: link alignment differs between the RV64 profiles -/

private def mixedContract : Core.CallContract RV64Mixed.rv64MixedTarget :=
  { contract with returnAddr := some 0x1002 }
private def rv64Halfword : Core.CallContract rv64Target :=
  { contract with returnAddr := some 0x1002 }

-- A compressed call links PC+2: the mixed profile accepts a halfword link, fixed RV64 does not.
example : mixedContract.check parent { integer := entry 0x2000 0x1002 0x8000, fp := fun _ => 0 } = true := by
  decide +kernel
example : rv64Halfword.check parent (entry 0x2000 0x1002 0x8000) = false := by decide +kernel

/-! ### AArch64: symbolic entry states -/

section A64
open NoCompiler.A64 NoCompiler.A64.Rel

private def armContract : Core.CallContract a64Target where
  target := 0x29bf80
  returnAddr := some 0x254450
  callee := [(0x29be80, 0x1c0)]
  arguments := [(0, 0x2e0940), (1, 0x2e0941), (2, 511)]
  stackBytes := 0
  loans := ⟨[], [⟨0x2e0940, 512⟩]⟩
private def arena : Perm := ⟨[⟨0x2dc628, 8⟩], [⟨0x2e0000, 4096⟩]⟩

private theorem armLoans : checkLoans ⟨[], [⟨0x2e0940, 512⟩]⟩ arena = true := by decide +kernel

example (s : Arm64.State) (pc : s.pc = 0x29bf80) (live : s.status = .Running)
    (x0 : s.readReg64 (.gpr 0) = 0x2e0940) (x1 : s.readReg64 (.gpr 1) = 0x2e0941)
    (x2 : s.readReg64 (.gpr 2) = 511) (lr : s.readReg64 (.gpr 30#5) = 0x254450)
    (sp : s.sp = 0x400000) : armContract.check arena s = true := by
  simp only [Core.CallContract.check, armContract, a64Target, List.all_cons, List.all_nil,
    pc, live, x0, x1, x2, lr, sp, armLoans]
  decide +kernel

-- Wrong target (a PLT stub address instead of the resolved function).
example (s : Arm64.State) (pc : s.pc = 0x2b5f50) : armContract.check arena s = false := by
  simp [Core.CallContract.check, armContract, a64Target, pc]

-- Wrong return: x30 names the instruction after the continuation.
example (s : Arm64.State) (pc : s.pc = 0x29bf80) (lr : s.readReg64 (.gpr 30#5) = 0x254454) :
    armContract.check arena s = false := by
  simp [Core.CallContract.check, armContract, a64Target, pc, lr]

-- Missing permission: the parent maps the state buffer read-only.
example (s : Arm64.State) :
    armContract.check ⟨[⟨0x2dc628, 8⟩, ⟨0x2e0000, 4096⟩], []⟩ s = false := by
  have h : checkLoans armContract.loans ⟨[⟨0x2dc628, 8⟩, ⟨0x2e0000, 4096⟩], []⟩ = false := by
    decide +kernel
  simp only [Core.CallContract.check, a64Target] at h ⊢
  rw [h, Bool.and_false]

end A64

/-! ### A callee that returns elsewhere cannot meet the return contract -/

-- `jalr x0, 0(t0)`: the callee leaves through t0 instead of ra.
private def wrongReturn : Code := ⟨0x2000, #[0x00028067]⟩
private def calleeDom : Dom := [(0x2000, 4)]

private def atEntry : State :=
  ⟨fun r => if r = Reg.ra then 0x1004 else if r = 5 then 0x3000 else 0, 0x2000, fun _ => 0, [], none⟩

theorem wrongReturn_not_exec (P : Perm) :
    ¬ Exec wrongReturn P calleeDom (fun v => v.pc = 0x1004) atEntry := by
  intro h
  have instr : wrongReturn.instr 0x2000 = some (.jalr 0 5 0) := by decide +kernel
  have run : exec (.jalr 0 5 0) atEntry = some (atEntry.setPc 0x3000) := by
    have h5 : ((5 : Reg) = Reg.ra) = False := by decide
    simp [exec, jumpTo, aligned, atEntry, State.reg, State.setReg, h5]
  have step : Step wrongReturn P atEntry (atEntry.setPc 0x3000) := .exec rfl instr trivial run
  cases h with
  | done hq => exact absurd hq.2 (by decide)
  | step _ _ next =>
    cases next _ step with
    | done hq => exact absurd hq.2 (by decide)
    | step inside _ _ => exact absurd inside (by decide)

end RelTests.CallProofNegative
