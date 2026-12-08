import NoCompiler.ISA.AArch64.Rel.CallEntry

open NoCompiler NoCompiler.A64.Rel

-- First measured Keyword INT8 state-shift call, after the resolved PLT transfer.
private def stateShiftLoans : Perm := ⟨[], [⟨0x2e0940, 512⟩, ⟨0x400000, 0⟩]⟩
private def call : CallEntry :=
  ⟨0x29bf80, [(0, 0x2e0940), (1, 0x2e0941), (2, 511)], 0, stateShiftLoans⟩
private def arena : Perm := ⟨[⟨0x2dc628, 8⟩], [⟨0x2e0000, 4096⟩, ⟨0x3ff000, 4096⟩]⟩

example : call.checkResources arena 0x400000 = true := by decide +kernel
example : call.checkResources arena 0x400008 = false := by decide +kernel
example : call.checkResources ⟨[⟨0x2e0000, 4096⟩], [⟨0x3ff000, 4096⟩]⟩ 0x400000 = false :=
  by decide +kernel

example (s : Arm64.State) (target : s.pc = 0x29bf80) (live : s.status = .Running)
    (dst : s.readReg64 (.gpr 0) = 0x2e0940) (src : s.readReg64 (.gpr 1) = 0x2e0941)
    (len : s.readReg64 (.gpr 2) = 511) (sp : s.sp = 0x400000) :
    call.Holds arena s := by
  apply CallEntry.sound
  simp only [CallEntry.check, call, List.all_cons, List.all_nil, target, live, dst, src, len, sp]
  decide +kernel

-- Independent fixture: a nonzero frame, read-only arguments, and a different address layout.
private def framed : CallEntry :=
  ⟨0x1234, [(4, 0x9100)], 32, ⟨[⟨0x9100, 24⟩], []⟩⟩

example : framed.checkResources ⟨[⟨0x9100, 24⟩], [⟨0x7fc0, 64⟩]⟩ 0x8000 = true := by
  decide +kernel
example : framed.checkResources ⟨[⟨0x9100, 24⟩], [⟨0x7ff0, 16⟩]⟩ 0x8000 = false := by
  decide +kernel

example (s : Arm64.State) (pc : s.pc = 0x1238) :
    framed.check arena s = false := by
  simp [CallEntry.check, framed, pc]
