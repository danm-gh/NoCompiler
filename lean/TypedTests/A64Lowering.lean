import NoCompiler.A64.Lower

namespace TypedTests.A64Lowering

open NoCompiler.A64 NoCompiler.Shared

private def entry : Arm64.State :=
  { pc := 0x1000, regs := ⟨fun i => if i = 30 then 0x2000 else 0x100000000⟩,
    pstate := { z := true } }

private def observe (i : Arm64.Instr) (s : Arm64.State) :=
  (Lower.lower i).map fun ops =>
    let (out, trace) := MOp.run Lower.sem ops (Lower.view s)
    (out.toOption.map (fun (m : MState 64 Lower.Slot Arm64.State) =>
      (m.pc, m.reg (.gpr 0), m.reg (.gpr 30))), trace)

example : observe (.bCond .EQ 16) entry = some (some (0x1010, 0x100000000, 0x2000), []) :=
  by decide +kernel

example : observe (.bCond .NE 16) entry = some (some (0x1004, 0x100000000, 0x2000), []) :=
  by decide +kernel

-- CBZ W0 ignores the upper 32 bits of X0.
example : observe (.cbz .W32 false (.gpr 0) 16) entry =
    some (some (0x1010, 0x100000000, 0x2000), []) := by decide +kernel

example : observe (.tbz .W64 true (.gpr 0) 32 16) entry =
    some (some (0x1010, 0x100000000, 0x2000), []) := by decide +kernel

-- BLR X30 branches to the old X30 while installing the link.
example : observe (.blr (.gpr 30)) entry = some (some (0x2000, 0x100000000, 0x1004), []) :=
  by decide +kernel

example : observe (.moveWide .W32 .MOVN (.gpr 0) 0 0) entry =
    some (some (0x1004, 0xffffffff, 0x2000), []) := by decide +kernel

example : observe (.moveWide .W64 .MOVZ .xzr 9 0) entry =
    some (some (0x1004, 0x100000000, 0x2000), []) := by decide +kernel

private def arithmetic (i : Arm64.Instr) (s : Arm64.State) :=
  (Lower.lower i).bind fun ops =>
    (MOp.run Lower.sem ops (Lower.view s)).1.toOption.map
      fun (m : MState 64 Lower.Slot Arm64.State) => (m.reg (.gpr 0), m.flags)

-- ADDS W0, W0, #1 sets carry and zero across the 32-bit boundary.
example : arithmetic (.addSubImm .W32 .ADDS (.gpr 0) (.gpr 0) 1 false)
    { entry with regs := ⟨fun _ => 0xffffffff⟩ } =
      some (0, { z := true, c := true }) := by decide +kernel

-- SUBS X0, X0, #1 uses the old X0 for flags, even with an aliased destination.
example : arithmetic (.addSubImm .W64 .SUBS (.gpr 0) (.gpr 0) 1 false)
    { entry with regs := ⟨fun _ => 0x8000000000000000⟩ } =
      some (0x7fffffffffffffff, { c := true, v := true }) := by decide +kernel

-- MOV W0, W30 is ORR with a zero source and an unshifted register.
example : observe (.logicalShift .W32 .ORR (.gpr 0) .xzr (.gpr 30) .LSL 0) entry =
    some (some (0x1004, 0x2000, 0x2000), []) := by decide +kernel

example : arithmetic (.logicalShift .W32 .ANDS (.gpr 0) (.gpr 0) (.gpr 0) .ASR 31)
    { entry with regs := ⟨fun _ => 0x80000000⟩, pstate := { c := true, v := true } } =
      some (0x80000000, { n := true }) := by decide +kernel

example : arithmetic (.addSubShift .W64 .ADDS (.gpr 0) (.gpr 30) (.gpr 0) .LSR 32) entry =
    some (0x2001, {}) := by decide +kernel

example : arithmetic (.addSubExt .W32 .SUBS (.gpr 0) (.gpr 30) (.gpr 0) .SXTB 2)
    { entry with regs := ⟨fun i => if i = 30 then 0x2000 else 0xff⟩ } =
      some (0x2004, {}) := by decide +kernel

-- Semantic negative: a halted state cannot take an ordinary ISA step.
example : observe .nop { entry with status := .Halted } = some (none, []) := by decide +kernel

-- Unsupported: a literal load has no lowering in this profile.
example : Lower.isa.checkTransfer (.ldrLit .W64 false (.gpr 0) 16) (fun _ => true) = false :=
  by decide +kernel

#print axioms Lower.isa
#print axioms Lower.run_lower

end TypedTests.A64Lowering
