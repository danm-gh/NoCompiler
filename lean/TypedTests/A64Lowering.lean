import NoCompiler.ISA.AArch64.Lower.Extension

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

private def memEntry : Arm64.State :=
  { entry with
    sp := 0x2000
    regs := ⟨fun i => if i = 0 then 0x2000 else if i = 1 then 0xffffffff else 0x1234⟩
    mem := Arm64.Memory.ofFn (fun a => BitVec.ofNat 8 a.toNat) (fun _ => some Arm64.Perm.rw) }

private def memory (i : Arm64.Instr) (s : Arm64.State) :=
  (Lower.lower i).map fun ops =>
    let (out, trace) := MOp.run Lower.sem ops (Lower.view s)
    (out.toOption.map fun m : MState 64 Lower.Slot Arm64.State =>
      let t := Lower.unview m
      (t.readReg64 (.gpr 0), t.sp, t.mem.read8 0x2001, t.mem.isLazyFree 0x2001), trace)

example : memory (.ldr .W64 .B8 false (.gpr 0) (.Offset .sp 1)) memEntry =
    some (some (1, 0x2000, 1, false), [.rd 0x2001 1]) := by decide +kernel

example : memory (.ldr .W64 .B8 true (.gpr 0) (.UnscaledOffset .sp (-1))) memEntry =
    some (some (0xffffffffffffffff, 0x2000, 1, false), [.rd 0x1fff 1]) := by decide +kernel

-- A pre-index load applies writeback before an aliased destination write.
example : memory (.ldr .W64 .B8 false (.gpr 0) (.PreIndex (.gpr 0) 2)) memEntry =
    some (some (2, 0x2000, 1, false), [.rd 0x2002 1]) := by decide +kernel

example : memory (.str .B8 (.gpr 2) (.PostIndex (.gpr 0) 8))
    { memEntry with regs := ⟨fun i => if i = 0 then 0x2001 else 0x1234⟩ } =
      some (some (0x2009, 0x2000, 0x34, false), [.wr 0x2001 1]) := by decide +kernel

example : memory (.ldr .W64 .B8 false (.gpr 0) (.RegOffset .sp (.gpr 1) .SXTW 1)) memEntry =
    some (some (0xfe, 0x2000, 1, false), [.rd 0x1ffe 1]) := by decide +kernel

-- Semantic negative: SP alignment is checked on the old base, even when
-- the effective address produced by pre-indexing is aligned.
example : memory (.ldr .W64 .X64 false (.gpr 0) (.PreIndex .sp (-1)))
    { memEntry with sp := 0x2001 } = some (none, []) := by decide +kernel

-- Semantic negative: an unmapped byte faults and records the attempted write.
example : memory (.str .B8 (.gpr 2) (.Offset .sp 1)) { memEntry with mem := .empty } =
    some (none, [.wr 0x2001 1]) := by decide +kernel

private def lazyEntry : Arm64.State :=
  { memEntry with
    mem := Arm64.Memory.ofFn (fun _ => 0) (fun _ => some { Arm64.Perm.rw with lazyFree := true }) }

-- A store clears lazyFree on the written byte, making it deterministically readable.
example : memory (.str .B8 (.gpr 2) (.Offset .sp 1)) lazyEntry =
    some (some (0x2000, 0x2000, 0x34, false), [.wr 0x2001 1]) := by decide +kernel

example : memory (.ldr .W64 .B8 false (.gpr 0) (.Offset .sp 1)) lazyEntry =
    some (none, [.rd 0x2001 1]) := by decide +kernel

-- For a post-index pair with aliased destinations, the second load wins.
example : memory (.ldp .W32 false (.gpr 0) (.gpr 0) (.PostIndex (.gpr 0) 8)) memEntry =
    some (some (0x07060504, 0x2000, 1, false), [.rd 0x2000 4, .rd 0x2004 4]) :=
  by decide +kernel

-- LDPSW sign-extends each word. The second address wraps to zero.
example : memory (.ldp .W64 true (.gpr 0) (.gpr 2) (.Offset (.gpr 0) 0))
    { memEntry with regs := ⟨fun _ => -4⟩ } =
      some (some (0xfffffffffffefdfc, 0x2000, 1, false), [.rd (-4) 4, .rd 0 4]) :=
  by decide +kernel

example : memory (.stp .W32 (.gpr 2) (.gpr 2) (.PreIndex .sp 1)) memEntry =
    some (some (0x2000, 0x2001, 0x34, false), [.wr 0x2001 4, .wr 0x2005 4]) :=
  by decide +kernel

private def halfPair : Arm64.State :=
  { memEntry with
    mem := Arm64.Memory.ofFn (fun _ => 0)
      (fun a => if a.toNat ≥ 0x2000 && a.toNat < 0x2004 then some Arm64.Perm.rw else none) }

-- Semantic negatives: failing the second range prevents either access.
example : memory (.ldp .W32 false (.gpr 0) (.gpr 2) (.Offset .sp 0)) halfPair =
    some (none, []) := by decide +kernel

example : memory (.stp .W32 (.gpr 0) (.gpr 2) (.Offset .sp 0)) halfPair =
    some (none, []) := by decide +kernel

example : observe (.adr true (.gpr 0) 16) { entry with pc := 0x1234 } =
    some (some (0x1238, 0x1010, 0x2000), []) := by decide +kernel

example : arithmetic (.addSubCarry .W32 .ADDS (.gpr 0) (.gpr 0) .xzr)
    { entry with regs := ⟨fun _ => 0x7fffffff⟩, pstate := { c := true } } =
      some (0x80000000, { n := true, v := true }) := by decide +kernel

example : arithmetic (.condCompareImm .W64 true (.gpr 0) 1 0b0110 .NE) entry =
    some (0x100000000, { z := true, c := true }) := by decide +kernel

example : observe (.condSelect .W32 .CSINC (.gpr 0) (.gpr 0) (.gpr 30) .NE) entry =
    some (some (0x1004, 0x2001, 0x2000), []) := by decide +kernel

example : observe (.dataProc1 .W64 .CLZ (.gpr 0) (.gpr 0)) entry =
    some (some (0x1004, 31, 0x2000), []) := by decide +kernel

example : observe (.dataProc2 .W64 .UDIV (.gpr 0) (.gpr 0) .xzr) entry =
    some (some (0x1004, 0, 0x2000), []) := by decide +kernel

example : observe (.dataProc3 .W64 .MADD (.gpr 0) (.gpr 30) (.gpr 30) (.gpr 0)) entry =
    some (some (0x1004, 0x104000000, 0x2000), []) := by decide +kernel

example : observe (.extr .W64 (.gpr 0) (.gpr 30) (.gpr 0) 40) entry =
    some (some (0x1004, 0x2000000000, 0x2000), []) := by decide +kernel

private def vectorEntry : Arm64.State :=
  { entry with vregs := ⟨fun i => if i = 1 then 0x400000003f800000 else 0x3f800000⟩ }

private def vectorResult (i : Arm64.Instr) (s : Arm64.State) :=
  (Lower.lower i).map fun ops =>
    let (out, trace) := MOp.run Lower.sem ops (Lower.view s)
    (out.toOption.map fun m : MState 64 Lower.Slot Arm64.State =>
      let t := Lower.unview m
      (t.pc, t.readVReg128 0, t.pstate, t.fpsr), trace)

-- FMOV S0, S1 copies the low scalar and clears the rest of the vector.
example : vectorResult (.fpDataProc1 0 0 1 0) vectorEntry =
    some (some (0x1004, 0x3f800000, { z := true }, 0), []) := by decide +kernel

-- Unmodeled FP16 faults before any access or architectural write.
example : vectorResult (.fpDataProc1 3 0 1 0) vectorEntry = some (none, []) :=
  by decide +kernel

private def dotInstruction : Ext.Instr :=
  .dot { unsigned := true, q := false, rd := 0, rn := 1, rm := 1, index := none }

private def dotResult :=
  (Lower.lowerExt dotInstruction).bind fun ops =>
    let s := { vectorEntry with vregs := ⟨fun i => if i = 1 then 0x0101010101010101 else 1⟩ }
    (MOp.run Lower.sem ops (Lower.view s)).1.toOption.map fun m : MState 64 Lower.Slot Arm64.State =>
      let t := Lower.unview m
      (t.pc, t.readVReg128 0)

example : dotResult = some (0x1004, 0x400000005) := by decide +kernel

example : vectorResult (.simdLd1r false 0 .sp false 31 0)
    { memEntry with sp := 0x2010 } =
      some (some (0x1004, 0x1010101010101010, { z := true }, 0), [.rd 0x2010 1]) :=
  by decide +kernel

private def svcHandoff (s : Arm64.State) :=
  (Lower.lowerWithSvc (.system false 0)).map fun ops =>
    let (out, trace) := MOp.run Lower.sem ops (Lower.view s)
    (out.handoff.map (fun m : MState 64 Lower.Slot Arm64.State => m.pc), trace)

example : svcHandoff entry = some (some 0x1000, []) := by decide +kernel
example : svcHandoff { entry with status := .Halted } = some (none, []) := by decide +kernel

-- Other immediate values and BRK are unsupported.
example : Lower.isaAll.checkTransfer (.inl (.system false 1)) (fun _ => true) = false :=
  by decide +kernel
example : Lower.isaAll.checkTransfer (.inl (.system true 0)) (fun _ => true) = false :=
  by decide +kernel

private def svcWrite : Arm64.State :=
  { memEntry with regs := ⟨fun i => if i = 8 then 64 else if i = 1 then 0x2000 else if i = 2 then 1 else 0⟩ }

-- Semantic negative: an empty micro-op trace does not authorize the syscall buffer.
example : ¬ Lower.isaWithSvc.InstrOk ⟨[], []⟩ (.system false 0) svcWrite := by
  change ¬ sysEnv.Ok _ _
  rintro ⟨c, hc, hn, hp⟩
  simp only [sysEnv, linux, linuxCalls, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl
  · contradiction
  · have hin : (linuxCalls[1]'(by decide)).inBuf svcWrite 0x2000 := by
      change (0x2000#64 - 0x2000#64).toNat < (1#64).toNat
      decide +kernel
    simpa [NoCompiler.Shared.Perm.readable, SysCall.writes] using hp 0x2000 hin
  · contradiction
  · contradiction


-- The two limbs of a Q register occupy consecutive little-endian words.
example : vectorResult (.ldrSimd .Q128 0 (.Offset .sp 0)) memEntry =
    some (some (0x1004, 0x0f0e0d0c0b0a09080706050403020100, { z := true }, 0),
      [.rd 0x2000 8, .rd 0x2008 8]) := by decide +kernel

private def firstVectorOnly : Arm64.State :=
  { memEntry with mem := (Arm64.Memory.ofFn (fun _ => 0)
      (fun a => if 0x2000 ≤ a ∧ a < 0x2010 then some Arm64.Perm.rw else none)) }

-- The second register of a pair faults before any trace or architectural effect.
example : vectorResult (.ldpSimd .Q128 0 1 (.PostIndex .sp 32)) firstVectorOnly =
    some (none, []) := by decide +kernel
example : memory (.stpSimd .Q128 0 1 (.PostIndex .sp 32)) firstVectorOnly =
    some (none, []) := by decide +kernel

-- Structure loads wrap V31 to V0 and write back the original base.
example : vectorResult (.simdLdSt1Multi true false 0 2 .sp true 31 31) memEntry =
    some (some (0x1004, 0x0f0e0d0c0b0a0908, { z := true }, 0),
      [.rd 0x2000 8, .rd 0x2008 8]) := by decide +kernel
example : memory (.simdLdSt1Multi false false 0 2 .sp true 31 31) memEntry =
    some (some (0x2000, 0x2010, 0, false), [.wr 0x2000 8, .wr 0x2008 8]) := by decide +kernel


-- ADDV sums the low eight byte lanes, while ORR writes the whole D vector.
private def laneEntry : Arm64.State :=
  { vectorEntry with vregs := ⟨fun n => if n = 2 then 0x0202020202020202 else 0x0101010101010101⟩ }

example : vectorResult (.simdAcrossLanes false false 0 0b11011 1 0) laneEntry =
    some (some (0x1004, 8, { z := true }, 0), []) := by decide +kernel
example : vectorResult (.simdThreeSame false false 2 2 0b00011 1 0) laneEntry =
    some (some (0x1004, 0x0303030303030303, { z := true }, 0), []) := by decide +kernel
example : vectorResult (.simdImmShift false false 0 1 0b11100 2 0) laneEntry =
    some (some (0x1004, 0x2222222222222222, { z := true }, 0), []) := by decide +kernel

-- Both unallocated forms rejected by A64.access fail closed at lowering.
example : Lower.isaAll.checkTransfer (.inl (.simdImmShift false false 0 0 1 0 0))
    (fun _ => true) = false := by decide +kernel
example : Lower.isaAll.checkTransfer (.inl (.simdImmShift false false 1 0 0b11101 0 0))
    (fun _ => true) = false := by decide +kernel


-- FMOV in both directions, including a high-lane write that preserves the old low half.
example : observe (.fmovGprVec true 1 0 6 1 0) vectorEntry =
    some (some (0x1004, 0x400000003f800000, 0x2000), []) := by decide +kernel
example : vectorResult (.fmovGprVec true 2 1 7 0 0) vectorEntry =
    some (some (0x1004, 0x100000000000000003f800000, { z := true }, 0), []) :=
  by decide +kernel

-- FCVTZS of 1.0 with one fractional bit produces the fixed-point encoding 2.
example : observe (.fpFixedConv false 0 3 0 63 1 0) vectorEntry =
    some (some (0x1004, 2, 0x2000), []) := by decide +kernel
example : observe (.simdInsDup false false 1 7 1 0) laneEntry =
    some (some (0x1004, 1, 0x2000), []) := by decide +kernel

example : observe (.fmovGprVec false 3 0 6 1 0) vectorEntry =
    some (none, []) := by decide +kernel
example : observe (.fpFixedConv false 0 3 0 31 1 0) vectorEntry =
    some (none, []) := by decide +kernel
example : vectorResult (.simdInsDup false false 0 1 0 0) vectorEntry =
    some (none, []) := by decide +kernel

#print axioms Lower.isaWithSvc
#print axioms Lower.isaAll
#print axioms Lower.isa
#print axioms Lower.run_lower

end TypedTests.A64Lowering
