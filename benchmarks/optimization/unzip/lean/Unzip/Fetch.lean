import Unzip.Code

/-! Which instruction is at each pc of the region (generated from `Unzip.Code`; each by `rfl`,
    the kernel decoding the word). `iL k`/`iR k`: word `k` of crc32 in the original / the patched image. -/
namespace NoCompiler.Unzip.Code
open NoCompiler

theorem iL9 : A64.instrAt codeL 0x21cb30#64 = some (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x13#5) 0x008#12 false) := by rfl
theorem iL10 : A64.instrAt codeL 0x21cb34#64 = some (Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.ORN) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x15#5) (Arm64.ShiftType.LSL) 0) := by rfl
theorem iL11 : A64.instrAt codeL 0x21cb38#64 = some (Arm64.Instr.bCond (Arm64.CondCode.CC) 0x00000000000000bc#64) := by rfl
theorem iL12 : A64.instrAt codeL 0x21cb3c#64 = some (Arm64.Instr.ldr (Arm64.RegWidth.W32) (Arm64.MemWidth.B8) false (Arm64.Reg.gpr 0x09#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x14#5) 0x0000000000000000#64)) := by rfl
theorem iL13 : A64.instrAt codeL 0x21cb40#64 = some (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUB) (Arm64.Reg.gpr 0x13#5) (Arm64.Reg.gpr 0x13#5) 0x008#12 false) := by rfl
theorem iL14 : A64.instrAt codeL 0x21cb44#64 = some (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x13#5) 0x007#12 false) := by rfl
theorem iL15 : A64.instrAt codeL 0x21cb48#64 = some (Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x08#5) (Arm64.ShiftType.LSL) 0) := by rfl
theorem iL16 : A64.instrAt codeL 0x21cb4c#64 = some (Arm64.Instr.logicalImm (Arm64.RegWidth.W64) (Arm64.LogicalOp.AND) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x09#5) 0x00000000000000ff#64) := by rfl
theorem iL17 : A64.instrAt codeL 0x21cb50#64 = some (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x09#5) (Arm64.AddrMode.RegOffset (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.gpr 0x09#5) (Arm64.ExtendType.UXTX) 3)) := by rfl
theorem iL18 : A64.instrAt codeL 0x21cb54#64 = some (Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x08#5) (Arm64.ShiftType.LSR) 8) := by rfl
theorem iL19 : A64.instrAt codeL 0x21cb58#64 = some (Arm64.Instr.ldr (Arm64.RegWidth.W32) (Arm64.MemWidth.B8) false (Arm64.Reg.gpr 0x09#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x14#5) 0x0000000000000001#64)) := by rfl
theorem iL20 : A64.instrAt codeL 0x21cb5c#64 = some (Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x08#5) (Arm64.ShiftType.LSL) 0) := by rfl
theorem iL21 : A64.instrAt codeL 0x21cb60#64 = some (Arm64.Instr.logicalImm (Arm64.RegWidth.W64) (Arm64.LogicalOp.AND) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x09#5) 0x00000000000000ff#64) := by rfl
theorem iL22 : A64.instrAt codeL 0x21cb64#64 = some (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x09#5) (Arm64.AddrMode.RegOffset (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.gpr 0x09#5) (Arm64.ExtendType.UXTX) 3)) := by rfl
theorem iL23 : A64.instrAt codeL 0x21cb68#64 = some (Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x08#5) (Arm64.ShiftType.LSR) 8) := by rfl
theorem iL24 : A64.instrAt codeL 0x21cb6c#64 = some (Arm64.Instr.ldr (Arm64.RegWidth.W32) (Arm64.MemWidth.B8) false (Arm64.Reg.gpr 0x09#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x14#5) 0x0000000000000002#64)) := by rfl
theorem iL25 : A64.instrAt codeL 0x21cb70#64 = some (Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x08#5) (Arm64.ShiftType.LSL) 0) := by rfl
theorem iL26 : A64.instrAt codeL 0x21cb74#64 = some (Arm64.Instr.logicalImm (Arm64.RegWidth.W64) (Arm64.LogicalOp.AND) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x09#5) 0x00000000000000ff#64) := by rfl
theorem iL27 : A64.instrAt codeL 0x21cb78#64 = some (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x09#5) (Arm64.AddrMode.RegOffset (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.gpr 0x09#5) (Arm64.ExtendType.UXTX) 3)) := by rfl
theorem iL28 : A64.instrAt codeL 0x21cb7c#64 = some (Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x08#5) (Arm64.ShiftType.LSR) 8) := by rfl
theorem iL29 : A64.instrAt codeL 0x21cb80#64 = some (Arm64.Instr.ldr (Arm64.RegWidth.W32) (Arm64.MemWidth.B8) false (Arm64.Reg.gpr 0x09#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x14#5) 0x0000000000000003#64)) := by rfl
theorem iL30 : A64.instrAt codeL 0x21cb84#64 = some (Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x08#5) (Arm64.ShiftType.LSL) 0) := by rfl
theorem iL31 : A64.instrAt codeL 0x21cb88#64 = some (Arm64.Instr.logicalImm (Arm64.RegWidth.W64) (Arm64.LogicalOp.AND) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x09#5) 0x00000000000000ff#64) := by rfl
theorem iL32 : A64.instrAt codeL 0x21cb8c#64 = some (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x09#5) (Arm64.AddrMode.RegOffset (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.gpr 0x09#5) (Arm64.ExtendType.UXTX) 3)) := by rfl
theorem iL33 : A64.instrAt codeL 0x21cb90#64 = some (Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x08#5) (Arm64.ShiftType.LSR) 8) := by rfl
theorem iL34 : A64.instrAt codeL 0x21cb94#64 = some (Arm64.Instr.ldr (Arm64.RegWidth.W32) (Arm64.MemWidth.B8) false (Arm64.Reg.gpr 0x09#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x14#5) 0x0000000000000004#64)) := by rfl
theorem iL35 : A64.instrAt codeL 0x21cb98#64 = some (Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x08#5) (Arm64.ShiftType.LSL) 0) := by rfl
theorem iL36 : A64.instrAt codeL 0x21cb9c#64 = some (Arm64.Instr.logicalImm (Arm64.RegWidth.W64) (Arm64.LogicalOp.AND) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x09#5) 0x00000000000000ff#64) := by rfl
theorem iL37 : A64.instrAt codeL 0x21cba0#64 = some (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x09#5) (Arm64.AddrMode.RegOffset (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.gpr 0x09#5) (Arm64.ExtendType.UXTX) 3)) := by rfl
theorem iL38 : A64.instrAt codeL 0x21cba4#64 = some (Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x08#5) (Arm64.ShiftType.LSR) 8) := by rfl
theorem iL39 : A64.instrAt codeL 0x21cba8#64 = some (Arm64.Instr.ldr (Arm64.RegWidth.W32) (Arm64.MemWidth.B8) false (Arm64.Reg.gpr 0x09#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x14#5) 0x0000000000000005#64)) := by rfl
theorem iL40 : A64.instrAt codeL 0x21cbac#64 = some (Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x08#5) (Arm64.ShiftType.LSL) 0) := by rfl
theorem iL41 : A64.instrAt codeL 0x21cbb0#64 = some (Arm64.Instr.logicalImm (Arm64.RegWidth.W64) (Arm64.LogicalOp.AND) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x09#5) 0x00000000000000ff#64) := by rfl
theorem iL42 : A64.instrAt codeL 0x21cbb4#64 = some (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x09#5) (Arm64.AddrMode.RegOffset (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.gpr 0x09#5) (Arm64.ExtendType.UXTX) 3)) := by rfl
theorem iL43 : A64.instrAt codeL 0x21cbb8#64 = some (Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x08#5) (Arm64.ShiftType.LSR) 8) := by rfl
theorem iL44 : A64.instrAt codeL 0x21cbbc#64 = some (Arm64.Instr.ldr (Arm64.RegWidth.W32) (Arm64.MemWidth.B8) false (Arm64.Reg.gpr 0x09#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x14#5) 0x0000000000000006#64)) := by rfl
theorem iL45 : A64.instrAt codeL 0x21cbc0#64 = some (Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x08#5) (Arm64.ShiftType.LSL) 0) := by rfl
theorem iL46 : A64.instrAt codeL 0x21cbc4#64 = some (Arm64.Instr.logicalImm (Arm64.RegWidth.W64) (Arm64.LogicalOp.AND) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x09#5) 0x00000000000000ff#64) := by rfl
theorem iL47 : A64.instrAt codeL 0x21cbc8#64 = some (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x09#5) (Arm64.AddrMode.RegOffset (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.gpr 0x09#5) (Arm64.ExtendType.UXTX) 3)) := by rfl
theorem iL48 : A64.instrAt codeL 0x21cbcc#64 = some (Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x08#5) (Arm64.ShiftType.LSR) 8) := by rfl
theorem iL49 : A64.instrAt codeL 0x21cbd0#64 = some (Arm64.Instr.ldr (Arm64.RegWidth.W32) (Arm64.MemWidth.B8) false (Arm64.Reg.gpr 0x09#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x14#5) 0x0000000000000007#64)) := by rfl
theorem iL50 : A64.instrAt codeL 0x21cbd4#64 = some (Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x08#5) (Arm64.ShiftType.LSL) 0) := by rfl
theorem iL51 : A64.instrAt codeL 0x21cbd8#64 = some (Arm64.Instr.logicalImm (Arm64.RegWidth.W64) (Arm64.LogicalOp.AND) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x09#5) 0x00000000000000ff#64) := by rfl
theorem iL52 : A64.instrAt codeL 0x21cbdc#64 = some (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x0a#5) (Arm64.AddrMode.RegOffset (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.gpr 0x09#5) (Arm64.ExtendType.UXTX) 3)) := by rfl
theorem iL53 : A64.instrAt codeL 0x21cbe0#64 = some (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x14#5) 0x008#12 false) := by rfl
theorem iL54 : A64.instrAt codeL 0x21cbe4#64 = some (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x14#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x09#5) (Arm64.ShiftType.LSL) 0) := by rfl
theorem iL55 : A64.instrAt codeL 0x21cbe8#64 = some (Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x08#5) (Arm64.ShiftType.LSR) 8) := by rfl
theorem iL56 : A64.instrAt codeL 0x21cbec#64 = some (Arm64.Instr.bCond (Arm64.CondCode.HI) 0xffffffffffffff50#64) := by rfl
theorem iL57 : A64.instrAt codeL 0x21cbf0#64 = some (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x14#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x09#5) (Arm64.ShiftType.LSL) 0) := by rfl
theorem iL58 : A64.instrAt codeL 0x21cbf4#64 = some (Arm64.Instr.cbz (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x13#5) 0x0000000000000020#64) := by rfl
theorem iL59 : A64.instrAt codeL 0x21cbf8#64 = some (Arm64.Instr.ldr (Arm64.RegWidth.W32) (Arm64.MemWidth.B8) false (Arm64.Reg.gpr 0x09#5) (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x14#5) 0x0000000000000001#64)) := by rfl
theorem iL60 : A64.instrAt codeL 0x21cbfc#64 = some (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.gpr 0x13#5) (Arm64.Reg.gpr 0x13#5) 0x001#12 false) := by rfl
theorem iL61 : A64.instrAt codeL 0x21cc00#64 = some (Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x08#5) (Arm64.ShiftType.LSL) 0) := by rfl
theorem iL62 : A64.instrAt codeL 0x21cc04#64 = some (Arm64.Instr.logicalImm (Arm64.RegWidth.W64) (Arm64.LogicalOp.AND) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x09#5) 0x00000000000000ff#64) := by rfl
theorem iL63 : A64.instrAt codeL 0x21cc08#64 = some (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x09#5) (Arm64.AddrMode.RegOffset (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.gpr 0x09#5) (Arm64.ExtendType.UXTX) 3)) := by rfl
theorem iL64 : A64.instrAt codeL 0x21cc0c#64 = some (Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x08#5) (Arm64.ShiftType.LSR) 8) := by rfl
theorem iL65 : A64.instrAt codeL 0x21cc10#64 = some (Arm64.Instr.bCond (Arm64.CondCode.NE) 0xffffffffffffffe8#64) := by rfl
theorem iL66 : A64.instrAt codeL 0x21cc14#64 = some (Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.ORN) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x08#5) (Arm64.ShiftType.LSL) 0) := by rfl
theorem iL67 : A64.instrAt codeL 0x21cc18#64 = some (Arm64.Instr.ldp (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x14#5) (Arm64.Reg.gpr 0x13#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000020#64)) := by rfl
theorem iL68 : A64.instrAt codeL 0x21cc1c#64 = some (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x15#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000010#64)) := by rfl
theorem iL69 : A64.instrAt codeL 0x21cc20#64 = some (Arm64.Instr.ldp (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x1d#5) (Arm64.Reg.gpr 0x1e#5) (Arm64.AddrMode.PostIndex (Arm64.Reg.sp) 0x0000000000000030#64)) := by rfl
theorem iL70 : A64.instrAt codeL 0x21cc24#64 = some (Arm64.Instr.ret (Arm64.Reg.gpr 0x1e#5)) := by rfl

theorem iR9 : A64.instrAt codeR 0x21cb30#64 = some (Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.ORN) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x15#5) (Arm64.ShiftType.LSL) 0) := by rfl
theorem iR10 : A64.instrAt codeR 0x21cb34#64 = some (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x13#5) 0x008#12 false) := by rfl
theorem iR11 : A64.instrAt codeR 0x21cb38#64 = some (Arm64.Instr.bCond (Arm64.CondCode.CC) 0x0000000000000018#64) := by rfl
theorem iR12 : A64.instrAt codeR 0x21cb3c#64 = some (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x09#5) (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x14#5) 0x0000000000000008#64)) := by rfl
theorem iR13 : A64.instrAt codeR 0x21cb40#64 = some (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUB) (Arm64.Reg.gpr 0x13#5) (Arm64.Reg.gpr 0x13#5) 0x008#12 false) := by rfl
theorem iR14 : A64.instrAt codeR 0x21cb44#64 = some (Arm64.Instr.crc32 false (Arm64.MemWidth.X64) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x09#5)) := by rfl
theorem iR15 : A64.instrAt codeR 0x21cb48#64 = some (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x13#5) 0x007#12 false) := by rfl
theorem iR16 : A64.instrAt codeR 0x21cb4c#64 = some (Arm64.Instr.bCond (Arm64.CondCode.HI) 0xfffffffffffffff0#64) := by rfl
theorem iR17 : A64.instrAt codeR 0x21cb50#64 = some (Arm64.Instr.cbz (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x13#5) 0x0000000000000014#64) := by rfl
theorem iR18 : A64.instrAt codeR 0x21cb54#64 = some (Arm64.Instr.ldr (Arm64.RegWidth.W32) (Arm64.MemWidth.B8) false (Arm64.Reg.gpr 0x09#5) (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x14#5) 0x0000000000000001#64)) := by rfl
theorem iR19 : A64.instrAt codeR 0x21cb58#64 = some (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.gpr 0x13#5) (Arm64.Reg.gpr 0x13#5) 0x001#12 false) := by rfl
theorem iR20 : A64.instrAt codeR 0x21cb5c#64 = some (Arm64.Instr.crc32 false (Arm64.MemWidth.B8) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x09#5)) := by rfl
theorem iR21 : A64.instrAt codeR 0x21cb60#64 = some (Arm64.Instr.bCond (Arm64.CondCode.NE) 0xfffffffffffffff4#64) := by rfl
theorem iR22 : A64.instrAt codeR 0x21cb64#64 = some (Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.ORN) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x08#5) (Arm64.ShiftType.LSL) 0) := by rfl
theorem iR23 : A64.instrAt codeR 0x21cb68#64 = some (Arm64.Instr.ldp (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x14#5) (Arm64.Reg.gpr 0x13#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000020#64)) := by rfl
theorem iR24 : A64.instrAt codeR 0x21cb6c#64 = some (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x15#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000010#64)) := by rfl
theorem iR25 : A64.instrAt codeR 0x21cb70#64 = some (Arm64.Instr.ldp (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x1d#5) (Arm64.Reg.gpr 0x1e#5) (Arm64.AddrMode.PostIndex (Arm64.Reg.sp) 0x0000000000000030#64)) := by rfl
theorem iR26 : A64.instrAt codeR 0x21cb74#64 = some (Arm64.Instr.ret (Arm64.Reg.gpr 0x1e#5)) := by rfl

end NoCompiler.Unzip.Code
