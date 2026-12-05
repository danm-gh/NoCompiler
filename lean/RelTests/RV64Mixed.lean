import NoCompiler.Rel.RV64Mixed
import NoCompiler.Deployment.MixedBinding

open NoCompiler
open NoCompiler.Rel.RV64Mixed (Image Width Operation decodeFetched execInteger Allowed)

-- Linked Micro Speech memcpy encodings and mixed-width fetch boundaries.
private def sample : Image :=
  ⟨0xbc688, #[0x79, 0x71, 0x22, 0xf0, 0x83, 0xc6, 0x07, 0x00, 0x82, 0x80]⟩

example : sample.fetch 0xbc688 = some (.compressed, 0x7179) := by decide
example : sample.fetch 0xbc68a = some (.compressed, 0xf022) := by decide
example : sample.fetch 0xbc68c = some (.ordinary, 0x0007c683) := by decide
example : sample.fetch 0xbc68d = none := by decide
example : sample.fetch 0xbc692 = none := by decide
example : (Image.mk 0x1000 #[3, 0]).fetch 0x1000 = none := by decide

example : decodeFetched (.compressed, 0x7179) =
    some (.integer (.iop .addi Reg.sp Reg.sp 0xfd0)) := by decide
example : decodeFetched (.compressed, 0xf022) =
    some (.integer (.store .sd Reg.sp Reg.s0 32)) := by decide
example : decodeFetched (.compressed, 0xc53d) =
    some (.integer (.branch .beq Reg.a0 0 110)) := by decide
example : decodeFetched (.compressed, 0xb7c9) =
    some (.integer (.jal 0 (BitVec.ofInt 21 (-62)))) := by decide
example : decodeFetched (.compressed, 0x9002) = none := by decide -- EBREAK is outside the model.
example : decodeFetched (.ordinary, 0x00813407) = some (.fld 8 Reg.sp 8) := by decide
example : decodeFetched (.ordinary, 0x00813427) = some (.fsd Reg.sp 8 8) := by decide

private def cpu : NoCompiler.State := ⟨fun r => if r = 2 then 0x800 else 0, 0x1002, fun _ => 0, [], none⟩

-- A compressed link saves PC+2.
example : ∃ t, execInteger .compressed (.jalr Reg.ra Reg.sp 0) cpu = some t ∧
    t.pc = 0x800 ∧ t.reg Reg.ra = 0x1004 :=
  ⟨_, rfl, rfl, rfl⟩

example : ∃ t, NoCompiler.Rel.RV64Mixed.exec .ordinary (.fld 0 Reg.sp 8)
    ⟨cpu, fun _ => 42⟩ = some t ∧
    t.fp 0 = 0 ∧ t.fp 1 = 42 ∧ t.integer.regs = cpu.regs ∧ t.integer.pc = 0x1006 :=
  ⟨_, rfl, rfl, rfl, rfl, rfl⟩

example : NoCompiler.Rel.RV64Mixed.exec .ordinary (.fld 8 Reg.sp 1)
    ⟨cpu, fun _ => 0⟩ = none := rfl

-- C.ADDI4SPN has discontinuous immediate fields and a reserved zero immediate.
example : decodeFetched (.compressed, 0x0030) =
    some (.integer (.iop .addi 12 Reg.sp 8)) := by decide +kernel
example : decodeFetched (.compressed, 0x0044) =
    some (.integer (.iop .addi 9 Reg.sp 4)) := by decide +kernel
example : decodeFetched (.compressed, 0x1ffc) =
    some (.integer (.iop .addi 15 Reg.sp 1020)) := by decide +kernel
example : decodeFetched (.compressed, 0x001c) = none := by decide +kernel
example : decodeFetched (.compressed, 0x070e) =
    some (.integer (.shift .slli 14 14 3)) := by decide +kernel
example : decodeFetched (.ordinary, 0x00412007) = some (.flw 0 Reg.sp 4) := by decide +kernel
example : decodeFetched (.ordinary, 0x00012227) = some (.fsw Reg.sp 0 4) := by decide +kernel
example : decodeFetched (.ordinary, 0xf0050053) = some (.fmvToFp false 0 Reg.a0) := by decide +kernel
example : decodeFetched (.ordinary, 0xe0000553) = some (.fmvFromFp false Reg.a0 0) := by decide +kernel
example : decodeFetched (.ordinary, 0xf2050053) = some (.fmvToFp true 0 Reg.a0) := by decide +kernel
example : decodeFetched (.ordinary, 0xe2000553) = some (.fmvFromFp true Reg.a0 0) := by decide +kernel
example : decodeFetched (.ordinary, 0xe0100553) = none := by decide +kernel

private def fpBefore : NoCompiler.Rel.RV64Mixed.State :=
  ⟨cpu.setMem (fun a => if a = 0x807 then 0x80 else 0), fun _ => 0x0123456789abcdef⟩

example : ∃ t, NoCompiler.Rel.RV64Mixed.exec .ordinary (.flw 0 Reg.sp 4) fpBefore = some t ∧
    t.fp 0 = 0xffffffff80000000 ∧ t.fp 1 = fpBefore.fp 1 ∧ t.integer.mem = fpBefore.integer.mem :=
  ⟨_, rfl, rfl, rfl, rfl⟩

example : ∃ t, NoCompiler.Rel.RV64Mixed.exec .ordinary (.fsw Reg.sp 0 4) fpBefore = some t ∧
    read32 t.integer.mem 0x804 = 0x89abcdef ∧ t.integer.mem 0x808 = fpBefore.integer.mem 0x808 :=
  ⟨_, rfl, rfl, rfl⟩

example : ∃ t, NoCompiler.Rel.RV64Mixed.exec .ordinary (.fmvFromFp false Reg.a0 0) fpBefore = some t ∧
    t.integer.reg Reg.a0 = 0xffffffff89abcdef :=
  ⟨_, rfl, rfl⟩

-- A component can end just after a 32-bit instruction whose upper halfword
-- alone looks like another 32-bit instruction. Binding checks its successful
-- fetches, so the linked image may supply bytes past the component's end.
private def retSlice : Image := ⟨0x1000, #[0x67, 0, 3, 0]⟩
private def linkedRet : Image := ⟨0x1000, #[0x67, 0, 3, 0, 0x13, 1]⟩
example : retSlice.fetch 0x1002 = none := by decide +kernel
example : linkedRet.fetch 0x1002 = some (.ordinary, 0x01130003) := by decide +kernel
example : NoCompiler.Deployment.mixedFetchCheck retSlice linkedRet [(0x1000,4)] = true :=
  by decide +kernel
example : NoCompiler.Deployment.mixedFetchCheck retSlice ⟨0x1000, #[0x67, 0, 2, 0]⟩
    [(0x1000,4)] = false := by decide +kernel
