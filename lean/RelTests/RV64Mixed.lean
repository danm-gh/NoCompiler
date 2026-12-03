import NoCompiler.Rel.RV64Mixed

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
