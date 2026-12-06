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
    { integer := cpu, fp := fun _ => 42 } = some t ∧
    t.fp 0 = 0 ∧ t.fp 1 = 42 ∧ t.integer.regs = cpu.regs ∧ t.integer.pc = 0x1006 :=
  ⟨_, rfl, rfl, rfl, rfl, rfl⟩

example : NoCompiler.Rel.RV64Mixed.exec .ordinary (.fld 8 Reg.sp 1)
    { integer := cpu, fp := fun _ => 0 } = none := rfl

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
  { integer := cpu.setMem (fun a => if a = 0x807 then 0x80 else 0), fp := fun _ => 0x0123456789abcdef }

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

/-! ### Decode extension: compressed word loads/stores, LR/SC/AMO, unmodeled steps
(docs/implementation/isa/rv64.md). Encodings from `llvm-mc -triple=riscv64 -mattr=+c,+a,+f,+d`. -/

example : decodeFetched (.compressed, 0x5f98) =
    some (.integer (.load .lw 14 15 56)) := by decide +kernel          -- c.lw a4, 56(a5)
example : decodeFetched (.compressed, 0xc388) =
    some (.integer (.store .sw 15 10 0)) := by decide +kernel          -- c.sw a0, 0(a5)
example : decodeFetched (.compressed, 0x451a) =
    some (.integer (.load .lw 10 Reg.sp 132)) := by decide +kernel     -- c.lwsp a0, 132(sp)
example : decodeFetched (.compressed, 0xc5ae) =
    some (.integer (.store .sw Reg.sp 11 200)) := by decide +kernel    -- c.swsp a1, 200(sp)
example : decodeFetched (.compressed, 0x6449) =
    some (.integer (.lui 8 18)) := by decide +kernel                    -- c.lui s0, 18
example : decodeFetched (.compressed, 0x2781) =
    some (.integer (.addiw 15 15 0)) := by decide +kernel               -- sext.w a5, a5
example : decodeFetched (.compressed, 0x9c15) =
    some (.integer (.rwop .subw 8 8 13)) := by decide +kernel           -- c.subw s0, a3
example : decodeFetched (.compressed, 0x9d2d) =
    some (.integer (.rwop .addw 10 10 11)) := by decide +kernel         -- c.addw a0, a1

example : decodeFetched (.ordinary, 0x1005a52f) = some (.lr false 10 11) := by decide +kernel
example : decodeFetched (.ordinary, 0x1cd5a62f) = some (.sc false 12 11 13) := by decide +kernel
example : decodeFetched (.ordinary, 0x08f5b72f) = some (.amo .swap true 14 11 15) := by decide +kernel
example : decodeFetched (.ordinary, 0xa065a2af) = some (.amo .max false 5 11 6) := by decide +kernel

-- The unmodeled class: F/D arithmetic (dynamic and static rounding), FMA, conversions,
-- frflags/fsflags, fence.
example : decodeFetched (.ordinary, 0x02c5f553) = some (.unmodeled (.ordinary, 0x02c5f553)) := by
  decide +kernel
example : decodeFetched (.ordinary, 0x02c5a553) = some (.unmodeled (.ordinary, 0x02c5a553)) := by
  decide +kernel
example : decodeFetched (.ordinary, 0x68c5f543) = some (.unmodeled (.ordinary, 0x68c5f543)) := by
  decide +kernel
example : decodeFetched (.ordinary, 0xc0051553) = some (.unmodeled (.ordinary, 0xc0051553)) := by
  decide +kernel
example : decodeFetched (.ordinary, 0x00102573) = some (.unmodeled (.ordinary, 0x00102573)) := by
  decide +kernel
example : decodeFetched (.ordinary, 0x00171073) = some (.unmodeled (.ordinary, 0x00171073)) := by
  decide +kernel
example : decodeFetched (.ordinary, 0x0330000f) = some (.unmodeled (.ordinary, 0x0330000f)) := by
  decide +kernel
-- The modelled transfers stay exact.
example : decodeFetched (.ordinary, 0xe0050553) = some (.fmvFromFp false 10 10) := by decide +kernel
-- Not in the class: reserved rounding mode 5, half precision, rdcycle, fence.i.
example : decodeFetched (.ordinary, 0x02c5d553) = none := by decide +kernel
example : decodeFetched (.ordinary, 0x04c5f553) = none := by decide +kernel
example : decodeFetched (.ordinary, 0xc0002573) = none := by decide +kernel
example : decodeFetched (.ordinary, 0x0000100f) = none := by decide +kernel

-- LR then SC on the same address: the store happens and `rd` gets 0; a second SC fails.
private def amoBefore : NoCompiler.Rel.RV64Mixed.State :=
  { integer := cpu.setMem (fun a => if a = 0x800 then 7 else 0), fp := fun _ => 0 }

example : ∃ t u v, NoCompiler.Rel.RV64Mixed.exec .ordinary (.lr false Reg.a0 Reg.sp) amoBefore = some t ∧
    NoCompiler.Rel.RV64Mixed.exec .ordinary (.sc false Reg.a1 Reg.sp Reg.sp) t = some u ∧
    NoCompiler.Rel.RV64Mixed.exec .ordinary (.sc false Reg.a2 Reg.sp Reg.sp) u = some v ∧
    t.integer.reg Reg.a0 = 7 ∧ t.resv = some 0x800 ∧
    u.integer.reg Reg.a1 = 0 ∧ read32 u.integer.mem 0x800 = 0x800 ∧ u.resv = none ∧
    v.integer.reg Reg.a2 = 1 :=
  ⟨_, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

-- amoadd.w returns the old word and stores the sum's low word.
example : ∃ t, NoCompiler.Rel.RV64Mixed.exec .ordinary (.amo .add false Reg.a0 Reg.sp Reg.sp) amoBefore =
    some t ∧ t.integer.reg Reg.a0 = 7 ∧ read32 t.integer.mem 0x800 = 0x807 :=
  ⟨_, rfl, rfl, rfl⟩

-- A misaligned LR faults.
example : NoCompiler.Rel.RV64Mixed.exec .ordinary (.lr false Reg.a0 Reg.sp)
    { amoBefore with integer := amoBefore.integer.setReg Reg.sp 0x802 } = none := rfl
