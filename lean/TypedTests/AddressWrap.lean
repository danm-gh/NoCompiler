import NoCompiler.ISA.Armv7EM.Machine
import NoCompiler.ISA.RV64.Machine
import Arm64.Trusted.ISA.Memory

namespace TypedTests.AddressWrap

open NoCompiler

/-- The final aligned ARMv7E-M word leaves address zero untouched. -/
theorem thumb_last_word :
    Armv7em.writeLE (fun _ => 0) 0xfffffffc#32 0x10203040 4 0#32 = 0#8 := by
  decide +kernel

/-- The final aligned RV64 doubleword leaves address zero untouched. -/
theorem rv64_last_doubleword :
    writeLE (fun _ => 0) 0xfffffffffffffff8#64 0x1020304050607080 8 0#64 = 0#8 := by
  decide +kernel

/-- The last aligned AArch64 doubleword leaves address zero untouched. -/
theorem a64_last_doubleword :
    (Arm64.Memory.empty.write64 0xfffffffffffffff8#64
      0x1020304050607080#64).read8 0#64 = 0#8 := by
  decide +kernel

/-- A raw wrapping access would touch address zero. Its start is misaligned. -/
theorem thumb_wrapping_word :
    Armv7em.writeLE (fun _ => 0) 0xfffffffe#32 0x10203040 4 0#32 = 0x20#8 ∧
    ¬ Armv7em.aligned32 0xfffffffe#32 4 := by
  decide +kernel

private def thumbEntry (base : Armv7em.Addr32) : Armv7em.State :=
  { regs := fun r => if r = Armv7em.Reg4.r1 then base else 0x10203040#32
    pc := 0x8000000#32
    flagN := false, flagZ := false, flagC := false, flagV := false, flagQ := false
    itState := 0
    mem := fun _ => 0 }

private def thumbStore (base : Armv7em.Addr32) :=
  Armv7em.exec .base (.str .w Armv7em.Reg4.r0 Armv7em.Reg4.r1 (.off 0) 2) (thumbEntry base)

/-- The modeled store at the boundary succeeds, while the misaligned wrapping store faults. -/
theorem thumb_boundary_fault :
    (thumbStore 0xfffffffc#32).isSome = true ∧
    (thumbStore 0xfffffffe#32).isNone = true := by
  decide +kernel

end TypedTests.AddressWrap
