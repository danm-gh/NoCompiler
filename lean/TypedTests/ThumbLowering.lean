import NoCompiler.Armv7em.Lower

namespace TypedTests.ThumbLowering

open NoCompiler NoCompiler.Armv7em NoCompiler.Shared

private def entry : State :=
  { regs := fun _ => 0, pc := 0x1000#32, flagN := false, flagZ := false,
    flagC := false, flagV := false, flagQ := false, itState := 0x08#8, mem := fun _ => 0 }

private def nopRun := (Lower.lower (.nop 2)).map fun ops =>
  (MOp.run Lower.sem ops (Lower.view entry)).1.toOption.map fun s => (s.pc, s.aux.1)

example : nopRun = some (some (0x1002#32, 0#8)) := by decide +kernel

private def run (i : Instr) (s : State) :=
  (Lower.lower i).map fun ops =>
    let (out, trace) := MOp.run Lower.sem ops (Lower.view s)
    (out.toOption.map MState.pc, trace)

example : run (.b 6 2) { entry with flagZ := true } = some (some 0x100a#32, []) := by
  decide +kernel

example : run (.b 6 2) entry = some (some 0x1002#32, []) := by decide +kernel

example : run (.b 1 2) { entry with itState := 0 } = some (none, []) := by decide +kernel

private def adrResult :=
  (Lower.lower (.adr Reg4.r0 (-8) 2)).map fun ops =>
    (MOp.run Lower.sem ops (Lower.view { entry with pc := 2#32, itState := 0 })).1.toOption.map
      fun s => s.reg (some Reg4.r0)

example : adrResult = some (some 0xfffffffc#32) := by decide +kernel

private def store := Instr.str .w Reg4.r0 Reg4.r1 (.off 4) 2

example : run store { entry with itState := 0 } =
    some (some 0x1002#32, [.wr 4#32 4]) := by decide +kernel

example : run store entry = some (some 0x1002#32, []) := by decide +kernel

example : run (Instr.str .w Reg4.r0 Reg4.r1 (.off 1) 2) { entry with itState := 0 } =
    some (none, []) := by decide +kernel

/-- Unsupported: the Thumb model has no SVC environment handoff. -/
example : (Lower.isa .base).checkTransfer (.sysUnsupported "svc" 2) (fun _ => true) = false := by
  decide +kernel

private def testOps (take : Bool) : List Lower.Op :=
  [.ite (if take then .tt else .not .tt)
    [.ite .tt [.setPc (.lit 0x2000#32), .sys] []]
    [.guard (.not .tt)],
   .store ⟨1, 1, false⟩ (.lit 0#32) (.lit 1#32)]

private def testHandoff (take : Bool) :=
  let (out, trace) := MOp.run Lower.sem (testOps take) (Lower.view entry)
  (out.handoff.map MState.pc, out.toOption.isSome, trace)

-- The taken nested trap carries the updated PC and prevents the later store.
example : testHandoff true = (some 0x2000#32, false, []) := by decide +kernel

-- The untaken trap does not hand off, and the fault prevents the later store.
example : testHandoff false = (none, false, []) := by decide +kernel

end TypedTests.ThumbLowering
