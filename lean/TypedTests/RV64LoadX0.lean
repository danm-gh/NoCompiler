import TypedTests.Frame
/-! Loads into `x0` through the shared lowering (the lowering loads into its temporary): the
    access must still be granted and aligned. At point 4 of `TypedTests.Frame` (inside the
    frame: slot 24 holds `ra`, `[0, 16)` is the address-taken buffer). -/
open NoCompiler NoCompiler.Typed

namespace TypedTests.RV64LoadX0
open TypedTests.Frame

private def at4 (i : Instr) : Bool := (fn.tyAt 4).any fun S => fn.instrAt 4 S i

-- `ld zero, 24(sp)`: a frame slot.
example : at4 (.load .ld 0 2 24#12) = true := by decide
-- `ld zero, 0(sp)` and `lbu zero, 15(sp)`: inside the buffer.
example : at4 (.load .ld 0 2 0#12) = true := by decide
example : at4 (.load .lbu 0 2 15#12) = true := by decide
-- semantic negative: `ld zero, 16(sp)` reads bytes no capability or slot grants.
example : at4 (.load .ld 0 2 16#12) = false := by decide
-- semantic negative: `lw zero, 2(sp)` is misaligned (it faults).
example : at4 (.load .lw 0 2 2#12) = false := by decide
-- semantic negative: `lbu zero, 16(sp)` is one byte past the buffer.
example : at4 (.load .lbu 0 2 16#12) = false := by decide

end TypedTests.RV64LoadX0
