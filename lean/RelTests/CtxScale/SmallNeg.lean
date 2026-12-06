import RelTests.CtxScale.Small

/-! Negatives of the segmented table (cases.toml `lean-ctx-seg`): one segment's check fails. -/
namespace RelTests.CtxScale.SmallNeg
open NoCompiler.Shared NoCompiler.Rel.Replace RelTests.CtxScale RelTests.CtxScale.Small

/-- The candidate differs at a covered pc (the first of segment 1). -/
def seg1' : Seg toy Unit :=
  { seg1 with codeR := fun p => if p = seg1.base then some (TI.jmp 0) else seg1.codeR p }
example : T.segOk regs seg1' = false := by decide +kernel

/-- A segment's code that is not the program's. -/
def seg2' : Seg toy Unit :=
  { seg2 with codeL := fun p => if p = seg2.base then some (TI.addi 2 2 0) else seg2.codeL p }
example : T.codeOk code code seg2' = false := by decide +kernel

/-- A row claiming `r2` agrees after a jump out of the program where nothing establishes it:
    the exit's agreeing set (`dflt`) is all registers but the row before the jump drops `r2`. -/
def T' : SegTable toy Unit :=
  { T with dec := fun _ => ((fun r : Fin 8 => r != 2), fun _ => false) }
example : T'.segOk regs seg3 = false := by decide +kernel

end RelTests.CtxScale.SmallNeg
