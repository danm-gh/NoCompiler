import NoCompiler.ISA.AArch64.Typed.Checker

namespace TypedTests.A64LoweringValue

open NoCompiler.A64

private def initial : Ty := { regs := [], facts := [] }

example :
    Lower.checkValue valueDomain (.adr true (.gpr 0) 0x2000) 0x1234 initial
      (fun q => decide (q.ty.reg 0 = some (.lit 0x3000) ∧ q.flow.pc = 0x1238)) = true :=
  by decide +kernel

example :
    Lower.checkValue valueDomain (.adr false (.gpr 0) 8) 0x1234 initial
      (fun q => decide (q.ty.reg 0 = some (.lit 0x3000))) = false :=
  by decide +kernel

#print axioms Lower.checkValue_sound

end TypedTests.A64LoweringValue
