import NoCompiler.ISA.AArch64.Lower.Flow

namespace TypedTests.A64LoweringFlow

open NoCompiler.A64

example : Lower.checkFlow .nop 0x1000 0x1004 = true := by decide +kernel

example : Lower.checkFlow (.b (-8)) 4 0xfffffffffffffffc = true := by decide +kernel

-- A different successor and an instruction outside the transfer both fail closed.
example : Lower.checkFlow (.b 8) 0x1000 0x1004 = false := by decide +kernel

example : Lower.checkFlow (.br (.gpr 0)) 0x1000 0x1004 = false := by decide +kernel

#print axioms Lower.checkFlow_sound

end TypedTests.A64LoweringFlow
