import NoCompiler.ISA.AArch64.Lower.HandoffFlow

namespace TypedTests.A64LoweringHandoffFlow

open NoCompiler.A64

example : Lower.checkHandoff (.system false 0) 0x1000 = true := by decide +kernel
example : Lower.checkHandoff (.system false 1) 0x1000 = false := by decide +kernel
example : Lower.checkHandoff (.ret (.gpr 30)) 0x1000 = false := by decide +kernel

#print axioms Lower.checkHandoff_sound

end TypedTests.A64LoweringHandoffFlow
