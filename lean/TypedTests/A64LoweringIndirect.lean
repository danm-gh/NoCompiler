import NoCompiler.ISA.AArch64.Lower.IndirectFlow

namespace TypedTests.A64LoweringIndirect

open NoCompiler.A64

example : Lower.checkIndirect (.ret (.gpr 30)) (.gpr 30) 0x1000 = true := by decide +kernel

example : Lower.checkIndirect (.ret (.gpr 30)) (.gpr 29) 0x1000 = false := by decide +kernel

#print axioms Lower.checkIndirect_sound

end TypedTests.A64LoweringIndirect
