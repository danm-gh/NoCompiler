import NoCompiler.ISA.AArch64.Lower.ScalarFlow

open NoCompiler NoCompiler.A64 NoCompiler.A64.Lower

example : checkScalar (.moveWide .W64 .MOVZ (.gpr 0) 19 0) = true := by decide

example : checkScalar (.condCompareImm .W64 true (.gpr 1) 3 0 .EQ) = true := by decide

example : checkScalar (.addSubImm .W32 .SUBS .xzr (.gpr 1) 3 false) = true := by decide

example : checkScalar (.ret .xzr) = true := by decide

example : checkScalar (.system false 0) = false := by decide

#print axioms NoCompiler.A64.Lower.checkScalar_sound
