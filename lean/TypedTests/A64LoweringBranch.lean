import NoCompiler.ISA.AArch64.Lower.BranchFlow

namespace TypedTests.A64LoweringBranch

open NoCompiler.A64

example :
    Lower.checkBranch (.cbz .W32 false (.gpr 0) 8) (Lower.testZero .W32 false (.gpr 0))
      0x1000 0x1008 0x1004 = true := by decide +kernel

example :
    Lower.checkBranch (.tbz .W64 true (.gpr 0) 33 (-8)) (Lower.testBit true (.gpr 0) 33)
      4 0xfffffffffffffffc 8 = true := by decide +kernel

-- A different register cannot stand in for the executed condition.
example :
    Lower.checkBranch (.cbz .W32 false (.gpr 0) 8) (Lower.testZero .W32 false (.gpr 1))
      0x1000 0x1008 0x1004 = false := by decide +kernel

-- Both successors are checked even if the requested taken edge is correct.
example :
    Lower.checkBranch (.bCond .EQ 8) (Lower.condition .EQ)
      0x1000 0x1008 0x100c = false := by decide +kernel

#print axioms Lower.checkBranch_sound

end TypedTests.A64LoweringBranch
