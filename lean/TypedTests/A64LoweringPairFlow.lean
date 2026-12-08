import NoCompiler.ISA.AArch64.Lower.PairFlow

namespace TypedTests.A64LoweringPairFlow

open NoCompiler.A64

example :
    Lower.checkLoadPair .W32 false (.gpr 0) (.gpr 1) (.PostIndex .sp 8) = true := by decide +kernel

example :
    Lower.checkStorePair .W64 (.gpr 19) (.gpr 20) (.PreIndex .sp (-16)) = true := by decide +kernel

-- The typed suffix requires both accesses with the selected width.
example :
    Lower.checkPairAccess (.ldp .W64 false (.gpr 0) (.gpr 1) (.Offset .sp 0))
      false false .W32 (.Offset .sp 0) = false := by decide +kernel

#print axioms Lower.checkPairAccess_sound

end TypedTests.A64LoweringPairFlow
