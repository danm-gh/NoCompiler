import NoCompiler.ISA.AArch64.Typed.Checker

open NoCompiler NoCompiler.A64 NoCompiler.A64.Lower

example : checkScalar (.bl 128) = true := by decide

example : checkScalar (.blr (.gpr 30)) = true := by decide

example : checkScalar (.blr .xzr) = true := by decide

example : checkSimdShape (.fmovGprVec true 1 0 6 1 0) = true := by decide

example : checkSimdShape (.fpFixedConv false 0 3 0 63 1 0) = true := by decide

example : checkSimdShape (.simdInsDup false false 1 7 1 0) = true := by decide

example : Fn.simdRuns (.fmovGprVec false 3 0 6 1 0) = false := by decide

example : checkSimdShape (.simdImmShift false false 0 0 1 0 0) = false := by decide

example : checkExtTransfer (.dot { q := true, unsigned := false, rd := 0, rn := 1, rm := 2, index := none }) = true :=
  by decide

#print axioms NoCompiler.A64.Lower.checkMixed_sound
#print axioms NoCompiler.A64.Lower.checkExtTransfer_sound
