import NoCompiler.ISA.AArch64.Lower.VectorAccessFlow

open NoCompiler NoCompiler.A64 NoCompiler.A64.Lower
open NoCompiler.Shared NoCompiler.Generic

example : checkVectorMemory 0 (.ldrSimd .Q128 31 (.PostIndex .sp 16)) = true := by decide

example : checkVectorMemory 0 (.stpSimd .D64 8 9 (.PreIndex .sp (-16))) = true := by decide

example : checkVectorMemory 0 (.simdLdSt1Multi true true 0 4 (.gpr 0) true 31 30) = true := by decide

example : checkVectorMemory 0 (.simdLd1r true 2 (.gpr 0) true 31 1) = true := by decide

example : (groupTransfer false 8).check (loadVec .Q128 0 0) 0 (· == 8) = false := by decide

example : (groupTransfer true 16).check (loadVec .Q128 0 0) 0 (· == 16) = false := by decide

#print axioms NoCompiler.A64.Lower.checkedVectorBlock
#print axioms NoCompiler.A64.Lower.checkedVectorStructure
#print axioms NoCompiler.A64.Lower.checkedReplicate
