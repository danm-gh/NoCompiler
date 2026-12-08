import NoCompiler.ISA.AArch64.Typed.Checker

namespace TypedTests.A64LoweringVectorFlow

open NoCompiler.A64

private def initial : Ty := { regs := [], facts := [] }

-- Writing V8 marks its callee-saved low half and checks the PC after the opaque operation.
example :
    Lower.checkVector Fn.simdPureTy (.fpDataProc1 0 0 1 8) 0x1000 initial
      (fun q => q.ty.vdirty.contains 8 && q.flow.pc == 0x1004) = true := by decide +kernel

-- An encoding that raises in the native evaluator fails the typed vector transfer.
example :
    Lower.checkVector Fn.simdPureTy (.fpDataProc1 3 0 1 8) 0x1000 initial
      (fun _ => true) = false := by decide +kernel

#print axioms Lower.checkVector_sound

end TypedTests.A64LoweringVectorFlow
