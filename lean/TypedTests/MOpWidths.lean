import NoCompiler.Generic.Transfer

namespace TypedTests.MOpWidths

open NoCompiler.Shared

private def initial : MState 64 Unit Unit :=
  ⟨fun _ => 0x1234567880000023#64, fun _ => 0, ⟨false, false, false, false, true⟩, 0, ()⟩

example : (VExp.zext 32 (.reg ())).eval initial = 0x80000023#64 := by decide +kernel

example : (VExp.sext 32 (.reg ())).eval initial = 0xffffffff80000023#64 := by decide +kernel

example :
    NoCompiler.Generic.Known.eval (fun (_ : Unit) => some 0x1234567880000023#64)
      0 (fun _ => none) (.sext 32 (.reg ())) = some 0xffffffff80000023#64 := by decide +kernel

example :
    let flags := (FlagExp.awcN 32 (.lit 0x5ffffffff) (.lit 1) (.not .tt)).eval initial
    (flags.n, flags.z, flags.c, flags.v, flags.q) = (false, true, true, false, true) := by
  decide +kernel

example :
    let flags := (FlagExp.awcN 32 (.lit 0x7fffffff) (.lit 0) .tt).eval initial
    (flags.n, flags.z, flags.c, flags.v, flags.q) = (true, false, false, true, true) := by
  decide +kernel

end TypedTests.MOpWidths
