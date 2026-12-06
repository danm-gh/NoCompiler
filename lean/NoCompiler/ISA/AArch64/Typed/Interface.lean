import NoCompiler.ISA.AArch64.Typed.Sem
import NoCompiler.Typed.Interface

/-! AArch64's `A64.Sig.Pre`/`Post` are `Typed.Machine.Pre`/`Post` at `machine` (by `rfl`). -/
namespace NoCompiler.ISA.AArch64.Typed

open NoCompiler.Typed

/-- AArch64 as a `Typed.Machine`: 64-bit words, 8-byte fields, x0..x30 and sp as 0..31. -/
def machine : Machine where
  w := 64
  k := 8
  State := Arm64.State
  reg s r := A64.reg s r
  mem s := A64.mem s
  sp s := A64.reg s A64.Reg.sp

theorem pre_eq (σ : Sig) (T : TokEnv) (ι : Val) (F : TokFp) (s : Arm64.State) :
    A64.Sig.Pre σ T ι F s = machine.Pre σ T ι F s := rfl

theorem post_eq (σ : Sig) (T : TokEnv) (ι : Val) (F : TokFp) (s s' : Arm64.State) :
    A64.Sig.Post σ T ι F s s' = machine.Post σ T ι F s s' := rfl

end NoCompiler.ISA.AArch64.Typed
