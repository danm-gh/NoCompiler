import NoCompiler.ISA.RV64.Typed.Sem
import NoCompiler.Typed.Interface

/-! RV64's `Sig.Pre`/`Sig.Post` are `Typed.Machine.Pre`/`Post` at `machine` (by `rfl`). -/
namespace NoCompiler.ISA.RV64.Typed

open NoCompiler.Typed

/-- RV64 as a `Typed.Machine`: 64-bit words, 8-byte fields, sp = x2. -/
def machine : Machine where
  w := 64
  k := 8
  State := State
  reg s r := s.reg r
  mem s := s.mem
  sp s := s.reg Reg.sp

theorem pre_eq (σ : Sig) (T : TokEnv) (ι : Val) (F : TokFp) (s : State) :
    σ.Pre T ι F s = machine.Pre σ T ι F s := rfl

theorem post_eq (σ : Sig) (T : TokEnv) (ι : Val) (F : TokFp) (s s' : State) :
    σ.Post T ι F s s' = machine.Post σ T ι F s s' := rfl

end NoCompiler.ISA.RV64.Typed
