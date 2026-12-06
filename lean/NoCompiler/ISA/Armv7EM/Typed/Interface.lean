import NoCompiler.ISA.Armv7EM.Typed.Sem
import NoCompiler.Typed.Interface

/-! ARMv7E-M's `Sig32.Pre`/`Post` are `Typed.Machine.Pre`/`Post` at `machine` (by `rfl`). -/
namespace NoCompiler.ISA.Armv7EM.Typed

open NoCompiler.Typed

/-- ARMv7E-M as a `Typed.Machine`: 32-bit words, 4-byte fields, r0..r15 (the signature's
    register numbers mod 16), sp = r13. -/
def machine : Machine where
  w := 32
  k := 4
  State := Armv7em.State
  reg s r := s.reg (Armv7em.regOfTyped r)
  mem s := s.mem
  sp s := s.reg Armv7em.Reg4.sp

theorem pre_eq (σ : Sig) (T : Armv7em.TokEnv32) (ι : Val) (F : Armv7em.TokFp32)
    (s : Armv7em.State) : Armv7em.Sig32.Pre σ T ι F s = machine.Pre σ T ι F s := rfl

theorem post_eq (σ : Sig) (T : Armv7em.TokEnv32) (ι : Val) (F : Armv7em.TokFp32)
    (s s' : Armv7em.State) : Armv7em.Sig32.Post σ T ι F s s' = machine.Post σ T ι F s s' := rfl

end NoCompiler.ISA.Armv7EM.Typed
