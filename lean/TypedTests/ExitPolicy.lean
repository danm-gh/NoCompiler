import NoCompiler.ISA.RV64.Typed.Api
import NoCompiler.ISA.AArch64.Typed.Api
import NoCompiler.ISA.Armv7EM.Typed.Api

/-! The exit policy (`Typed.ExitPolicy`, `ISA.<target>.Typed.Ends`): a checked function meets its
    signature under `mayExit` on all three ISAs, and Thumb also under `returns`. -/
open NoCompiler
open NoCompiler.Typed (ExitPolicy)

example : (ExitPolicy.returns ≤ ExitPolicy.mayExit) ∧ ¬ (ExitPolicy.mayExit ≤ ExitPolicy.returns) :=
  ⟨ExitPolicy.le_mayExit _, fun h => h trivial⟩

example (f : Typed.Fn) (c : Code) (T : Typed.TokEnv) (h : f.check c = true)
    (hnc : f.callees = []) (hp : f.sig.isPartial = false) :
    ISA.RV64.Typed.MeetsTotalWith c [(f.entry, 4 * f.size)] f.entry T f.sig .mayExit :=
  ISA.RV64.Typed.MeetsTotal.ends (ISA.RV64.Typed.Fn.check_sound_leaf f c T h hnc hp)

example (f : A64.Fn) (c : Code) (T : Typed.TokEnv) (h : f.check c = true)
    (hn : f.callees = []) (hp : f.sig.isPartial = false) :
    ISA.AArch64.Typed.MeetsTotalWith c [(f.entry, 4 * f.size)] f.entry T f.sig .mayExit :=
  ISA.AArch64.Typed.MeetsTotal.ends (ISA.AArch64.Typed.Fn.check_soundF f c T h hn hp)

example (prof : Armv7em.Profile) (f : Armv7em.Fn) (c : Armv7em.Code) (T : Armv7em.TokEnv32)
    (h : f.check prof c = true) (hn : f.callees = []) :
    ISA.Armv7EM.Typed.MeetsTotalWith prof c [(f.entry, f.byteSize)] f.entry T f.sig .returns ∧
      ISA.Armv7EM.Typed.MeetsTotalWith prof c [(f.entry, f.byteSize)] f.entry T f.sig .mayExit :=
  have hm := ISA.Armv7EM.Typed.Fn.check_soundF f c T h hn
  ⟨ISA.Armv7EM.Typed.MeetsTotal.returns hm, ISA.Armv7EM.Typed.MeetsTotal.ends hm⟩
