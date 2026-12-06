import NoCompiler.Deployment.ThumbFlash
import NoCompiler.Deployment.ThumbBootPrefix
import NoCompiler.ISA.Armv7EM.Typed.Checker.Soundness

namespace NoCompiler.Deployment.ThumbFlash

open Armv7em

/-- Check the reset prefix and the closed typed program on the same ELF code
image. The application precondition is evaluated on the state reached by
the prefix, after its initialization writes and real BL. -/
theorem check_after_boot {prof : Profile} {board : Board} {img : Image.Image}
    {bytes : ByteArray} {seed out : Armv7em.State} {prefixDom body : Dom32}
    {c : Armv7em.Code} {base fuel : Nat} {perm : Perm32} {fs : List Fn}
    {callee : Addr32} {sig : Typed.Sig} {T : TokEnv32} {args : Typed.Val} {F : TokFp32}
    (legal : (target board img).legal bytes seed)
    (bound : Image.thumbBind img base c = true) (address : c.base = BitVec.ofNat 32 base)
    (boot : ThumbBootPrefix.run prof c perm prefixDom fuel (initial board img seed) = some out)
    (bootProtected : Armv7em.Protected c perm)
    (checked : Prog.check prof c [] fs = true)
    (registered : (Prog.lib [] fs).lookup callee = some (sig, body))
    (entry : Armv7em.Entry body callee out) (pre : Sig32.Pre sig T args F out)
    (bodyProtected : Armv7em.Protected c ((Sig32.spec sig T).perm (args, F) out)) :
    Armv7em.HwRun prof prefixDom (initial board img seed) out ∧
    c.Loaded out.mem ∧
    Armv7em.Exec prof c ((Sig32.spec sig T).perm (args, F) out) body
      ((Sig32.spec sig T).Done (args, F) out) out := by
  have initialLoaded := loaded (layout_of_check legal.2) bound address (seed := seed)
  obtain ⟨bootRun, outLoaded⟩ := (ThumbBootPrefix.sound boot).2 bootProtected initialLoaded
  have verified := Prog.meets_of_mem (T := T) (fun _ _ _ h => by cases h) checked registered
  exact ⟨bootRun, outLoaded, verified.meets _ _ entry pre bodyProtected⟩

end NoCompiler.Deployment.ThumbFlash
