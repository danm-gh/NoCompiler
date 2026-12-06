import NoCompiler.Deployment.ThumbReset
import NoCompiler.ISA.Armv7EM.Typed.Checker.Soundness

namespace NoCompiler.Deployment.ThumbReset

open Armv7em

/-- A board's reset prefix reaches the checked function with an ordinary ABI entry.
The prefix supplies the actual call link and preserves the bound code bytes. -/
structure CallHandoff (prof : Profile) (bootBody body : Dom32) (boot : Armv7em.State)
    (callee : Addr32) (c : Armv7em.Code) (s : Armv7em.State) : Prop where
  run : Armv7em.HwRun prof bootBody boot s
  entry : Armv7em.Entry body callee s
  codePreserved : c.Loaded boot.mem → c.Loaded s.mem

/-- A decoded BL at reset supplies the AAPCS32 link without changing SP or memory. -/
theorem callHandoffOfBL {prof : Profile} {boot : Armv7em.State} {bootBody body : Dom32}
    {callee : Addr32} {c : Armv7em.Code} {raw : RawInstr} {imm : Int}
    (inside : Armv7em.InD bootBody boot)
    (itClear : boot.itState = 0#8)
    (aligned : aligned32 (boot.reg Reg4.sp) 8)
    (fetch : fetchMemRaw boot.mem boot.pc = some raw)
    (decode : decodeRaw raw = some (.bl imm))
    (supported : prof.allowsFeature (Instr.bl imm).feature = true)
    (destination : (boot.pc + 4#32) + BitVec.ofInt 32 imm = callee)
    (even : callee.getLsbD 0 = false)
    (linkRange : ((boot.pc + 4#32) ||| 1#32).toNat < 0xF0000000)
    (returnOutside : ¬ body.mem (returnPc ((boot.pc + 4#32) ||| 1#32))) :
    ∃ s, CallHandoff prof bootBody body boot callee c s := by
  let link := (boot.pc + 4#32) ||| 1#32
  let called := (boot.setReg Reg4.lr link).setPc callee
  have executes : Armv7em.exec prof (.bl imm) boot = some called := by
    simp [Armv7em.exec, supported, itIllegal, spWriteGuard, Armv7em.State.inITBlock,
      Armv7em.State.advanceIT, Armv7em.State.setPc, Armv7em.State.setReg, itClear,
      link, called, destination]
    exact even
  refine ⟨called, .mk (.step inside (.exec inside.2 fetch decode executes) (.refl _)) ?_ id⟩
  refine ⟨rfl, even, inside.2, itClear, ?_, linkRange, returnOutside, aligned⟩
  change link.getLsbD 0 = true
  simp [link]

/-- A reset handler whose first decoded instruction is BL enters its callee with
the reset stack and the return link computed by the architectural step. -/
theorem directCallHandoff {prof : Profile} {board : Board} {img : Image.Image}
    {seed : Armv7em.State} {bootBody body : Dom32} {callee : Addr32} {c : Armv7em.Code}
    {raw : RawInstr} {imm : Int}
    (checked : check board img = true)
    (inside : bootBody.mem (entry board img))
    (fetch : fetchMemRaw (initial board img seed).mem (entry board img) = some raw)
    (decode : decodeRaw raw = some (.bl imm))
    (supported : prof.allowsFeature (Instr.bl imm).feature = true)
    (destination : (entry board img + 4#32) + BitVec.ofInt 32 imm = callee)
    (even : callee.getLsbD 0 = false)
    (linkRange : ((entry board img + 4#32) ||| 1#32).toNat < 0xF0000000)
    (returnOutside : ¬ body.mem (returnPc ((entry board img + 4#32) ||| 1#32))) :
    ∃ s, CallHandoff prof bootBody body (initial board img seed) callee c s :=
  callHandoffOfBL ⟨inside, rfl⟩ rfl
    (by rw [vectorSP_initial]; exact (boot_bounds checked).2.1)
    fetch decode supported destination even linkRange returnOutside

/-- Compose the ELF binding at reset with the function checker at the reached call.
The prefix execution and its ABI and memory effects are explicit premises. -/
theorem check_sound_after_reset {prof : Profile} {board : Board} {img : Image.Image}
    {bytes : ByteArray} {seed s : Armv7em.State} {bootBody body : Dom32}
    {f : Fn} {c : Armv7em.Code} {L : Nat} {T : TokEnv32} {ιp : Typed.Val} {F : TokFp32}
    (legal : (target board img).legal bytes seed)
    (bound : Image.thumbBind img L c = true) (base : c.base = BitVec.ofNat 32 L)
    (handoff : CallHandoff prof bootBody body (initial board img seed) f.entry c s)
    (domain : Shared.Dom.sub [(f.entry, f.byteSize)] body)
    (callees : f.CalleesOk prof c body T)
    (checked : f.check prof c = true)
    (pre : Sig32.Pre f.sig T ιp F s)
    (protectedCode : Armv7em.Protected c ((Sig32.spec f.sig T).perm (ιp, F) s)) :
    Armv7em.HwRun prof bootBody (initial board img seed) s ∧
    (∀ t, Armv7em.HwRun prof body s t → Armv7em.InD body t →
      (∃ t', Armv7em.HwStep prof t t') ∧
        ∀ t', Armv7em.HwStep prof t t' → Armv7em.Step prof c ((Sig32.spec f.sig T).perm (ιp, F) s) t t') ∧
    (∀ t, Armv7em.HwRun prof body s t → ¬ Armv7em.InD body t → (Sig32.spec f.sig T).Done (ιp, F) s t) ∧
    (¬ ∃ seq : Nat → Armv7em.State, seq 0 = s ∧
      ∀ n, Armv7em.InD body (seq n) ∧ Armv7em.HwStep prof (seq n) (seq (n + 1))) :=
  ⟨handoff.run, f.check_sound_hw c T domain callees checked handoff.entry pre
    (handoff.codePreserved (loaded legal bound base)) protectedCode⟩

end NoCompiler.Deployment.ThumbReset
