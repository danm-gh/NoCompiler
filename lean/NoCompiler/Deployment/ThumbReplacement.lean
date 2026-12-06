import NoCompiler.Deployment.ThumbTypedStartup
import NoCompiler.Deployment.ThumbHardwareRefine
import NoCompiler.Deployment.ThumbInPlace

namespace NoCompiler.Deployment.ThumbFlash

open Armv7em

/-- ELF and closed-program evidence reusable across different legal power-on states. -/
structure LaunchCertificate (prof : Profile) (bytes : ByteArray) where
  board : Board
  image : Image.Image
  code : Armv7em.Code
  base : Nat
  bootDom : Dom32
  bootPerm : Perm32
  fuel : Nat
  program : List Fn
  callee : Addr32
  sig : Typed.Sig
  body : Dom32
  parsed : Image.parse bytes = some image
  boardOk : check board image = true
  bound : Image.thumbBind image base code = true
  address : code.base = BitVec.ofNat 32 base
  bootProtected : Armv7em.Protected code bootPerm
  typed : Prog.check prof code [] program = true
  registered : (Prog.lib [] program).lookup callee = some (sig, body)

def LaunchCertificate.powerOn {prof : Profile} {bytes : ByteArray}
    (side : LaunchCertificate prof bytes) (seed : Armv7em.State) : Armv7em.State :=
  initial side.board side.image seed

/-- Startup conditions for a specific handoff. Replay, ABI entry and the typed
contract all refer to the same state reached from the cold-reset memory. -/
structure LaunchCertificate.Ready {prof : Profile} {bytes : ByteArray}
    (side : LaunchCertificate prof bytes) (T : TokEnv32) (args : Typed.Val × TokFp32)
    (seed out : Armv7em.State) : Prop where
  replay : ThumbBootPrefix.run prof side.code side.bootPerm side.bootDom side.fuel
    (side.powerOn seed) = some out
  entry : Armv7em.Entry side.body side.callee out
  pre : Sig32.Pre side.sig T args.1 args.2 out
  protectedCode : Armv7em.Protected side.code ((Sig32.spec side.sig T).perm args out)

theorem LaunchCertificate.Ready.start {prof : Profile} {bytes : ByteArray}
    {side : LaunchCertificate prof bytes} {T : TokEnv32} {args : Typed.Val × TokFp32}
    {seed out : Armv7em.State} (ready : side.Ready T args seed out) :
    Armv7em.HwRun prof side.bootDom (side.powerOn seed) out ∧ side.code.Loaded out.mem ∧
    Armv7em.Exec prof side.code ((Sig32.spec side.sig T).perm args out) side.body
      ((Sig32.spec side.sig T).Done args out) out :=
  check_after_boot ⟨side.parsed, side.boardOk⟩ side.bound side.address ready.replay
    side.bootProtected side.typed side.registered ready.entry ready.pre ready.protectedCode

open NoCompiler.Rel NoCompiler.Generic.Rel in
/-- Two firmware images and the shared check of their independently loaded bodies. -/
structure ReplacementCertificate (prof : Profile) (left right : ByteArray) where
  original : LaunchCertificate prof left
  candidate : LaunchCertificate prof right
  sameBoard : original.board = candidate.board
  slotLo : Nat
  slotHi : Nat
  sameFlash : sameOutside original.image candidate.image slotLo slotHi = true
  cert : Cert
  shared : List Nat
  checked : checkRelated (Armv7em.Rel.isa prof) (decArithWith (refutesT cert.table cert.search))
    Armv7em.Rel.keepRegs original.code original.body (original.callee.zeroExtend 64)
    candidate.code candidate.body (candidate.callee.zeroExtend 64) cert shared = true

/-- The certified slot is the only location where the flashed bytes can differ. -/
theorem ReplacementCertificate.flashUnchanged {prof : Profile} {left right : ByteArray}
    (p : ReplacementCertificate prof left right) (a : Nat)
    (outside : ¬ (p.slotLo ≤ a ∧ a < p.slotHi)) :
    flashByte p.original.image a = flashByte p.candidate.image a :=
  sameOutside_sound p.sameFlash a outside

open NoCompiler.Rel NoCompiler.Generic.Rel in
/-- From the two cold-reset states, match every finished candidate body run with an
original run. The checked relation measures each body's memory effects relative
to its own loaded entry memory. -/
theorem ReplacementCertificate.sound {prof : Profile} {left right : ByteArray}
    (p : ReplacementCertificate prof left right) {T : TokEnv32} {argsL argsR : Typed.Val × TokFp32}
    {seedL seedR s t : Armv7em.State}
    (leftReady : p.original.Ready T argsL seedL s)
    (rightReady : p.candidate.Ready T argsR seedR t)
    (entries : RelatedEntry (M := Armv7em.Rel.mach prof) p.cert p.shared
      (p.candidate.callee.zeroExtend 64) s t)
    (retR : ¬ (Armv7em.Rel.mach prof).inDom p.candidate.body ((Armv7em.Rel.mach prof).retPc
      ((Armv7em.Rel.mach prof).reg s (Armv7em.Rel.isa prof).ra)))
    (pre : ∀ fact ∈ p.cert.pre, fact.B (relatedEnv (M := Armv7em.Rel.mach prof) p.cert s t) = true) :
    Armv7em.HwRun prof p.original.bootDom (p.original.powerOn seedL) s ∧
    Armv7em.HwRun prof p.candidate.bootDom (p.candidate.powerOn seedR) t ∧
    (∃ r, Armv7em.HwRun prof p.candidate.body t r ∧ ¬ Armv7em.InD p.candidate.body r) ∧
    (∀ r, Armv7em.HwRun prof p.candidate.body t r → ¬ Armv7em.InD p.candidate.body r →
      ∃ l, Armv7em.HwRun prof p.original.body s l ∧ ¬ Armv7em.InD p.original.body l ∧
        NoCompiler.Rel.Gen.FinalFrom (M := Armv7em.Rel.mach prof) Armv7em.Rel.keepRegs
          (Armv7em.Rel.isa prof) p.cert.outs p.cert.zone s l r ((Armv7em.Rel.mach prof).mem t)) := by
  obtain ⟨bootL, loadL, execL⟩ := leftReady.start
  obtain ⟨bootR, loadR, execR⟩ := rightReady.start
  obtain ⟨r, complete, outside, _⟩ := execR.finishesHardware loadR rightReady.protectedCode
  refine ⟨bootL, bootR, ⟨r, complete, outside⟩, fun _ run exit => ?_⟩
  have pc : (Armv7em.Rel.mach prof).pc s = p.original.callee.zeroExtend 64 :=
    congrArg (·.zeroExtend 64) leftReady.entry.pc
  have hretL : ¬ (Armv7em.Rel.mach prof).inDom p.original.body ((Armv7em.Rel.mach prof).retPc
      ((Armv7em.Rel.mach prof).reg s (Armv7em.Rel.isa prof).ra)) := by
    intro ⟨_, h⟩
    dsimp only [Armv7em.Rel.mach, Armv7em.Rel.isa] at h
    rw [Armv7em.Rel.regN_reg4 s Reg4.lr (by decide), Armv7em.Rel.returnPc_eq] at h
    exact leftReady.entry.retOutside h
  have link : (Armv7em.Rel.mach prof).retOk ((Armv7em.Rel.mach prof).reg s
      (Armv7em.Rel.isa prof).ra) := by
    dsimp only [Armv7em.Rel.mach, Armv7em.Rel.isa, Armv7em.Rel.retOk32]
    rw [Armv7em.Rel.regN_reg4 s Reg4.lr (by decide)]
    refine ⟨?_, ?_⟩
    · have fits : (s.reg Reg4.lr).toNat < 2 ^ 64 :=
        Nat.lt_trans (s.reg Reg4.lr).isLt (by decide)
      simpa only [BitVec.zeroExtend, BitVec.toNat_setWidth, Nat.mod_eq_of_lt fits]
        using leftReady.entry.lrNotExc
    · simpa only [BitVec.zeroExtend, BitVec.getLsbD_setWidth, show (0 : Nat) < 64 by decide,
        decide_true, Bool.true_and] using leftReady.entry.lrThumb
  exact Armv7em.checked_related_hardware p.checked pc leftReady.entry.live leftReady.entry.itClear
    entries hretL retR link pre
    execL execR loadL loadR leftReady.protectedCode rightReady.protectedCode run exit

end NoCompiler.Deployment.ThumbFlash
