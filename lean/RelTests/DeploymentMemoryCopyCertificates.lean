import RelTests.DeploymentMemoryRefutations
import RelTests.DeploymentMemorySumCertificates

namespace NoCompiler.Deployment.Fixtures.Memory

def rvCopyCert : Rel.Cert := { outs := [Reg.a0], zone := 0 }
def armCopyCert : Rel.Cert := { outs := [0], zone := 0 }

def rvMemcpyL : Code := ⟨leftBase,
  #[0x00050693,0x00060e63,0x0005c703,0x00e68023,0x00158593,0x00168693,0xfff60613,0xfe0616e3,0x00008067]⟩
def rvMemcpyR : Code := ⟨rightBase, rvMemcpyL.words.set! 2 0x0005c783 |>.set! 3 0x00f68023⟩
def armMemcpyL : Code := ⟨leftBase,
  #[0x91000003,0xb40000e2,0x39400024,0x39000064,0x91000421,0x91000463,0xd1000442,0xb5ffff62,0xd65f03c0]⟩
def armMemcpyR : Code := ⟨rightBase, armMemcpyL.words.set! 2 0x39400025 |>.set! 3 0x39000065⟩

private def memcpyCert (out count src dst link : Reg) (preserved : List Reg) : Rel.Cert :=
  let regs : List (Reg × Rel.Tm) :=
    [(out, .var out.val), (count, .var 32), (src, .var 33), (dst, .var 34), (link, .var link.val)] ++
      preserved.map (fun r => (r, .var r.val))
  { outs := [out], zone := 0, cuts :=
    [{ pcL := leftBase + 8, pcR := rightBase + 8, vars := [32,33,34],
       regsL := regs, regsR := regs }] }

private def rvMemcpyCert : Rel.Cert := memcpyCert 10 12 11 13 1 []
private def armMemcpyCert : Rel.Cert := memcpyCert 0 2 1 3 30 A64.preservedRegs

private def splitMemcpyCert (X : Rel.Cert) (out count src dst link : Nat) : Rel.Cert :=
  let n := Rel.Tm.var count
  let k := Rel.Tm.var 32
  let off := Rel.Tm.rop .sub n k
  let regs (regs : List (Reg × Rel.Tm)) (d s : Rel.Tm) : List (Reg × Rel.Tm) :=
    regs.map fun (r, v) =>
      (r, if r.val = out then d
          else if r.val = src then .rop .add s off
          else if r.val = dst then .rop .add d off
          else v)
  { X with
    entryMemR := 9
    outs := []
    search := true
    pre := [.br .beq (.var 47) (.rop .sub n (.lit 1))]
    cuts := X.cuts.map fun C => { C with
      mem := 1
      memRight := some 2
      vars := [32]
      regsL := regs C.regsL (.var out) (.var src)
      regsR := (regs C.regsR (.var 45) (.var 46)).map fun (r, t) =>
        (r, if r.val = out || r.val = count || r.val = src || r.val = dst || r.val = link
            then t else .var (64 + r.val))
      facts := [.br .beq (.var 47) (.rop .sub n (.lit 1)), .bnot (.br .beq k (.lit 0)), .br .bgeu n k] } }


def splitMemcpyEntry (X : Rel.Cert) (out src count link : Nat) : Rel.Side :=
  let right := X.rightEntry rightBase
  { right with regs := fun r =>
      if r = out then .var 45 else if r = src then .var 46
      else if r = count || r = link || 32 ≤ r then right.regs r else .var (64 + r) }

private def memcpyLoop (out src count : Nat) : Rel.RegionPair.CopyLoop :=
  { dstL := out, dstR := 45, srcL := src, srcR := 46, count := count, remaining := 32,
    maxOffset := 47, entryL := 0, entryR := 9, activeL := 1, activeR := 2 }

private def splitMemcpyChecks (dec : Rel.Path → Rel.Tm → Option Bool) (K : Rel.RegionPair.CopyLoop)
    (pin : Rel.Cut → List (Nat × Rel.Tm) → Rel.Side → Rel.Side → Nat → Option Rel.Tm) :
    Rel.SegmentChecks where
  cut := fun C cr l r path =>
    match pin C cr l r K.remaining with
    | some k => K.check dec l r path (.rop .sub (.var K.count) k)
    | none => false
  final := fun l r path =>
    Rel.eqUnder dec 4 path (l.regs K.dstL) (.var K.dstL) &&
    Rel.eqUnder dec 4 path (r.regs K.dstL) (.var K.dstR) &&
    K.check dec l r path (.var K.count)

private def copyLoadFacts (dec : Rel.Path → Rel.Tm → Option Bool) (K : Rel.RegionPair.CopyLoop) (tempL tempR : Nat)
    (left right : Rel.Side) (p : Rel.Path) : Rel.Path :=
  K.read.extend dec left right [tempL] [tempR] p

def rvCopyLoop := memcpyLoop 10 11 12
def armCopyLoop := memcpyLoop 0 1 2

def rvMemcpySplit := splitMemcpyCert rvMemcpyCert 10 12 11 13 1
def armMemcpySplit := splitMemcpyCert armMemcpyCert 0 2 1 3 30

private def checkRvMemcpySplit : Bool :=
  Rel.Gen.checkWithChecks Rel.Lowered.isa rvMemcpyDec (splitMemcpyChecks rvMemcpyDec rvCopyLoop Rel.Gen.pin)
    (copyLoadFacts rvMemcpyDec rvCopyLoop 14 15) rvMemcpyL (body rvMemcpyL) rvMemcpyR (body rvMemcpyR)
    rvMemcpySplit (Rel.entrySide leftBase) (splitMemcpyEntry rvMemcpySplit 10 11 12 1)

private def checkArmMemcpySplit : Bool :=
  Rel.Gen.checkWithChecks A64.Rel.isa armMemcpyDec (splitMemcpyChecks armMemcpyDec armCopyLoop Rel.Gen.pin)
    (copyLoadFacts armMemcpyDec armCopyLoop 4 5) armMemcpyL (body armMemcpyL) armMemcpyR (body armMemcpyR)
    armMemcpySplit (Rel.entrySide leftBase) (splitMemcpyEntry armMemcpySplit 0 1 2 30)

def memcpySig (dst src count : Reg) : Typed.Sig :=
  { params := [0,1,2], inRegs := [(dst,.var 0),(src,.var 1),(count,.var 2)],
    borrow := [
      ⟨⟨.tt,.bytes ⟨.var 0,.var 2,.rw,false,[]⟩⟩,[]⟩,
      ⟨⟨.tt,.bytes ⟨.var 1,.var 2,.ro,false,[]⟩⟩,[]⟩],
    outRegs := [(dst,.var 0)] }

def memcpyObservation (W : Rel.RegionPair.CopyWindows) (startL startR l r : Rel.Mem)
    (returnL returnR : Word) : Prop :=
  returnL = (W.dstL.region W.valL).base ∧ returnR = (W.dstR.region W.valR).base ∧
  BytesAgree l r (W.dstL.region W.valL).base (W.dstR.region W.valR).base (W.dstL.region W.valL).size ∧
  W.framedL startL l ∧ W.framedR startR r

private theorem memcpyObserve {K : Rel.RegionPair.CopyLoop}
    {pin : Rel.Cut → List (Nat × Rel.Tm) → Rel.Side → Rel.Side → Nat → Option Rel.Tm}
    {W : Rel.RegionPair.CopyWindows} {ρ : Rel.Env} {l r : Rel.Side} {p : Rel.Path}
    {dec : Rel.Path → Rel.Tm → Option Bool} (sound : Rel.DecSound dec)
    (inv : K.Inv W ρ) (path : p.Holds ρ) (ok : (splitMemcpyChecks dec K pin).final l r p = true) :
    memcpyObservation W (ρ.m K.entryL) (ρ.m K.entryR) (l.mem.M ρ) (r.mem.M ρ)
      ((l.regs K.dstL).W ρ) ((r.regs K.dstL).W ρ) := by
  change (_ && _ && _) = true at ok
  obtain ⟨⟨left, right⟩, store⟩ := (by
    simpa only [Bool.and_eq_true] using ok :
    (Rel.eqUnder dec 4 p (l.regs K.dstL) (.var K.dstL) = true ∧
      Rel.eqUnder dec 4 p (r.regs K.dstL) (.var K.dstR) = true) ∧
      K.check dec l r p (.var K.count) = true)
  obtain ⟨output, _, frameL, frameR⟩ := K.check_sound sound inv path store
  have leftEq := Rel.eqUnder_sound sound _ _ _ _ left path
  have rightEq := Rel.eqUnder_sound sound _ _ _ _ right path
  exact ⟨leftEq.trans inv.stable.dstL, rightEq.trans inv.stable.dstR,
    inv.stable.size ▸ W.prefix_bytes output, frameL, frameR⟩

private theorem memcpyAdvance {K : Rel.RegionPair.CopyLoop}
    {pin : Rel.Cut → List (Nat × Rel.Tm) → Rel.Side → Rel.Side → Nat → Option Rel.Tm}
    {W : Rel.RegionPair.CopyWindows} {ρ : Rel.Env} {C : Rel.Cut} {cr : List (Nat × Rel.Tm)}
    {l r : Rel.Side} {p : Rel.Path} (h : Bool → Nat → Word)
    {dec : Rel.Path → Rel.Tm → Option Bool} (sound : Rel.DecSound dec)
    (inv : K.Inv W ρ) (path : p.Holds ρ) (ok : (splitMemcpyChecks dec K pin).cut C cr l r p = true)
    (unchanged : ∀ i ∈ [K.dstL, K.dstR, K.srcL, K.srcR, K.count, K.maxOffset], pin C cr l r i = none)
    (entryL : C.memories l r K.entryL = none) (entryR : C.memories l r K.entryR = none)
    (activeL : C.memories l r K.activeL = some l.mem) (activeR : C.memories l r K.activeR = some r.mem) :
    K.Inv W { ρ.cutUsing (pin C cr l r) (C.memories l r) with h } := by
  change (match pin C cr l r K.remaining with
    | some k => K.check dec l r p (.rop .sub (.var K.count) k)
    | none => false) = true at ok
  split at ok
  · rename_i k hk
    exact K.advanceCut sound inv path ok h unchanged hk entryL entryR activeL activeR
  · cases ok

set_option maxHeartbeats 0 in
private theorem rvMemcpySplitCertified : checkRvMemcpySplit = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem armMemcpySplitCertified : checkArmMemcpySplit = true := by decide +kernel

-- Semantic negatives: the candidate stores one byte past the intended offset.
set_option maxHeartbeats 0 in
example : Rel.Gen.checkWithChecks Rel.Lowered.isa Rel.decArith (splitMemcpyChecks Rel.decArith rvCopyLoop Rel.Gen.pin)
    (copyLoadFacts Rel.decArith rvCopyLoop 14 15) rvMemcpyL (body rvMemcpyL)
    { rvMemcpyR with words := rvMemcpyR.words.set! 3 0x00f680a3 } (body rvMemcpyR)
    rvMemcpySplit (Rel.entrySide leftBase) (splitMemcpyEntry rvMemcpySplit 10 11 12 1) = false := by decide +kernel

set_option maxHeartbeats 0 in
example : Rel.Gen.checkWithChecks A64.Rel.isa Rel.decArith (splitMemcpyChecks Rel.decArith armCopyLoop Rel.Gen.pin)
    (copyLoadFacts Rel.decArith armCopyLoop 4 5) armMemcpyL (body armMemcpyL)
    { armMemcpyR with words := armMemcpyR.words.set! 3 0x39000465 } (body armMemcpyR)
    armMemcpySplit (Rel.entrySide leftBase) (splitMemcpyEntry armMemcpySplit 0 1 2 30) = false := by decide +kernel

set_option maxHeartbeats 0 in
theorem rvMemcpySplitSound {W : Rel.RegionPair.CopyWindows} {ρ : Rel.Env} {s t l r : State}
    (ctx : Rel.Gen.Ctx (M := Rel.traceMach s.trace) Rel.Lowered.isa ρ s
      (body rvMemcpyL) (body rvMemcpyR) 9 t.mem)
    (left : Rel.Gen.Rep (Rel.traceMach s.trace) 1 ρ (Rel.entrySide leftBase) s)
    (right : Rel.Gen.Rep (Rel.traceMach s.trace) 1 ρ (splitMemcpyEntry rvMemcpySplit 10 11 12 1) t)
    (pre : (Rel.factsPath rvMemcpySplit.pre).Holds ρ)
    (inv : rvCopyLoop.Inv W ρ)
    (runL : Rel.Run rvMemcpyL (body rvMemcpyL) s l)
    (runR : Rel.Run rvMemcpyR (body rvMemcpyR) t r) :
    memcpyObservation W s.mem t.mem l.mem r.mem (l.reg 10) (r.reg 10) := by
  apply Rel.Gen.checkWith_sound_with (M := Rel.traceMach s.trace) (Inv := rvCopyLoop.Inv W)
    (Rel.traceSym s.trace) rvMemcpyDecSound rvMemcpySplitCertified
    (fun _ _ _ _ => rvCopyLoop.extend_sound rvMemcpyDecSound) _ ctx left right rfl rfl pre inv
      _ (Rel.run_gen runL) (Rel.run_gen runR)
  · intro C cr a b p env u v member ih path _ checked
    simp [rvMemcpySplit, splitMemcpyCert, rvMemcpyCert, memcpyCert] at member
    subst C
    apply memcpyAdvance (h := (Rel.Gen.startEnv (M := Rel.traceMach s.trace) env u v).h) rvMemcpyDecSound ih path checked
    · intro i hi
      apply Rel.Gen.pin_none
      simp [rvCopyLoop, memcpyLoop] at hi
      rcases hi with (rfl | rfl | rfl | rfl | rfl | rfl) <;> decide
    · rfl
    · rfl
    · rfl
    · rfl
  · intro env a b p u v ih path checked cx repL repR _ _
    have observed := memcpyObserve rvMemcpyDecSound ih path checked
    obtain ⟨entryL, entryR⟩ := cx.entryMemory (by decide)
    rw [show env.m rvCopyLoop.entryL = _ from entryL, show env.m rvCopyLoop.entryR = _ from entryR,
      ← repL.2.2.2.2.1, ← repR.2.2.2.2.1,
      show (a.regs rvCopyLoop.dstL).W env = u.reg 10 from (repL.2.2.1 10 (by decide)).symm,
      show (b.regs rvCopyLoop.dstL).W env = v.reg 10 from (repR.2.2.1 10 (by decide)).symm] at observed
    exact observed

set_option maxHeartbeats 0 in
theorem armMemcpySplitSound {W : Rel.RegionPair.CopyWindows} {ρ : Rel.Env} {s t l r : Arm64.State}
    (ctx : Rel.Gen.Ctx (M := A64.Rel.mach) A64.Rel.isa ρ s
      (body armMemcpyL) (body armMemcpyR) 9 (A64.mem t))
    (left : Rel.Gen.Rep A64.Rel.mach A64.Rel.isa.ra ρ (Rel.entrySide leftBase) s)
    (right : Rel.Gen.Rep A64.Rel.mach A64.Rel.isa.ra ρ (splitMemcpyEntry armMemcpySplit 0 1 2 30) t)
    (pre : (Rel.factsPath armMemcpySplit.pre).Holds ρ)
    (inv : armCopyLoop.Inv W ρ)
    (runL : A64.Rel.Run armMemcpyL (body armMemcpyL) s l)
    (runR : A64.Rel.Run armMemcpyR (body armMemcpyR) t r) :
    memcpyObservation W (A64.mem s) (A64.mem t) (A64.mem l) (A64.mem r) (A64.reg l 0) (A64.reg r 0) := by
  apply Rel.Gen.checkWith_sound_with (M := A64.Rel.mach) (Inv := armCopyLoop.Inv W)
    A64.Rel.sym_sound armMemcpyDecSound armMemcpySplitCertified
    (fun _ _ _ _ => armCopyLoop.extend_sound armMemcpyDecSound) _ ctx left right rfl rfl pre inv
      _ runL runR
  · intro C cr a b p env u v member ih path _ checked
    simp [armMemcpySplit, splitMemcpyCert, armMemcpyCert, memcpyCert] at member
    subst C
    apply memcpyAdvance (h := (Rel.Gen.startEnv (M := A64.Rel.mach) env u v).h) armMemcpyDecSound ih path checked
    · intro i hi
      apply Rel.Gen.pin_none
      simp [armCopyLoop, memcpyLoop] at hi
      rcases hi with (rfl | rfl | rfl | rfl | rfl | rfl) <;> decide
    · rfl
    · rfl
    · rfl
    · rfl
  · intro env a b p u v ih path checked cx repL repR _ _
    have observed := memcpyObserve armMemcpyDecSound ih path checked
    obtain ⟨entryL, entryR⟩ := cx.entryMemory (by decide)
    rw [show env.m armCopyLoop.entryL = _ from entryL, show env.m armCopyLoop.entryR = _ from entryR,
      ← repL.2.2.2.2.1, ← repR.2.2.2.2.1,
      show (a.regs armCopyLoop.dstL).W env = A64.reg u 0 from repL.get (by decide),
      show (b.regs armCopyLoop.dstL).W env = A64.reg v 0 from repR.get (by decide)] at observed
    exact observed

theorem rvMemcpyChecked :
    Rel.PartialEquiv rvMemcpyL (body rvMemcpyL) leftBase rvMemcpyR (body rvMemcpyR) rightBase
      rvMemcpyCert.Pre rvMemcpyCert.obs :=
  Rel.check_sound (by decide +kernel)

theorem armMemcpyChecked :
    A64.Rel.PartialEquiv armMemcpyL (body armMemcpyL) leftBase armMemcpyR (body armMemcpyR) rightBase
      (A64.Rel.Pre armMemcpyCert) (A64.Rel.obsOf armMemcpyCert) :=
  A64.Rel.check_sound (by decide +kernel)

-- Semantic negative: the RV64 candidate writes to a different destination.
example : Rel.check rvMemcpyL (body rvMemcpyL) leftBase
    { rvMemcpyR with words := rvMemcpyR.words.set! 3 0x00f680a3 }
    (body rvMemcpyR) rightBase rvMemcpyCert = false := by decide +kernel

-- Semantic negative: the AArch64 candidate writes to a different destination.
example : A64.Rel.check armMemcpyL (body armMemcpyL) leftBase
    { armMemcpyR with words := armMemcpyR.words.set! 3 0x39000465 }
    (body armMemcpyR) rightBase armMemcpyCert = false := by decide +kernel

end NoCompiler.Deployment.Fixtures.Memory
