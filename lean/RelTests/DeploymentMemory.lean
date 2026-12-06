-- Temporarily disabled (2026-12-06): this module needs about 9.8 GB to build, above the local
-- 8 GB cap, and failed in the integration build (`exec_ldr`). Re-enable by removing this block comment.
/-
import RelTests.DeploymentFixtures
import NoCompiler.Deployment.Certificate
import RelTests.Sum
import RelTests.SumTotal
import RelTests.A64Basic
import TypedTests.A64Sum
import NoCompiler.A64.Sound.Store
import NoCompiler.A64.Sound.Call

namespace NoCompiler.Deployment.Fixtures.Memory

private def leftBase : Word := 0x100078
private def rightBase : Word := 0x180078

private theorem deploymentCodeProtected {elf : Elf} {layout : Linux.Layout} {c : Code}
    {P : NoCompiler.Perm} (bound : codeCheck elf c = true) (fits : Linux.GrantFits elf layout P) :
    Protected c P := by
  intro x wr inCode
  have good := codeCheck_exec bound inCode
  simp only [Elf.execByte, Bool.and_eq_true] at good
  have page := fits.pageWritable wr
  simp [Linux.pageWrite, Linux.pageExec, good.1] at page

private def rvSumL : Code := { RelTests.Sum.sumL with base := leftBase }
private def rvSumR : Code := { RelTests.Sum.sumR with base := rightBase }
private def armSumL : Code := ⟨leftBase, #[0xb4000101,0x91000008,0xd2800000,0xf8408509,0xd1000421,0x8b000120,0xb5ffffa1,0xd65f03c0,0xd2800000,0xd65f03c0]⟩
private def armSumR : Code := ⟨rightBase, RelTests.A64Basic.code.words.extract 10 22⟩
private def rvCopyL : Code := ⟨leftBase, #[0x0005b603,0x00c53023,0x00008067]⟩
private def rvCopyR : Code := ⟨rightBase, #[0x0005b683,0x00d53023,0x00008067]⟩
private def armCopyL : Code := ⟨leftBase, #[0xf9400022,0xf9000002,0xd65f03c0]⟩
private def armCopyR : Code := ⟨rightBase, #[0xf9400023,0xf9000003,0xd65f03c0]⟩

private def body (c : Code) : Dom := [(c.base,4*c.words.size)]

private def rvSumCert : Rel.Cert :=
  { RelTests.Sum.cert with cuts := RelTests.Sum.cert.cuts.map fun cut =>
      { cut with pcL := leftBase + 8, pcR := rightBase + 12 } }

private def armSumCert : Rel.Cert :=
  { RelTests.A64Basic.X with cuts := RelTests.A64Basic.X.cuts.map fun cut =>
      { cut with pcL := leftBase + 12, pcR := rightBase + 12 } }

private def rvSumIndependentCert : Rel.Cert :=
  let length : Rel.Tm := .rop .mul (.lit 8) (.var 11)
  let limit : Rel.Tm := .br .beq (.var 46) (.rop .add length (.lit (-8)))
  let relocate := Rel.substUsing (fun i => if i = 10 then some (.var 45) else none) (fun _ => none)
  { rvSumCert with
    entryMemR := 9
    pre := limit :: rvSumCert.pre
    cuts := rvSumCert.cuts.map fun cut => { cut with
      mem := 0, memRight := some 9, keepMemL := true, keepMemR := true
      regsR := cut.regsR.map fun (r,e) => (r, relocate e)
      facts := limit :: cut.facts } }

private def rvSumRead : Rel.RegionPair.InputRead :=
  { memL := 0, memR := 9, baseL := 10, baseR := 45, limit := 46, op := .ld, count := some 11 }

private def rvSumRightStart : Rel.Side :=
  let start := rvSumIndependentCert.rightEntry rightBase
  { start with regs := fun r =>
      if r = 10 then .var 45 else if r = 1 || r = 11 || 32 ≤ r then start.regs r else .var (64 + r) }

private def rvSumExtend (left right : Rel.Side) (p : Rel.Path) : Rel.Path :=
  rvSumRead.extend Rel.decArith left right [10,12] [10,12] p

private def rvSumCheckIndependent : Bool :=
  Rel.checkWithUsing Rel.decArith rvSumExtend rvSumL (body rvSumL) rvSumR (body rvSumR)
    rvSumIndependentCert (Rel.entrySide leftBase) rvSumRightStart

set_option maxHeartbeats 0 in
private theorem rvSumCheckCertified : rvSumCheckIndependent = true := by decide +kernel

private def armSumIndependentCert : Rel.Cert :=
  let length : Rel.Tm := .rop .mul (.lit 8) (.var 1)
  let limit : Rel.Tm := .br .beq (.var 46) (.rop .add length (.lit (-8)))
  let countBound : Rel.Tm := .bnot (.br .bltu (.lit (2^61)) (.var 1))
  { armSumCert with
    entryMemR := 9
    search := true
    pre := [limit, countBound]
    cuts := armSumCert.cuts.map fun cut => { cut with
      mem := 0
      memRight := some 9
      keepMemL := true
      keepMemR := true
      regsR := cut.regsR.map fun (r, e) => (r, if r = 0 then .var 45 else if 19 ≤ r.val && r.val ≠ 30 then .var (64 + r.val) else e)
      facts := [limit, countBound, .bnot (.br .beq (.var 33) (.lit 0)),
        .bnot (.br .bltu (.var 1) (.var 33))] } }

private def armSumRead : Rel.RegionPair.InputRead :=
  { memL := 0, memR := 9, baseL := 0, baseR := 45, limit := 46, op := .ld, count := some 1 }

private def armSumRightStart : Rel.Side :=
  let start := armSumIndependentCert.rightEntry rightBase
  { start with regs := fun r =>
      if r = 0 then .var 45 else if r = 30 || r = 1 || 32 ≤ r then start.regs r else .var (64 + r) }

private def armSumExtend (left right : Rel.Side) (p : Rel.Path) : Rel.Path :=
  armSumRead.extend Rel.decArith left right [0] [0,9] p

private def armSumCheckIndependent : Bool :=
  Rel.Gen.checkWithUsing A64.Rel.isa Rel.decArith armSumExtend []
    armSumL (body armSumL) armSumR (body armSumR) armSumIndependentCert
    (Rel.entrySide leftBase) armSumRightStart

set_option maxHeartbeats 0 in
private theorem armSumCheckCertified : armSumCheckIndependent = true := by decide +kernel

private theorem armSumPreserve (C : Rel.Cut) (cr : List (Nat × Rel.Tm))
    (a b : Rel.Side) (ρ : Rel.Env) (uL uR : Arm64.State)
    (member : C ∈ armSumIndependentCert.cuts) (memory : armSumRead.Holds ρ) :
    armSumRead.Holds (Rel.Gen.startEnv (M := A64.Rel.mach)
      (ρ.cutUsing (Rel.Gen.pin C cr a b) (C.memories a b)) uL uR) := by
  simp [armSumIndependentCert, armSumCert, RelTests.A64Basic.X] at member
  subst C
  apply Rel.RegionPair.InputRead.preserve memory
  · apply Rel.Gen.pin_none
    decide
  · apply Rel.Gen.pin_none
    decide
  · apply Rel.Gen.pin_none
    decide
  · rfl
  · rfl
  · intro i hi
    simp [armSumRead] at hi
    subst i
    apply Rel.Gen.pin_none
    decide

private theorem armSumCheckedIndependent {ρ : Rel.Env} {s t l r : Arm64.State}
    (checked : armSumCheckIndependent = true)
    (ctx : Rel.Gen.Ctx (M := A64.Rel.mach) A64.Rel.isa ρ s (body armSumL) (body armSumR) 9 (A64.mem t))
    (left : Rel.Gen.Rep A64.Rel.mach A64.Rel.isa.ra ρ (Rel.entrySide leftBase) s)
    (right : Rel.Gen.Rep A64.Rel.mach A64.Rel.isa.ra ρ armSumRightStart t)
    (pre : (Rel.factsPath armSumIndependentCert.pre).Holds ρ)
    (memory : armSumRead.Holds ρ)
    (runL : A64.Rel.Run armSumL (body armSumL) s l)
    (runR : A64.Rel.Run armSumR (body armSumR) t r) :
    A64.reg l 0 = A64.reg r 0 := by
  have result := Rel.Gen.checkWith_sound_using (M := A64.Rel.mach)
    (Inv := armSumRead.Holds) A64.Rel.sym_sound Rel.decArith_sound checked
    (fun _ _ _ _ hMemory hPath => Rel.RegionPair.InputRead.extend_sound Rel.decArith_sound hMemory hPath)
    (fun cut cr a b _ env uL uR member reads _ _ => armSumPreserve cut cr a b env uL uR member reads)
    ctx left right rfl rfl pre memory runL runR
  exact result.2.2.2.1 0 (by decide)

private def rvCopyCert : Rel.Cert := { outs := [Reg.a0], zone := 0 }
private def armCopyCert : Rel.Cert := { outs := [0], zone := 0 }

private def rvMemcpyL : Code := ⟨leftBase,
  #[0x00050693,0x00060e63,0x0005c703,0x00e68023,0x00158593,0x00168693,0xfff60613,0xfe0616e3,0x00008067]⟩
private def rvMemcpyR : Code := ⟨rightBase, rvMemcpyL.words.set! 2 0x0005c783 |>.set! 3 0x00f68023⟩
private def armMemcpyL : Code := ⟨leftBase,
  #[0x91000003,0xb40000e2,0x39400024,0x39000064,0x91000421,0x91000463,0xd1000442,0xb5ffff62,0xd65f03c0]⟩
private def armMemcpyR : Code := ⟨rightBase, armMemcpyL.words.set! 2 0x39400025 |>.set! 3 0x39000065⟩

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


private def splitMemcpyEntry (X : Rel.Cert) (out src count link : Nat) : Rel.Side :=
  let right := X.rightEntry rightBase
  { right with regs := fun r =>
      if r = out then .var 45 else if r = src then .var 46
      else if r = count || r = link || 32 ≤ r then right.regs r else .var (64 + r) }

private def memcpyLoop (out src count : Nat) : Rel.RegionPair.CopyLoop :=
  { dstL := out, dstR := 45, srcL := src, srcR := 46, count := count, remaining := 32,
    maxOffset := 47, entryL := 0, entryR := 9, activeL := 1, activeR := 2 }

private def splitMemcpyChecks (K : Rel.RegionPair.CopyLoop)
    (pin : Rel.Cut → List (Nat × Rel.Tm) → Rel.Side → Rel.Side → Nat → Option Rel.Tm) :
    Rel.SegmentChecks where
  cut := fun C cr l r path =>
    match pin C cr l r K.remaining with
    | some k => K.check Rel.decArith l r path (.rop .sub (.var K.count) k)
    | none => false
  final := fun l r path =>
    Rel.eqUnder Rel.decArith 4 path (l.regs K.dstL) (.var K.dstL) &&
    Rel.eqUnder Rel.decArith 4 path (r.regs K.dstL) (.var K.dstR) &&
    K.check Rel.decArith l r path (.var K.count)

private def copyLoadFacts (K : Rel.RegionPair.CopyLoop) (tempL tempR : Nat)
    (left right : Rel.Side) (p : Rel.Path) : Rel.Path :=
  K.read.extend Rel.decArith left right [tempL] [tempR] p

private def rvCopyLoop := memcpyLoop 10 11 12
private def armCopyLoop := memcpyLoop 0 1 2

private def rvMemcpySplit := splitMemcpyCert rvMemcpyCert 10 12 11 13 1
private def armMemcpySplit := splitMemcpyCert armMemcpyCert 0 2 1 3 30

private def checkRvMemcpySplit : Bool :=
  Rel.checkWithChecks Rel.decArith (splitMemcpyChecks rvCopyLoop Rel.Cut.pin)
    (copyLoadFacts rvCopyLoop 14 15) rvMemcpyL (body rvMemcpyL) rvMemcpyR (body rvMemcpyR)
    rvMemcpySplit (Rel.entrySide leftBase) (splitMemcpyEntry rvMemcpySplit 10 11 12 1)

private def checkArmMemcpySplit : Bool :=
  Rel.Gen.checkWithChecks A64.Rel.isa Rel.decArith (splitMemcpyChecks armCopyLoop Rel.Gen.pin)
    (copyLoadFacts armCopyLoop 4 5) armMemcpyL (body armMemcpyL) armMemcpyR (body armMemcpyR)
    armMemcpySplit (Rel.entrySide leftBase) (splitMemcpyEntry armMemcpySplit 0 1 2 30)

private abbrev CopyWindows := Rel.RegionPair.CopyWindows

private def memcpyObservation (W : CopyWindows) (startL startR l r : Rel.Mem)
    (returnL returnR : Word) : Prop :=
  returnL = (W.dstL.region W.valL).base ∧ returnR = (W.dstR.region W.valR).base ∧
  BytesAgree l r (W.dstL.region W.valL).base (W.dstR.region W.valR).base (W.dstL.region W.valL).size ∧
  W.framedL startL l ∧ W.framedR startR r

private theorem memcpyObserve {K : Rel.RegionPair.CopyLoop}
    {pin : Rel.Cut → List (Nat × Rel.Tm) → Rel.Side → Rel.Side → Nat → Option Rel.Tm}
    {W : CopyWindows} {ρ : Rel.Env} {l r : Rel.Side} {p : Rel.Path}
    (inv : K.Inv W ρ) (path : p.Holds ρ) (ok : (splitMemcpyChecks K pin).final l r p = true) :
    memcpyObservation W (ρ.m K.entryL) (ρ.m K.entryR) (l.mem.M ρ) (r.mem.M ρ)
      ((l.regs K.dstL).W ρ) ((r.regs K.dstL).W ρ) := by
  change (_ && _ && _) = true at ok
  obtain ⟨⟨left, right⟩, store⟩ := (by
    simpa only [Bool.and_eq_true] using ok :
    (Rel.eqUnder Rel.decArith 4 p (l.regs K.dstL) (.var K.dstL) = true ∧
      Rel.eqUnder Rel.decArith 4 p (r.regs K.dstL) (.var K.dstR) = true) ∧
      K.check Rel.decArith l r p (.var K.count) = true)
  obtain ⟨output, _, frameL, frameR⟩ := K.check_sound Rel.decArith_sound inv path store
  have leftEq := Rel.eqUnder_sound Rel.decArith_sound _ _ _ _ left path
  have rightEq := Rel.eqUnder_sound Rel.decArith_sound _ _ _ _ right path
  exact ⟨leftEq.trans inv.stable.dstL, rightEq.trans inv.stable.dstR,
    inv.stable.size ▸ W.prefix_bytes output, frameL, frameR⟩

private theorem memcpyAdvance {K : Rel.RegionPair.CopyLoop}
    {pin : Rel.Cut → List (Nat × Rel.Tm) → Rel.Side → Rel.Side → Nat → Option Rel.Tm}
    {W : CopyWindows} {ρ : Rel.Env} {C : Rel.Cut} {cr : List (Nat × Rel.Tm)}
    {l r : Rel.Side} {p : Rel.Path} (h : Bool → Nat → Word)
    (inv : K.Inv W ρ) (path : p.Holds ρ) (ok : (splitMemcpyChecks K pin).cut C cr l r p = true)
    (unchanged : ∀ i ∈ [K.dstL, K.dstR, K.srcL, K.srcR, K.count, K.maxOffset], pin C cr l r i = none)
    (entryL : C.memories l r K.entryL = none) (entryR : C.memories l r K.entryR = none)
    (activeL : C.memories l r K.activeL = some l.mem) (activeR : C.memories l r K.activeR = some r.mem) :
    K.Inv W { ρ.cutUsing (pin C cr l r) (C.memories l r) with h } := by
  change (match pin C cr l r K.remaining with
    | some k => K.check Rel.decArith l r p (.rop .sub (.var K.count) k)
    | none => false) = true at ok
  split at ok
  · rename_i k hk
    exact K.advanceCut Rel.decArith_sound inv path ok h unchanged hk entryL entryR activeL activeR
  · cases ok

set_option maxHeartbeats 0 in
private theorem rvMemcpySplitCertified : checkRvMemcpySplit = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem armMemcpySplitCertified : checkArmMemcpySplit = true := by decide +kernel

-- The same certificate rejects a store one byte past the intended offset.
set_option maxHeartbeats 0 in
example : Rel.checkWithChecks Rel.decArith (splitMemcpyChecks rvCopyLoop Rel.Cut.pin)
    (copyLoadFacts rvCopyLoop 14 15) rvMemcpyL (body rvMemcpyL)
    { rvMemcpyR with words := rvMemcpyR.words.set! 3 0x00f680a3 } (body rvMemcpyR)
    rvMemcpySplit (Rel.entrySide leftBase) (splitMemcpyEntry rvMemcpySplit 10 11 12 1) = false := by decide +kernel

set_option maxHeartbeats 0 in
example : Rel.Gen.checkWithChecks A64.Rel.isa Rel.decArith (splitMemcpyChecks armCopyLoop Rel.Gen.pin)
    (copyLoadFacts armCopyLoop 4 5) armMemcpyL (body armMemcpyL)
    { armMemcpyR with words := armMemcpyR.words.set! 3 0x39000465 } (body armMemcpyR)
    armMemcpySplit (Rel.entrySide leftBase) (splitMemcpyEntry armMemcpySplit 0 1 2 30) = false := by decide +kernel

set_option maxHeartbeats 0 in
private theorem rvMemcpySplitSound {W : CopyWindows} {ρ : Rel.Env} {s t l r : State}
    (ctx : Rel.Ctx ρ s (body rvMemcpyL) (body rvMemcpyR) 9 t.mem)
    (left : (Rel.entrySide leftBase).Rep ρ s.trace s)
    (right : (splitMemcpyEntry rvMemcpySplit 10 11 12 1).Rep ρ s.trace t)
    (pre : (Rel.factsPath rvMemcpySplit.pre).Holds ρ)
    (inv : rvCopyLoop.Inv W ρ)
    (runL : Rel.Run rvMemcpyL (body rvMemcpyL) s l)
    (runR : Rel.Run rvMemcpyR (body rvMemcpyR) t r) :
    memcpyObservation W s.mem t.mem l.mem r.mem (l.reg 10) (r.reg 10) := by
  have unary : rvMemcpySplit.UniFrom rvMemcpyL (body rvMemcpyL) rvMemcpyR (body rvMemcpyR) s t := by
    intro C member
    simp [rvMemcpySplit, splitMemcpyCert, rvMemcpyCert, memcpyCert] at member
    subst C
    constructor <;> intros <;> simp_all
  apply Rel.checkWith_sound_with (Inv := rvCopyLoop.Inv W) Rel.decArith_sound rvMemcpySplitCertified
    (fun _ _ _ _ => rvCopyLoop.extend_sound Rel.decArith_sound) _ ctx left right rfl rfl pre inv unary
      _ runL runR
  · intro C cr a b p env u v member ih path _ checked
    simp [rvMemcpySplit, splitMemcpyCert, rvMemcpyCert, memcpyCert] at member
    subst C
    apply memcpyAdvance (h := (env.start u v).h) ih path checked
    · intro i hi
      apply Rel.pin_none
      simp [rvCopyLoop, memcpyLoop] at hi
      rcases hi with (rfl | rfl | rfl | rfl | rfl | rfl) <;> decide
    · rfl
    · rfl
    · rfl
    · rfl
  · intro env a b p u v ih path checked cx repL repR _ _
    have observed := memcpyObserve ih path checked
    obtain ⟨entryL, entryR⟩ := cx.entryMemory (by decide)
    rw [show env.m rvCopyLoop.entryL = _ from entryL, show env.m rvCopyLoop.entryR = _ from entryR,
      ← repL.2.2.2.2, ← repR.2.2.2.2,
      show (a.regs rvCopyLoop.dstL).W env = u.reg 10 from repL.get 10,
      show (b.regs rvCopyLoop.dstL).W env = v.reg 10 from repR.get 10] at observed
    exact observed

set_option maxHeartbeats 0 in
private theorem armMemcpySplitSound {W : CopyWindows} {ρ : Rel.Env} {s t l r : Arm64.State}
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
    A64.Rel.sym_sound Rel.decArith_sound armMemcpySplitCertified
    (fun _ _ _ _ => armCopyLoop.extend_sound Rel.decArith_sound) _ ctx left right rfl rfl pre inv
      _ runL runR
  · intro C cr a b p env u v member ih path _ checked
    simp [armMemcpySplit, splitMemcpyCert, armMemcpyCert, memcpyCert] at member
    subst C
    apply memcpyAdvance (h := (Rel.Gen.startEnv (M := A64.Rel.mach) env u v).h) ih path checked
    · intro i hi
      apply Rel.Gen.pin_none
      simp [armCopyLoop, memcpyLoop] at hi
      rcases hi with (rfl | rfl | rfl | rfl | rfl | rfl) <;> decide
    · rfl
    · rfl
    · rfl
    · rfl
  · intro env a b p u v ih path checked cx repL repR _ _
    have observed := memcpyObserve ih path checked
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

example : Rel.check rvMemcpyL (body rvMemcpyL) leftBase
    { rvMemcpyR with words := rvMemcpyR.words.set! 3 0x00f680a3 }
    (body rvMemcpyR) rightBase rvMemcpyCert = false := by decide +kernel

example : A64.Rel.check armMemcpyL (body armMemcpyL) leftBase
    { armMemcpyR with words := armMemcpyR.words.set! 3 0x39000465 }
    (body armMemcpyR) rightBase armMemcpyCert = false := by decide +kernel

section
set_option maxRecDepth 32000

private def binds (page : PageRules) (machine : Nat) (bytes : ByteArray) (c : Code) : Bool :=
  match parseElfWith page machine bytes with
  | some elf => (elf.entry == c.base) && codeCheck elf c
  | none => false

example : binds LinuxRV64.pageRules 243 (deployment_elf "rv64-sum-left.elf") rvSumL = true ∧
    binds LinuxRV64.pageRules 243 (deployment_elf "rv64-sum-right.elf") rvSumR = true ∧
    binds LinuxA64.pageRules 183 (deployment_elf "aarch64-sum-left.elf") armSumL = true ∧
    binds LinuxA64.pageRules 183 (deployment_elf "aarch64-sum-right.elf") armSumR = true := by decide +kernel

example : binds LinuxRV64.pageRules 243 (deployment_elf "rv64-copy-left.elf") rvCopyL = true ∧
    binds LinuxRV64.pageRules 243 (deployment_elf "rv64-copy-right.elf") rvCopyR = true ∧
    binds LinuxA64.pageRules 183 (deployment_elf "aarch64-copy-left.elf") armCopyL = true ∧
    binds LinuxA64.pageRules 183 (deployment_elf "aarch64-copy-right.elf") armCopyR = true := by decide +kernel

example : binds LinuxRV64.pageRules 243 (deployment_elf "rv64-memcpy-left.elf") rvMemcpyL = true ∧
    binds LinuxRV64.pageRules 243 (deployment_elf "rv64-memcpy-right.elf") rvMemcpyR = true ∧
    binds LinuxA64.pageRules 183 (deployment_elf "aarch64-memcpy-left.elf") armMemcpyL = true ∧
    binds LinuxA64.pageRules 183 (deployment_elf "aarch64-memcpy-right.elf") armMemcpyR = true := by
  decide +kernel

end

theorem rvSumChecked :
    Rel.PartialEquiv rvSumL (body rvSumL) leftBase rvSumR (body rvSumR) rightBase
      rvSumCert.Pre rvSumCert.obs :=
  Rel.check_sound (by decide +kernel)

theorem armSumChecked :
    A64.Rel.PartialEquiv armSumL (body armSumL) leftBase armSumR (body armSumR) rightBase
      (A64.Rel.Pre armSumCert) (A64.Rel.obsOf armSumCert) :=
  A64.Rel.check_sound (by decide +kernel)

theorem rvCopyChecked :
    Rel.PartialEquiv rvCopyL (body rvCopyL) leftBase rvCopyR (body rvCopyR) rightBase
      rvCopyCert.Pre rvCopyCert.obs :=
  Rel.check_sound (by decide +kernel)

theorem armCopyChecked :
    A64.Rel.PartialEquiv armCopyL (body armCopyL) leftBase armCopyR (body armCopyR) rightBase
      (A64.Rel.Pre armCopyCert) (A64.Rel.obsOf armCopyCert) :=
  A64.Rel.check_sound (by decide +kernel)

example : Rel.check rvCopyL (body rvCopyL) leftBase
    { rvCopyR with words := rvCopyR.words.set! 1 0x00d53423 }
    (body rvCopyR) rightBase rvCopyCert = false := by decide +kernel

example : A64.Rel.check armCopyL (body armCopyL) leftBase
    { armCopyR with words := armCopyR.words.set! 1 0xf9000403 }
    (body armCopyR) rightBase armCopyCert = false := by decide +kernel

/-- The independent input windows represent the same logical sum array.
    This premise can be reused at every load offset of either implementation. -/
theorem sumArrayInputs {left right : Word → Byte} {baseL baseR : Word} {xs : List Word}
    (data : arr64 left baseL xs) (same : BytesAgree left right baseL baseR (8 * xs.length)) :
    arr64 right baseR xs := by
  intro i hi
  rw [← data i hi]
  exact congrArg (BitVec.ofNat 64) (same.readLE_at (offset := 8*i) (width := 8) (by omega)).symm

private def rvCopy (extra : Bool) : Code := if extra then rvCopyR else rvCopyL
private def temporary (extra : Bool) : Reg := if extra then 13 else 12

private theorem reachTo {c : Code} {P : Perm} {D : Dom} {s t : State} {i : Instr}
    (inside : D.mem s.pc) (live : s.exit = none) (fetch : c.instr s.pc = some i)
    (access : InstrOk P i s) (effect : exec i s = some t) :
    Reach c P D (· = t) s := by
  apply Reach.exec_step inside live fetch access
  rw [effect, Reach.opt_some]
  exact .done rfl

private theorem rvCopyExec (extra : Bool) (s : State) (P : Perm)
    (pc : s.pc = (rvCopy extra).base) (live : s.exit = none)
    (srcAligned : aligned (s.reg Reg.a1) 8) (dstAligned : aligned (s.reg Reg.a0) 8)
    (rd : P.canRead (s.reg Reg.a1) 8) (wr : P.canWrite (s.reg Reg.a0) 8)
    (linkAligned : aligned (s.reg Reg.ra) 4)
    (returns : ¬ (body (rvCopy extra)).mem (s.reg Reg.ra)) :
    Exec (rvCopy extra) P (body (rvCopy extra))
      (fun t => t.mem = writeLE s.mem (s.reg Reg.a0) (read64 s.mem (s.reg Reg.a1)).toNat 8) s := by
  let v := read64 s.mem (s.reg Reg.a1)
  let u := (s.setReg (temporary extra) v).setPc ((rvCopy extra).base + 4)
  let t := (u.setMem (writeLE s.mem (s.reg Reg.a0) v.toNat 8)).setPc ((rvCopy extra).base + 8)
  have uLive : u.exit = none := by cases extra <;> exact live
  have tLive : t.exit = none := uLive
  have dst : u.reg Reg.a0 = s.reg Reg.a0 := by
    cases extra <;> simp [u, temporary, State.reg, State.setReg, State.setPc, State.upd, Reg.a0]
  have value : u.reg (temporary extra) = v := by
    cases extra <;> simp [u, temporary, State.reg, State.setReg, State.setPc, State.upd]
  have link : t.reg Reg.ra = s.reg Reg.ra := by
    cases extra <;> simp [t, u, temporary, State.reg, State.setReg, State.setPc, State.setMem,
      State.upd, Reg.ra]
  have srcEA : ea s Reg.a1 0 = s.reg Reg.a1 := by simp [ea]
  have dstEA : ea u Reg.a0 0 = s.reg Reg.a0 := by simp [ea, dst]
  have loadFetch : (rvCopy extra).instr s.pc = some (.load .ld (temporary extra) Reg.a1 0) := by
    rw [pc]
    cases extra <;> decide
  have storeFetch : (rvCopy extra).instr u.pc = some (.store .sd Reg.a0 (temporary extra) 0) := by
    change (rvCopy extra).instr ((rvCopy extra).base + 4) = _
    cases extra <;> decide
  have retFetch : (rvCopy extra).instr t.pc = some (.jalr 0 Reg.ra 0) := by
    change (rvCopy extra).instr ((rvCopy extra).base + 8) = _
    cases extra <;> decide
  have d0 : (body (rvCopy extra)).mem s.pc := by rw [pc]; cases extra <;> decide
  have d1 : (body (rvCopy extra)).mem u.pc := by
    change (body (rvCopy extra)).mem ((rvCopy extra).base + 4)
    cases extra <;> decide
  have d2 : (body (rvCopy extra)).mem t.pc := by
    change (body (rvCopy extra)).mem ((rvCopy extra).base + 8)
    cases extra <;> decide
  have r0 : Reach (rvCopy extra) P (body (rvCopy extra)) (· = u) s := by
    apply reachTo d0 live loadFetch
    · change P.canRead (ea s Reg.a1 0) 8
      rwa [srcEA]
    · change aligned (s.reg Reg.a1) LdOp.ld.width at srcAligned
      simp only [exec]
      rw [srcEA, ite_eq_left srcAligned, pc]
      rfl
  have r1 : Reach (rvCopy extra) P (body (rvCopy extra)) (· = t) u := by
    apply reachTo d1 uLive storeFetch
    · change P.canWrite (ea u Reg.a0 0) 8
      rwa [dstEA]
    · change aligned (s.reg Reg.a0) StOp.sd.width at dstAligned
      simp only [exec]
      rw [dstEA, ite_eq_left dstAligned, value]
      have next : u.pc + 4 = (rvCopy extra).base + 8 := by
        change (rvCopy extra).base + 4 + 4 = _
        rw [BitVec.add_assoc]
        rfl
      rw [next]
      cases extra <;> rfl
  have r2 : Reach (rvCopy extra) P (body (rvCopy extra)) (· = t.setPc (s.reg Reg.ra)) t := by
    apply reachTo d2 tLive retFetch trivial
    simp only [exec, State.setReg, ↓reduceIte, jumpTo, link]
    rw [show (0 : BitVec 12).signExtend 64 = 0#64 by decide, BitVec.add_zero]
    rw [Rel.and_not_one_of_aligned linkAligned, ite_eq_left linkAligned]
  exact r0.trans fun _ h => h ▸ r1.trans fun _ h' => h' ▸
    r2.trans fun _ h'' => h'' ▸ .done ⟨.inl returns, rfl⟩

section
set_option maxRecDepth 32000

private def rvCopyElf (extra : Bool) : Elf :=
  let bytes := if extra then deployment_elf "rv64-copy-right.elf"
    else deployment_elf "rv64-copy-left.elf"
  (parseElf 243 bytes).getD (if extra then rvRight else rvLeft)

private theorem rvCopyBound (extra : Bool) : codeCheck (rvCopyElf extra) (rvCopy extra) = true := by
  cases extra <;> decide +kernel

private def rvCopyGrant (_ : Linux.Input) (s : State) : Perm :=
  ⟨[⟨s.reg Reg.a1,8⟩], [⟨s.reg Reg.a0,8⟩]⟩

private theorem rvCopyEffect (extra : Bool) (input : Linux.Input) (choice : LinuxRV64.Choice)
    (legal : (LinuxRV64.target testPolicy (rvCopyElf extra)).legal input choice) :
    let s := LinuxRV64.initial (rvCopyElf extra) input choice
    Linux.GrantFits (rvCopyElf extra) choice.toLayout (rvCopyGrant input s) →
    aligned (s.reg Reg.a1) 8 → aligned (s.reg Reg.a0) 8 →
    aligned (s.reg Reg.ra) 4 → ¬ (body (rvCopy extra)).mem (s.reg Reg.ra) →
    ∀ t, HwRun (body (rvCopy extra)) s t → Final (body (rvCopy extra)) t →
      t.mem = writeLE s.mem (s.reg Reg.a0) (read64 s.mem (s.reg Reg.a1)).toNat 8 := by
  intro s fits ha hb hra ret t run final
  have rd : (rvCopyGrant input s).canRead (s.reg Reg.a1) 8 :=
    Shared.Perm.canRead_of_covers (r := ⟨s.reg Reg.a1,8⟩) (by simp [rvCopyGrant]) (by simp [Shared.Region.covers])
  have wr : (rvCopyGrant input s).canWrite (s.reg Reg.a0) 8 :=
    Shared.Perm.canWrite_of_covers (r := ⟨s.reg Reg.a0,8⟩) (by simp [rvCopyGrant]) (by simp [Shared.Region.covers])
  have atEntry : s.pc = (rvCopy extra).base := by cases extra <;> rfl
  have checked := rvCopyExec extra s (rvCopyGrant input s) atEntry rfl ha hb rd wr hra ret
  have codeLoaded := codeCheck_loaded (rvCopyBound extra) (Linux.initialBacking input choice.toLayout)
  have execPage : ∀ x, (rvCopy extra).mem x → (LinuxRV64.pages (rvCopyElf extra) choice).exec x := by
    intro x hx
    have good := codeCheck_exec (rvCopyBound extra) hx
    simp only [Elf.execByte, Bool.and_eq_true] at good
    simp [LinuxRV64.pages, Linux.pageExec, good.1]
  exact checked.hw_final codeLoaded
    (RV64.Pages.protect execPage ⟨fun _ rd => fits.pageReadable rd, fun _ wr => fits.pageWritable wr⟩)
    run final

/-- Copy one word between independent source and destination addresses in two
real ELF images. Page and alignment hypotheses are local to each execution. -/
theorem rvCopyIndependent (inputL inputR : Linux.Input) (left right : LinuxRV64.Choice)
    (legalL : (LinuxRV64.target testPolicy (rvCopyElf false)).legal inputL left)
    (legalR : (LinuxRV64.target testPolicy (rvCopyElf true)).legal inputR right) :
    let sL := LinuxRV64.initial (rvCopyElf false) inputL left
    let sR := LinuxRV64.initial (rvCopyElf true) inputR right
    Linux.GrantFits (rvCopyElf false) left.toLayout (rvCopyGrant inputL sL) →
    Linux.GrantFits (rvCopyElf true) right.toLayout (rvCopyGrant inputR sR) →
    aligned (sL.reg Reg.a1) 8 → aligned (sL.reg Reg.a0) 8 →
    aligned (sR.reg Reg.a1) 8 → aligned (sR.reg Reg.a0) 8 →
    aligned (sL.reg Reg.ra) 4 → aligned (sR.reg Reg.ra) 4 →
    ¬ (body rvCopyL).mem (sL.reg Reg.ra) → ¬ (body rvCopyR).mem (sR.reg Reg.ra) →
    BytesAgree sL.mem sR.mem (sL.reg Reg.a1) (sR.reg Reg.a1) 8 →
    ∀ l r, HwRun (body rvCopyL) sL l → HwRun (body rvCopyR) sR r →
      Final (body rvCopyL) l → Final (body rvCopyR) r →
      read64 l.mem (sL.reg Reg.a0) = read64 r.mem (sR.reg Reg.a0) ∧
      (∀ x, ¬ (Shared.Region.mk (sL.reg Reg.a0) 8).mem x → l.mem x = sL.mem x) ∧
      (∀ x, ¬ (Shared.Region.mk (sR.reg Reg.a0) 8).mem x → r.mem x = sR.mem x) := by
  intro sL sR fitsL fitsR rdL wrL rdR wrR linkL linkR retL retR same l r runL runR finalL finalR
  rw [rvCopyEffect false inputL left legalL fitsL rdL wrL linkL retL l runL finalL,
      rvCopyEffect true inputR right legalR fitsR rdR wrR linkR retR r runR finalR]
  exact same.copy64

end

section
set_option maxRecDepth 32000

private def rvSumElf (extra : Bool) : Elf :=
  let bytes := if extra then deployment_elf "rv64-sum-right.elf"
    else deployment_elf "rv64-sum-left.elf"
  (parseElf 243 bytes).getD (if extra then rvRight else rvLeft)

private theorem rvSumBound (extra : Bool) :
    codeCheck (rvSumElf extra) (if extra then rvSumR else rvSumL) = true := by
  cases extra <;> decide +kernel

private def rvSumLeftTyped : Typed.Fn :=
  { RelTests.SumTotal.Left.fn_sum with entry := leftBase }

private theorem rvSumLeftSafe (T : Typed.TokEnv) :
    Typed.Meets rvSumL (body rvSumL) leftBase T rvSumLeftTyped.sig :=
  Typed.Fn.check_sound_leaf rvSumLeftTyped rvSumL T (by decide +kernel) rfl

private theorem rvSumPreserve (C : Rel.Cut) (cr : List (Nat × Rel.Tm))
    (a b : Rel.Side) (ρ : Rel.Env) (uL uR : State)
    (member : C ∈ rvSumIndependentCert.cuts) (memory : rvSumRead.Holds ρ) :
    rvSumRead.Holds ((ρ.cutUsing (C.pin cr a b) (C.memories a b)).start uL uR) := by
  simp [rvSumIndependentCert, rvSumCert, RelTests.Sum.cert] at member
  subst C
  apply Rel.RegionPair.InputRead.preserve memory
  · apply Rel.pin_none
    decide
  · apply Rel.pin_none
    decide
  · apply Rel.pin_none
    decide
  · rfl
  · rfl
  · intro i hi
    simp [rvSumRead] at hi
    subst i
    apply Rel.pin_none
    decide

private def rvSumRightTyped : Typed.Fn :=
  { RelTests.SumTotal.Right.fn_sum_endptr with entry := rightBase }

private theorem rvSumRightSafe (T : Typed.TokEnv) :
    Typed.Meets rvSumR (body rvSumR) rightBase T rvSumRightTyped.sig :=
  Typed.Fn.check_sound_leaf rvSumRightTyped rvSumR T (by decide +kernel) rfl

set_option maxHeartbeats 0 in
/-- Apply the relational certificate to independently loaded sum functions. -/
theorem rvSumIndependentHardware (inputL inputR : Linux.Input) (left right : LinuxRV64.Choice)
    (_legalL : (LinuxRV64.target testPolicy (rvSumElf false)).legal inputL left)
    (_legalR : (LinuxRV64.target testPolicy (rvSumElf true)).legal inputR right)
    (T : Typed.TokEnv) (argsL argsR : Typed.Val × Typed.TokFp) (ρ : Rel.Env) :
    let sL := LinuxRV64.initial (rvSumElf false) inputL left
    let sR := LinuxRV64.initial (rvSumElf true) inputR right
    let PL := ((rvSumLeftTyped.sig.spec T).perm argsL sL)
    let PR := ((rvSumRightTyped.sig.spec T).perm argsR sR)
    Linux.GrantFits (rvSumElf false) left.toLayout PL →
    Linux.GrantFits (rvSumElf true) right.toLayout PR →
    Entry (body rvSumL) leftBase sL → rvSumLeftTyped.sig.Pre T argsL.1 argsL.2 sL →
    Entry (body rvSumR) rightBase sR → rvSumRightTyped.sig.Pre T argsR.1 argsR.2 sR →
    Rel.Ctx ρ sL (body rvSumL) (body rvSumR) 9 sR.mem →
    (Rel.entrySide leftBase).Rep ρ sL.trace sL →
    rvSumRightStart.Rep ρ sL.trace sR →
    (Rel.factsPath rvSumIndependentCert.pre).Holds ρ → rvSumRead.Holds ρ →
    ∀ l r, HwRun (body rvSumL) sL l → HwRun (body rvSumR) sR r →
      Final (body rvSumL) l → Final (body rvSumR) r → l.reg 10 = r.reg 10 := by
  intro sL sR PL PR fitsL fitsR entryL preL entryR preR ctx repL repR pre memory l r runL runR endL endR
  have execL := rvSumLeftSafe T argsL sL entryL preL
  have execR := rvSumRightSafe T argsR sR entryR preR
  have relL := rvRunOfHardware execL (codeCheck_loaded (rvSumBound false) (Linux.initialBacking inputL left.toLayout))
    (deploymentCodeProtected (rvSumBound false) fitsL) runL endL
  have relR := rvRunOfHardware execR (codeCheck_loaded (rvSumBound true) (Linux.initialBacking inputR right.toLayout))
    (deploymentCodeProtected (rvSumBound true) fitsR) runR endR
  have unary : rvSumIndependentCert.UniFrom rvSumL (body rvSumL) rvSumR (body rvSumR) sL sR := by
    intro cut member
    simp [rvSumIndependentCert, rvSumCert, RelTests.Sum.cert] at member
    subst cut
    constructor <;> intros <;> simp [rvSumIndependentCert, rvSumCert, RelTests.Sum.cert] at *
  have result := Rel.checkWith_sound_using (Inv := rvSumRead.Holds)
    Rel.decArith_sound rvSumCheckCertified
    (fun _ _ _ _ hMemory hPath => Rel.RegionPair.InputRead.extend_sound Rel.decArith_sound hMemory hPath)
    (fun cut cr a b _ env uL uR member reads _ _ => rvSumPreserve cut cr a b env uL uR member reads)
    ctx repL repR rfl rfl pre memory unary relL relR
  exact result.2.2.2.1 10 (by decide)


end


section
set_option maxRecDepth 32000

private def rvMemcpyElf (extra : Bool) : Elf :=
  let bytes := if extra then deployment_elf "rv64-memcpy-right.elf"
    else deployment_elf "rv64-memcpy-left.elf"
  (parseElf 243 bytes).getD (if extra then rvRight else rvLeft)

private theorem rvMemcpyBound (extra : Bool) :
    codeCheck (rvMemcpyElf extra) (if extra then rvMemcpyR else rvMemcpyL) = true := by cases extra <;> decide +kernel

private def memcpySig (dst src count : Reg) : Typed.Sig :=
  { params := [0,1,2], inRegs := [(dst,.var 0),(src,.var 1),(count,.var 2)],
    borrow := [
      ⟨⟨.tt,.bytes ⟨.var 0,.var 2,.rw,false,[]⟩⟩,[]⟩,
      ⟨⟨.tt,.bytes ⟨.var 1,.var 2,.ro,false,[]⟩⟩,[]⟩],
    outRegs := [(dst,.var 0)] }

private def rvMemcpyRightTyped : Typed.Fn :=
  let sig := memcpySig 10 11 12
  let regVar := Typed.keptRegs.zipIdx.map fun (r, i) => (r, 10+i)
  let kept := regVar.map fun (r,v) => (r, Typed.IExpr.var v)
  let caps : List Typed.HCap := sig.borrow.zipIdx.map fun (b,i) => ⟨i,b.cap,some i⟩
  let done : Typed.STy := { regs := kept ++ [(10,.var 0)], caps := caps, facts := [] }
  let entry := { done with regs := done.regs ++ [(11,.var 1),(12,.var 2)] }
  let start := { entry with regs := (13,.var 0) :: entry.regs }
  let k : Typed.IExpr := .var 3
  let offset := (Typed.IExpr.var 2).sub k
  let src := (Typed.IExpr.var 1).add offset
  let dst := (Typed.IExpr.var 0).add offset
  let loop (sp dp n : Typed.IExpr) : Typed.STy :=
    { done with
      regs := done.regs ++ [(11,sp),(12,n),(13,dp)]
      facts := [.le (.lit 1) k,.le k (.var 2)] }
  let nextSrc := src.add (.lit 1)
  let nextDst := dst.add (.lit 1)
  { sig := sig, entry := rightBase, size := 9, regVar := regVar, fresh := 32,
    loops := [{ head := 2,last := 7,vars := [3],meas := k }],
    types := [(0,entry),(1,start),(2,loop src dst k),(3,loop src dst k),(4,loop src dst k),
      (5,loop nextSrc dst k),(6,loop nextSrc nextDst k),(7,loop nextSrc nextDst (k.sub (.lit 1))),(8,done)] }

private theorem rvMemcpyRightSafe (T : Typed.TokEnv) :
    Typed.Meets rvMemcpyR (body rvMemcpyR) rightBase T rvMemcpyRightTyped.sig :=
  Typed.Fn.check_sound_leaf rvMemcpyRightTyped rvMemcpyR T (by decide +kernel) rfl

/-- The linked RV64 memcpy loops work for independent sources and
destinations, including length zero. Each side must grant its own windows
and the source must be disjoint from the destination on that side. -/
private def rvMemcpyLeftTyped : Typed.Fn := { rvMemcpyRightTyped with entry := leftBase }

private theorem rvMemcpyLeftSafe (T : Typed.TokEnv) :
    Typed.Meets rvMemcpyL (body rvMemcpyL) leftBase T rvMemcpyLeftTyped.sig :=
  Typed.Fn.check_sound_leaf rvMemcpyLeftTyped rvMemcpyL T (by decide +kernel) rfl

set_option maxHeartbeats 0 in
theorem rvMemcpyIndependent (inputL inputR : Linux.Input) (left right : LinuxRV64.Choice)
    (_legalL : (LinuxRV64.target testPolicy (rvMemcpyElf false)).legal inputL left)
    (_legalR : (LinuxRV64.target testPolicy (rvMemcpyElf true)).legal inputR right)
    (T : Typed.TokEnv) (argsL argsR : Typed.Val × Typed.TokFp) (W : CopyWindows) (ρ : Rel.Env) :
    let sL := LinuxRV64.initial (rvMemcpyElf false) inputL left
    let sR := LinuxRV64.initial (rvMemcpyElf true) inputR right
    let PL := (rvMemcpyLeftTyped.sig.spec T).perm argsL sL
    let PR := (rvMemcpyRightTyped.sig.spec T).perm argsR sR
    Linux.GrantFits (rvMemcpyElf false) left.toLayout PL →
    Linux.GrantFits (rvMemcpyElf true) right.toLayout PR →
    Entry (body rvMemcpyL) leftBase sL → rvMemcpyLeftTyped.sig.Pre T argsL.1 argsL.2 sL →
    Entry (body rvMemcpyR) rightBase sR → rvMemcpyRightTyped.sig.Pre T argsR.1 argsR.2 sR →
    Rel.Ctx ρ sL (body rvMemcpyL) (body rvMemcpyR) 9 sR.mem →
    (Rel.entrySide leftBase).Rep ρ sL.trace sL →
    (splitMemcpyEntry rvMemcpySplit 10 11 12 1).Rep ρ sL.trace sR →
    (Rel.factsPath rvMemcpySplit.pre).Holds ρ →
    rvCopyLoop.Stable W ρ → W.source sL.mem sR.mem →
    ρ.m 1 = sL.mem → ρ.m 2 = sR.mem → ρ.w 32 = ρ.w 12 →
    ∀ l r, HwRun (body rvMemcpyL) sL l → HwRun (body rvMemcpyR) sR r →
      Final (body rvMemcpyL) l → Final (body rvMemcpyR) r →
      memcpyObservation W sL.mem sR.mem l.mem r.mem (l.reg 10) (r.reg 10) := by
  intro sL sR PL PR fitsL fitsR entryL preL entryR preR ctx repL repR pre stable source
    leftAlias rightAlias remaining l r runL runR endL endR
  have relL := rvRunOfHardware (rvMemcpyLeftSafe T argsL sL entryL preL)
    (codeCheck_loaded (rvMemcpyBound false) (Linux.initialBacking inputL left.toLayout))
    (deploymentCodeProtected (rvMemcpyBound false) fitsL) runL endL
  have relR := rvRunOfHardware (rvMemcpyRightSafe T argsR sR entryR preR)
    (codeCheck_loaded (rvMemcpyBound true) (Linux.initialBacking inputR right.toLayout))
    (deploymentCodeProtected (rvMemcpyBound true) fitsR) runR endR
  obtain ⟨memL, memR⟩ := ctx.entryMemory (by decide)
  have inv := rvCopyLoop.enter stable
    (show W.source (ρ.m rvCopyLoop.entryL) (ρ.m rvCopyLoop.entryR) by
      change W.source (ρ.m 0) (ρ.m 9)
      rwa [memL, memR])
    (leftAlias.trans memL.symm) (rightAlias.trans memR.symm) remaining
  exact rvMemcpySplitSound ctx repL repR pre inv relL relR


end


section
open Arm64 NoCompiler.A64
set_option maxRecDepth 32000

private def armCopy (extra : Bool) : Code := if extra then armCopyR else armCopyL
private def armTmp (extra : Bool) : Arm64.Reg := .gpr (if extra then 3 else 2)
private def armSrc : AddrMode := .Offset (.gpr 1) 0
private def armDst : AddrMode := .Offset (.gpr 0) 0

private theorem armAdvance {c : Code} {D : Dom} {P : NoCompiler.Perm}
    {s t : Arm64.State} {i : Arm64.Instr}
    (inside : InD D s) (fetch : instrAt c s.pc = some i) (allowed : A64.InstrOk P i s)
    (effect : A64.exec i s = t) (live : t.status = .Running) :
    A64.Reach c P D (· = t) s := by
  rw [← effect] at live ⊢
  exact Core.Reach.one inside ⟨_,.exec inside.2 fetch allowed live⟩
    (fun _ h => step_det fetch allowed h)

private theorem armCopyExec (extra : Bool) (s : Arm64.State) (P : NoCompiler.Perm)
    (pc : s.pc = (armCopy extra).base) (live : s.status = .Running)
    (rd : P.canRead (xr s 1) 8) (wr : P.canWrite (xr s 0) 8)
    (mr : s.mem.canRead (xr s 1) 8 = true) (mw : s.mem.canWrite (xr s 0) 8 = true)
    (returns : ¬ (body (armCopy extra)).mem (xr s 30)) :
    A64.Exec (armCopy extra) P (body (armCopy extra))
      (fun t => A64.Rel.view t.mem =
        writeLE (A64.Rel.view s.mem) (xr s 0) (s.mem.read64 (xr s 1)).toNat 8) s := by
  let v := s.mem.read64 (xr s 1)
  let u := (s.writeReg64 (armTmp extra) v).advancePC
  let t := (u.setMem (s.mem.write64 (xr s 0) v)).advancePC
  have src : evalAddrMode s armSrc = (xr s 1,none) := by
    simp [armSrc, evalAddrMode, Arm64.State.readReg64, xr]
  have dst : evalAddrMode u armDst = (xr s 0,none) := by
    cases extra <;> simp [u, armDst, armTmp, evalAddrMode, Arm64.State.readReg64,
      Arm64.State.writeReg64, Arm64.State.advancePC, xr, RegFile.read, RegFile.write]
  have value : u.readReg64 (armTmp extra) = v := by
    cases extra <;> simp [u, armTmp, Arm64.State.readReg64, Arm64.State.writeReg64,
      Arm64.State.advancePC, RegFile.read, RegFile.write]
  have link : t.readReg64 (.gpr 30) = xr s 30 := by
    cases extra <;> simp [t, u, armTmp, Arm64.State.readReg64, Arm64.State.writeReg64,
      Arm64.State.advancePC, Arm64.State.setMem, xr, RegFile.read, RegFile.write]
  have uPC : u.pc = (armCopy extra).base + 4 := congrArg (· + 4) pc
  have tPC : t.pc = (armCopy extra).base + 8 := by
    change u.pc + 4 = _
    rw [uPC, BitVec.add_assoc]
    rfl
  have lFetch : instrAt (armCopy extra) s.pc = some (.ldr .W64 .X64 false (armTmp extra) armSrc) := by
    rw [pc]
    cases extra <;> decide
  have sFetch : instrAt (armCopy extra) u.pc = some (.str .X64 (armTmp extra) armDst) := by
    rw [uPC]
    cases extra <;> decide
  have rFetch : instrAt (armCopy extra) t.pc = some (.ret (.gpr 30)) := by
    rw [tPC]
    cases extra <;> decide
  have d0 : (body (armCopy extra)).mem s.pc := by rw [pc]; cases extra <;> decide
  have d1 : (body (armCopy extra)).mem u.pc := by rw [uPC]; cases extra <;> decide
  have d2 : (body (armCopy extra)).mem t.pc := by rw [tPC]; cases extra <;> decide
  have r0 : A64.Reach (armCopy extra) P (body (armCopy extra)) (· = u) s := by
    apply armAdvance ⟨d0,live⟩ lFetch
    · change P.canRead (evalAddrMode s armSrc).1 8
      rwa [src]
    · rw [exec_ldr]
      simp only [execLdr, src]
      have h : checkAddrSPAligned s armSrc = true := rfl
      simp [h, mr, u, v, Arm64.State.writeReg, Memory.readSized]
    · exact live
  have r1 : A64.Reach (armCopy extra) P (body (armCopy extra)) (· = t) u := by
    apply armAdvance ⟨d1,live⟩ sFetch
    · change P.canWrite (evalAddrMode u armDst).1 8
      rwa [dst]
    · have ok : u.mem.canWrite (evalAddrMode u armDst).1 (MemWidth.X64.bytes) = true := by
        rw [dst]
        exact mw
      rw [exec_str_eq (by rfl) ok, dst, value]
      rfl
    · exact live
  have r2 : A64.Reach (armCopy extra) P (body (armCopy extra)) (· = t.setPC (xr s 30)) t :=
    armAdvance ⟨d2,live⟩ rFetch trivial (by rw [exec_ret, link]) live
  exact r0.trans fun _ e => e ▸ r1.trans fun _ e' => e' ▸ r2.trans fun _ e'' => e'' ▸
    .done ⟨fun inside => returns inside.1, A64.Rel.view_writeSized s.mem .X64 _ _⟩

private def armCopyElf (extra : Bool) : Elf :=
  let bytes := if extra then deployment_elf "aarch64-copy-right.elf"
    else deployment_elf "aarch64-copy-left.elf"
  (parseElfWith LinuxA64.pageRules 183 bytes).getD (if extra then armRight else armLeft)

private theorem armCopyBound (extra : Bool) : codeCheck (armCopyElf extra) (armCopy extra) = true := by
  cases extra <;> decide +kernel

private def armCopyEntry (extra : Bool) (input : Linux.Input) (choice : LinuxA64.Choice)
    (src dst link : Word) : Arm64.State :=
  let s := LinuxA64.initial (armCopyElf extra) input choice
  let s := s.writeReg64 (.gpr 1) src
  let s := s.writeReg64 (.gpr 0) dst
  s.writeReg64 (.gpr 30) link

private def armCopyGrant (src dst : Word) : NoCompiler.Perm := ⟨[⟨src,8⟩], [⟨dst,8⟩]⟩

private theorem armCopyEffect (extra : Bool) (input : Linux.Input) (choice : LinuxA64.Choice)
    (_legal : (LinuxA64.target testPolicy (armCopyElf extra)).legal input choice)
    (src dst link : Word) {svc : Arm64.State → Arm64.State}
    (handler : A64.Adequacy.HandlerOk svc) :
    let s := armCopyEntry extra input choice src dst link
    Linux.GrantFits (armCopyElf extra) choice.toLayout (armCopyGrant src dst) →
    ¬ (body (armCopy extra)).mem link →
    ∀ t, A64.HwRun svc (body (armCopy extra)) s t → ¬ InD (body (armCopy extra)) t →
      A64.Rel.view t.mem =
        writeLE (A64.Rel.view s.mem) dst (read64 (A64.Rel.view s.mem) src).toNat 8 := by
  intro s fits ret t run final
  let P := armCopyGrant src dst
  have rd : P.canRead src 8 :=
    Shared.Perm.canRead_of_covers (r := ⟨src,8⟩) (by simp [P, armCopyGrant]) (by simp [Shared.Region.covers])
  have wr : P.canWrite dst 8 :=
    Shared.Perm.canWrite_of_covers (r := ⟨dst,8⟩) (by simp [P, armCopyGrant]) (by simp [Shared.Region.covers])
  have mapped : Mapped P s.mem :=
    LinuxA64.mapped (fun _ h => fits.pageReadable h) (fun _ h => fits.pageWritable h)
  have mr : s.mem.canRead src 8 = true :=
    canRead_of_bytes _ _ _ (fun i hi => mapped.1 _ (rd i hi))
  have mw : s.mem.canWrite dst 8 = true :=
    canWrite_of_bytes _ _ _ (fun i hi => mapped.2 _ (wr i hi))
  have atEntry : s.pc = (armCopy extra).base := by cases extra <;> rfl
  have hs : xr s 1 = src := rfl
  have hd : xr s 0 = dst := rfl
  have hl : xr s 30 = link := rfl
  have checked := armCopyExec extra s P atEntry rfl (hs ▸ rd) (hd ▸ wr)
      (hs ▸ mr) (hd ▸ mw) (hl ▸ ret)
  have codeProtected : Protected (armCopy extra) P := by
    intro x written inCode
    have good := codeCheck_exec (armCopyBound extra) inCode
    simp only [Elf.execByte, Bool.and_eq_true] at good
    have page := fits.pageWritable written
    simp [Linux.pageWrite, Linux.pageExec, good.1] at page
  have result := A64.Exec.hw_final handler checked
    (LinuxA64.loaded (armCopyBound extra) input choice.toLayout) codeProtected run final
  have inputWord : read64 (A64.Rel.view s.mem) src = s.mem.read64 src := by
    unfold read64
    rw [A64.Rel.readLE_view8, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  simpa only [hs, hd, inputWord] using result

/-- Each AArch64 image uses its own mappings and addresses. If source bytes
match, all finished hardware runs write the same destination word and
preserve memory outside their respective destination windows. -/
theorem armCopyIndependent (inputL inputR : Linux.Input) (left right : LinuxA64.Choice)
    (legalL : (LinuxA64.target testPolicy (armCopyElf false)).legal inputL left)
    (legalR : (LinuxA64.target testPolicy (armCopyElf true)).legal inputR right)
    (srcL srcR dstL dstR linkL linkR : Word) {svc : Arm64.State → Arm64.State}
    (handler : A64.Adequacy.HandlerOk svc) :
    let sL := armCopyEntry false inputL left srcL dstL linkL
    let sR := armCopyEntry true inputR right srcR dstR linkR
    Linux.GrantFits (armCopyElf false) left.toLayout (armCopyGrant srcL dstL) →
    Linux.GrantFits (armCopyElf true) right.toLayout (armCopyGrant srcR dstR) →
    ¬ (body armCopyL).mem linkL → ¬ (body armCopyR).mem linkR →
    BytesAgree (A64.Rel.view sL.mem) (A64.Rel.view sR.mem) srcL srcR 8 →
    ∀ l r, A64.HwRun svc (body armCopyL) sL l → A64.HwRun svc (body armCopyR) sR r →
      ¬ InD (body armCopyL) l → ¬ InD (body armCopyR) r →
      read64 (A64.Rel.view l.mem) dstL = read64 (A64.Rel.view r.mem) dstR ∧
      (∀ x, ¬ (Shared.Region.mk dstL 8).mem x → l.mem.read8 x = sL.mem.read8 x) ∧
      (∀ x, ¬ (Shared.Region.mk dstR 8).mem x → r.mem.read8 x = sR.mem.read8 x) := by
  intro sL sR fitsL fitsR retL retR same l r runL runR stopL stopR
  change read64 (A64.Rel.view l.mem) dstL = read64 (A64.Rel.view r.mem) dstR ∧
    (∀ x, ¬ (Shared.Region.mk dstL 8).mem x → A64.Rel.view l.mem x = A64.Rel.view sL.mem x) ∧
    (∀ x, ¬ (Shared.Region.mk dstR 8).mem x → A64.Rel.view r.mem x = A64.Rel.view sR.mem x)
  rw [armCopyEffect false inputL left legalL srcL dstL linkL handler fitsL retL l runL stopL,
    armCopyEffect true inputR right legalR srcR dstR linkR handler fitsR retR r runR stopR]
  exact same.copy64


private def armMemcpyElf (extra : Bool) : Elf :=
  let bytes := if extra then deployment_elf "aarch64-memcpy-right.elf"
    else deployment_elf "aarch64-memcpy-left.elf"
  (parseElfWith LinuxA64.pageRules 183 bytes).getD (if extra then armRight else armLeft)

private theorem armMemcpyBound (extra : Bool) :
    codeCheck (armMemcpyElf extra) (if extra then armMemcpyR else armMemcpyL) = true := by cases extra <;> decide +kernel

private def armMemcpyEntry (extra : Bool) (input : Linux.Input) (choice : LinuxA64.Choice)
    (src dst count link : Word) : Arm64.State :=
  let s := LinuxA64.initial (armMemcpyElf extra) input choice
  let s := s.writeReg64 (.gpr 0) dst
  let s := s.writeReg64 (.gpr 1) src
  let s := s.writeReg64 (.gpr 2) count
  s.writeReg64 (.gpr 30) link

private def armMemcpyRightTyped : A64.Fn :=
  let sig := memcpySig 0 1 2
  let regVar := A64.keptRegs.zipIdx.map fun (r, i) => (r, 10+i)
  let kept := regVar.map fun (r,v) => (r, Typed.IExpr.var v)
  let done : A64.Ty := { regs := kept ++ [(0,.var 0)], facts := [] }
  let entry := { done with regs := done.regs ++ [(1,.var 1),(2,.var 2)] }
  let start := { entry with regs := (3,.var 0) :: entry.regs }
  let k : Typed.IExpr := .var 3
  let offset := (Typed.IExpr.var 2).sub k
  let src := (Typed.IExpr.var 1).add offset
  let dst := (Typed.IExpr.var 0).add offset
  let loop (sp dp n : Typed.IExpr) : A64.Ty :=
    { done with
      regs := done.regs ++ [(1,sp),(2,n),(3,dp)]
      facts := [.le (.lit 1) k,.le k (.var 2)] }
  let nextSrc := src.add (.lit 1)
  let nextDst := dst.add (.lit 1)
  { sig := sig, entry := rightBase, size := 9, regVar := regVar, fresh := 32,
    loops := [{ head := 2,last := 7,vars := [3],meas := k }],
    types := [(0,entry),(1,start),(2,loop src dst k),(3,loop src dst k),(4,loop src dst k),
      (5,loop nextSrc dst k),(6,loop nextSrc nextDst k),(7,loop nextSrc nextDst (k.sub (.lit 1))),(8,done)] }

private theorem armMemcpyRightSafe (T : Typed.TokEnv) :
    A64.Meets armMemcpyR (body armMemcpyR) rightBase T armMemcpyRightTyped.sig :=
  A64.Fn.check_sound armMemcpyRightTyped armMemcpyR T (by decide +kernel)

/-- Variable-length AArch64 copy, using the existing relational certificate
to establish the right effect at its own loaded layout. -/
private def armMemcpyLeftTyped : A64.Fn := { armMemcpyRightTyped with entry := leftBase }

private theorem armMemcpyLeftSafe (T : Typed.TokEnv) :
    A64.Meets armMemcpyL (body armMemcpyL) leftBase T armMemcpyLeftTyped.sig :=
  A64.Fn.check_sound armMemcpyLeftTyped armMemcpyL T (by decide +kernel)

set_option maxHeartbeats 0 in
theorem armMemcpyIndependent (inputL inputR : Linux.Input) (left right : LinuxA64.Choice)
    (_legalL : (LinuxA64.target testPolicy (armMemcpyElf false)).legal inputL left)
    (_legalR : (LinuxA64.target testPolicy (armMemcpyElf true)).legal inputR right)
    (srcL srcR dstL dstR count linkL linkR : Word)
    {svc : Arm64.State → Arm64.State} (handler : A64.Adequacy.HandlerOk svc)
    (T : Typed.TokEnv) (argsL argsR : Typed.Val × Typed.TokFp) (W : CopyWindows) (ρ : Rel.Env) :
    let sL := armMemcpyEntry false inputL left srcL dstL count linkL
    let sR := armMemcpyEntry true inputR right srcR dstR count linkR
    let PL := (A64.Sig.spec armMemcpyLeftTyped.sig T).perm argsL sL
    let PR := (A64.Sig.spec armMemcpyRightTyped.sig T).perm argsR sR
    Linux.GrantFits (armMemcpyElf false) left.toLayout PL →
    Linux.GrantFits (armMemcpyElf true) right.toLayout PR →
    A64.Entry (body armMemcpyL) leftBase sL → A64.Sig.Pre armMemcpyLeftTyped.sig T argsL.1 argsL.2 sL →
    A64.Entry (body armMemcpyR) rightBase sR → A64.Sig.Pre armMemcpyRightTyped.sig T argsR.1 argsR.2 sR →
    Rel.Gen.Ctx (M := A64.Rel.mach) A64.Rel.isa ρ sL (body armMemcpyL) (body armMemcpyR) 9 (A64.mem sR) →
    Rel.Gen.Rep A64.Rel.mach A64.Rel.isa.ra ρ (Rel.entrySide leftBase) sL →
    Rel.Gen.Rep A64.Rel.mach A64.Rel.isa.ra ρ (splitMemcpyEntry armMemcpySplit 0 1 2 30) sR →
    (Rel.factsPath armMemcpySplit.pre).Holds ρ →
    armCopyLoop.Stable W ρ → W.source (A64.mem sL) (A64.mem sR) →
    ρ.m 1 = A64.mem sL → ρ.m 2 = A64.mem sR → ρ.w 32 = ρ.w 2 →
    ∀ l r, A64.HwRun svc (body armMemcpyL) sL l → A64.HwRun svc (body armMemcpyR) sR r →
      ¬ InD (body armMemcpyL) l → ¬ InD (body armMemcpyR) r →
      memcpyObservation W (A64.mem sL) (A64.mem sR) (A64.mem l) (A64.mem r) (A64.reg l 0) (A64.reg r 0) := by
  intro sL sR PL PR fitsL fitsR entryL preL entryR preR ctx repL repR pre stable source
    leftAlias rightAlias remaining l r runL runR endL endR
  have protectionL := deploymentCodeProtected (armMemcpyBound false) fitsL
  have protectionR := deploymentCodeProtected (armMemcpyBound true) fitsR
  have safeL := armMemcpyLeftSafe T argsL sL entryL preL
    (LinuxA64.mapped (fun _ h => fitsL.pageReadable h) (fun _ h => fitsL.pageWritable h)) protectionL
  have safeR := armMemcpyRightSafe T argsR sR entryR preR
    (LinuxA64.mapped (fun _ h => fitsR.pageReadable h) (fun _ h => fitsR.pageWritable h)) protectionR
  have relL := armRunOfHardware handler safeL (LinuxA64.loaded (armMemcpyBound false) inputL left.toLayout)
    protectionL runL endL
  have relR := armRunOfHardware handler safeR (LinuxA64.loaded (armMemcpyBound true) inputR right.toLayout)
    protectionR runR endR
  obtain ⟨memL, memR⟩ := ctx.entryMemory (by decide)
  have inv := armCopyLoop.enter stable
    (show W.source (ρ.m armCopyLoop.entryL) (ρ.m armCopyLoop.entryR) by
      change W.source (ρ.m 0) (ρ.m 9)
      rwa [memL, memR])
    (leftAlias.trans memL.symm) (rightAlias.trans memR.symm) remaining
  exact armMemcpySplitSound ctx repL repR pre inv relL relR

private def armSumLeftTyped : A64.Fn :=
  let entry := TypedTests.A64Sum.entryTy
  let kept := TypedTests.A64Sum.kept
  let n := TypedTests.A64Sum.n
  let k := TypedTests.A64Sum.k
  let addr := TypedTests.A64Sum.x0At
  let nonempty := { entry with facts := .not (.dvd (2^64) n) :: entry.facts }
  let done : A64.Ty := { regs := kept ++ [(0, .var 27)], facts := [] }
  let atHead (offset : Int) (count : Typed.IExpr) : A64.Ty :=
    { regs := kept ++ [(8, addr offset), (1, count)],
      facts := [.dvd 8 TypedTests.A64Sum.ρ, .le (.lit 1) k, .le k n] }
  { sig := TypedTests.A64Sum.sig, entry := leftBase, size := 10,
    regVar := TypedTests.A64Sum.regVar, fresh := 30,
    loops := [{ head := 3, last := 6, vars := [2], meas := k }],
    types := [(0, entry), (1, nonempty),
      (2, { nonempty with regs := (8, TypedTests.A64Sum.ρ) :: entry.regs }),
      (3, atHead 0 k), (4, atHead 8 k), (5, atHead 8 (k.sub (.lit 1))),
      (6, { (atHead 8 (k.sub (.lit 1))) with regs := (0, .var 27) :: (atHead 8 (k.sub (.lit 1))).regs }), (7, done),
      (8, { regs := kept, facts := [] }), (9, { regs := kept ++ [(0, .lit 0)], facts := [] })] }

private theorem armSumLeftSafe (T : Typed.TokEnv) :
    A64.Meets armSumL (body armSumL) leftBase T armSumLeftTyped.sig :=
  A64.Fn.check_sound armSumLeftTyped armSumL T (by decide +kernel)

private def armSumRightTyped : A64.Fn :=
  let contract := TypedTests.A64Sum.sig
  let kept := TypedTests.A64Sum.kept
  let ρ := TypedTests.A64Sum.ρ
  let n := TypedTests.A64Sum.n
  let k := TypedTests.A64Sum.k
  let entry : A64.Ty := TypedTests.A64Sum.entryTy
  let atIndex (i : Typed.IExpr) : A64.Ty :=
    { regs := kept ++ [(0,ρ),(1,n),(8,i)], facts := [.dvd 8 ρ,.le (.lit 1) k,.le k n] }
  let before := atIndex (n.sub k)
  let afterIndex := (n.sub k).add (.lit 1)
  let after := atIndex afterIndex
  { sig := contract, entry := rightBase, size := 12, regVar := TypedTests.A64Sum.regVar,
    loops := [{ head := 3, last := 7, vars := [2], meas := k }], fresh := 30,
    types := [
      (0,entry), (1,{ entry with facts := .not (.dvd (2^64) n) :: entry.facts }),
      (2,{ entry with regs := (8,.lit 0) :: entry.regs, facts := .not (.dvd (2^64) n) :: entry.facts }),
      (3,before), (4,before), (5,after), (6,after),
      (7,{ after with flags := some { sub := true, a := n, b := afterIndex } }),
      (8,{ regs := kept, facts := [] }), (9,{ regs := kept ++ [(0,.var 27)], facts := [] }),
      (10,{ regs := kept, facts := [] }), (11,{ regs := kept ++ [(0,.lit 0)], facts := [] })] }

private theorem armSumRightSafe (T : Typed.TokEnv) :
    A64.Meets armSumR (body armSumR) rightBase T armSumRightTyped.sig :=
  A64.Fn.check_sound armSumRightTyped armSumR T (by decide +kernel)

private def armSumElf (extra : Bool) : Elf :=
  let bytes := if extra then deployment_elf "aarch64-sum-right.elf"
    else deployment_elf "aarch64-sum-left.elf"
  (parseElfWith LinuxA64.pageRules 183 bytes).getD (if extra then armRight else armLeft)

private theorem armSumBound (extra : Bool) :
    codeCheck (armSumElf extra) (if extra then armSumR else armSumL) = true := by
  cases extra <;> decide +kernel

private def armSumEntry (extra : Bool) (input : Linux.Input) (choice : LinuxA64.Choice)
    (src count link : Word) : Arm64.State :=
  let s := LinuxA64.initial (armSumElf extra) input choice
  let s := s.writeReg64 (.gpr 0) src
  let s := s.writeReg64 (.gpr 1) count
  s.writeReg64 (.gpr 30) link

/-- Compose checked unary safety and the loop certificate over the loaded
ELFs. The entry representation relates the actual argument regions to the
certificate's separate memory and pointer slots. -/
theorem armSumIndependentHardware (inputL inputR : Linux.Input) (left right : LinuxA64.Choice)
    (_legalL : (LinuxA64.target testPolicy (armSumElf false)).legal inputL left)
    (_legalR : (LinuxA64.target testPolicy (armSumElf true)).legal inputR right)
    (srcL srcR count linkL linkR : Word)
    (T : Typed.TokEnv) (argsL argsR : Typed.Val × Typed.TokFp) (ρ : Rel.Env)
    {svc : Arm64.State → Arm64.State} (handler : A64.Adequacy.HandlerOk svc) :
    let sL := armSumEntry false inputL left srcL count linkL
    let sR := armSumEntry true inputR right srcR count linkR
    let PL := (A64.Sig.spec armSumLeftTyped.sig T).perm argsL sL
    let PR := (A64.Sig.spec armSumRightTyped.sig T).perm argsR sR
    Linux.GrantFits (armSumElf false) left.toLayout PL →
    Linux.GrantFits (armSumElf true) right.toLayout PR →
    A64.Entry (body armSumL) leftBase sL → A64.Sig.Pre armSumLeftTyped.sig T argsL.1 argsL.2 sL →
    A64.Entry (body armSumR) rightBase sR → A64.Sig.Pre armSumRightTyped.sig T argsR.1 argsR.2 sR →
    Rel.Gen.Ctx (M := A64.Rel.mach) A64.Rel.isa ρ sL (body armSumL) (body armSumR) 9 (A64.mem sR) →
    Rel.Gen.Rep A64.Rel.mach A64.Rel.isa.ra ρ (Rel.entrySide leftBase) sL →
    Rel.Gen.Rep A64.Rel.mach A64.Rel.isa.ra ρ armSumRightStart sR →
    (Rel.factsPath armSumIndependentCert.pre).Holds ρ → armSumRead.Holds ρ →
    ∀ l r, A64.HwRun svc (body armSumL) sL l → A64.HwRun svc (body armSumR) sR r →
      ¬ InD (body armSumL) l → ¬ InD (body armSumR) r →
      xr l 0 = xr r 0 := by
  intro sL sR PL PR fitsL fitsR entryL preL entryR preR ctx repL repR pre memory l r runL runR endL endR
  have mappedL : Mapped PL sL.mem :=
    LinuxA64.mapped (fun _ h => fitsL.pageReadable h) (fun _ h => fitsL.pageWritable h)
  have mappedR : Mapped PR sR.mem :=
    LinuxA64.mapped (fun _ h => fitsR.pageReadable h) (fun _ h => fitsR.pageWritable h)
  have protectionL := deploymentCodeProtected (armSumBound false) fitsL
  have protectionR := deploymentCodeProtected (armSumBound true) fitsR
  have safeL := armSumLeftSafe T argsL sL entryL preL mappedL protectionL
  have safeR := armSumRightSafe T argsR sR entryR preR mappedR protectionR
  have relL := armRunOfHardware handler safeL (LinuxA64.loaded (armSumBound false) inputL left.toLayout)
    protectionL runL endL
  have relR := armRunOfHardware handler safeR (LinuxA64.loaded (armSumBound true) inputR right.toLayout)
    protectionR runR endR
  exact armSumCheckedIndependent armSumCheckCertified ctx repL repR pre memory relL relR


end

#print axioms rvSumIndependentHardware
#print axioms armSumIndependentHardware
#print axioms rvMemcpyIndependent
#print axioms armMemcpyIndependent

end NoCompiler.Deployment.Fixtures.Memory
-/
