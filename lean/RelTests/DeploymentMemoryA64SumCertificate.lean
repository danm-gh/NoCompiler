import RelTests.DeploymentMemoryRefutations
import RelTests.DeploymentMemorySumCertificates

namespace NoCompiler.Deployment.Fixtures.Memory

def armSumIndependentCert : Rel.Cert :=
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

def armSumRead : Rel.RegionPair.InputRead :=
  { memL := 0, memR := 9, baseL := 0, baseR := 45, limit := 46, op := .ld, count := some 1 }

def armSumRightStart : Rel.Side :=
  let start := armSumIndependentCert.rightEntry rightBase
  { start with regs := fun r =>
      if r = 0 then .var 45 else if r = 30 || r = 1 || 32 ≤ r then start.regs r else .var (64 + r) }

private def armSumExtend (left right : Rel.Side) (p : Rel.Path) : Rel.Path :=
  armSumRead.extend armSumDec left right [0] [0,9] p

private def armSumCheckIndependent : Bool :=
  Rel.Gen.checkWithUsing A64.Rel.isa armSumDec armSumExtend []
    armSumL (body armSumL) armSumR (body armSumR) armSumIndependentCert
    (Rel.entrySide leftBase) armSumRightStart

set_option maxHeartbeats 0 in
theorem armSumCheckCertified : armSumCheckIndependent = true := by decide +kernel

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

theorem armSumCheckedIndependent {ρ : Rel.Env} {s t l r : Arm64.State}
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
    (Inv := armSumRead.Holds) A64.Rel.sym_sound armSumDecSound checked
    (fun _ _ _ _ hMemory hPath => Rel.RegionPair.InputRead.extend_sound armSumDecSound hMemory hPath)
    (fun cut cr a b _ env uL uR member reads _ _ => armSumPreserve cut cr a b env uL uR member reads)
    ctx left right rfl rfl pre memory runL runR
  exact result.2.2.2.1 0 (by decide)

end NoCompiler.Deployment.Fixtures.Memory
