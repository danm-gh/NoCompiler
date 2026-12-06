import RelTests.DeploymentMemoryRefutations
import RelTests.DeploymentMemorySumCertificates

namespace NoCompiler.Deployment.Fixtures.Memory

def rvSumIndependentCert : Rel.Cert :=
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

def rvSumRead : Rel.RegionPair.InputRead :=
  { memL := 0, memR := 9, baseL := 10, baseR := 45, limit := 46, op := .ld, count := some 11 }

def rvSumRightStart : Rel.Side :=
  let start := rvSumIndependentCert.rightEntry rightBase
  { start with regs := fun r =>
      if r = 10 then .var 45 else if r = 1 || r = 11 || 32 ≤ r then start.regs r else .var (64 + r) }

private def rvSumExtend (left right : Rel.Side) (p : Rel.Path) : Rel.Path :=
  rvSumRead.extend rvSumDec left right [10,12] [10,12] p

private def rvSumCheckIndependent : Bool :=
  Rel.Gen.checkWithUsing Rel.Lowered.isa rvSumDec rvSumExtend [] rvSumL (body rvSumL) rvSumR (body rvSumR)
    rvSumIndependentCert (Rel.entrySide leftBase) rvSumRightStart

set_option maxHeartbeats 0 in
theorem rvSumCheckCertified : rvSumCheckIndependent = true := by decide +kernel

end NoCompiler.Deployment.Fixtures.Memory
