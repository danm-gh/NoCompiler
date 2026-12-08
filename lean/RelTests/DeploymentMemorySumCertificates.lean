import RelTests.DeploymentFixtures
import NoCompiler.Deployment.Certificate
import RelTests.Sum
import RelTests.SumTotal
import RelTests.A64Basic
import TypedTests.A64Sum
import NoCompiler.ISA.AArch64.Typed.Checker.Soundness.Store
import NoCompiler.ISA.AArch64.Typed.Checker.Soundness.Call

namespace NoCompiler.Deployment.Fixtures.Memory

def leftBase : Word := 0x100078
def rightBase : Word := 0x180078

theorem deploymentCodeProtected {elf : Elf} {layout : Linux.Layout} {c : Code}
    {P : NoCompiler.Perm} (bound : codeCheck elf c = true) (fits : Linux.GrantFits elf layout P) :
    Protected c P := by
  intro x wr inCode
  have good := codeCheck_exec bound inCode
  simp only [Elf.execByte, Bool.and_eq_true] at good
  have page := fits.pageWritable wr
  simp [Linux.pageWrite, Linux.pageExec, good.1] at page

def rvSumL : Code := { RelTests.Sum.sumL with base := leftBase }
def rvSumR : Code := { RelTests.Sum.sumR with base := rightBase }
def armSumL : Code := ⟨leftBase, #[0xb4000101,0x91000008,0xd2800000,0xf8408509,0xd1000421,0x8b000120,0xb5ffffa1,0xd65f03c0,0xd2800000,0xd65f03c0]⟩
def armSumR : Code := ⟨rightBase, RelTests.A64Basic.code.words.extract 10 22⟩
def rvCopyL : Code := ⟨leftBase, #[0x0005b603,0x00c53023,0x00008067]⟩
def rvCopyR : Code := ⟨rightBase, #[0x0005b683,0x00d53023,0x00008067]⟩
def armCopyL : Code := ⟨leftBase, #[0xf9400022,0xf9000002,0xd65f03c0]⟩
def armCopyR : Code := ⟨rightBase, #[0xf9400023,0xf9000003,0xd65f03c0]⟩

def body (c : Code) : Dom := [(c.base,4*c.words.size)]

def rvSumCert : Rel.Cert :=
  { RelTests.Sum.cert with cuts := RelTests.Sum.cert.cuts.map fun cut =>
      { cut with pcL := leftBase + 8, pcR := rightBase + 12 } }

def armSumCert : Rel.Cert :=
  { RelTests.A64Basic.X with cuts := RelTests.A64Basic.X.cuts.map fun cut =>
      { cut with pcL := leftBase + 12, pcR := rightBase + 12 } }

end NoCompiler.Deployment.Fixtures.Memory
