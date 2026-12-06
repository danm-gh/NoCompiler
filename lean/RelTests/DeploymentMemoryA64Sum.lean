import RelTests.DeploymentMemoryA64SumCertificate
import RelTests.DeploymentMemoryChecks

namespace NoCompiler.Deployment.Fixtures.Memory

open Arm64 NoCompiler.A64

set_option maxRecDepth 32000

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

end NoCompiler.Deployment.Fixtures.Memory
