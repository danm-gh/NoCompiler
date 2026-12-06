import RelTests.DeploymentMemoryRV64SumCertificate
import RelTests.DeploymentMemoryChecks

namespace NoCompiler.Deployment.Fixtures.Memory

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
    rvSumDecSound rvSumCheckCertified
    (fun _ _ _ _ hMemory hPath => Rel.RegionPair.InputRead.extend_sound rvSumDecSound hMemory hPath)
    (fun cut cr a b _ env uL uR member reads _ _ => rvSumPreserve cut cr a b env uL uR member reads)
    ctx repL repR rfl rfl pre memory unary relL relR
  exact result.2.2.2.1 10 (by decide)


end

end NoCompiler.Deployment.Fixtures.Memory
