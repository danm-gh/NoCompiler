import RelTests.DeploymentMemoryChecks

namespace NoCompiler.Deployment.Fixtures.Memory

section
set_option maxRecDepth 32000

private def rvMemcpyElf (extra : Bool) : Elf :=
  let bytes := if extra then deployment_elf "rv64-memcpy-right.elf"
    else deployment_elf "rv64-memcpy-left.elf"
  (parseElf 243 bytes).getD (if extra then rvRight else rvLeft)

private theorem rvMemcpyBound (extra : Bool) :
    codeCheck (rvMemcpyElf extra) (if extra then rvMemcpyR else rvMemcpyL) = true := by cases extra <;> decide +kernel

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
    (T : Typed.TokEnv) (argsL argsR : Typed.Val × Typed.TokFp) (W : Rel.RegionPair.CopyWindows) (ρ : Rel.Env) :
    let sL := LinuxRV64.initial (rvMemcpyElf false) inputL left
    let sR := LinuxRV64.initial (rvMemcpyElf true) inputR right
    let PL := (rvMemcpyLeftTyped.sig.spec T).perm argsL sL
    let PR := (rvMemcpyRightTyped.sig.spec T).perm argsR sR
    Linux.GrantFits (rvMemcpyElf false) left.toLayout PL →
    Linux.GrantFits (rvMemcpyElf true) right.toLayout PR →
    Entry (body rvMemcpyL) leftBase sL → rvMemcpyLeftTyped.sig.Pre T argsL.1 argsL.2 sL →
    Entry (body rvMemcpyR) rightBase sR → rvMemcpyRightTyped.sig.Pre T argsR.1 argsR.2 sR →
    Rel.Gen.Ctx (M := Rel.traceMach sL.trace) Rel.Lowered.isa ρ sL (body rvMemcpyL) (body rvMemcpyR) 9 sR.mem →
    Rel.Gen.Rep (Rel.traceMach sL.trace) 1 ρ (Rel.entrySide leftBase) sL →
    Rel.Gen.Rep (Rel.traceMach sL.trace) 1 ρ (splitMemcpyEntry rvMemcpySplit 10 11 12 1) sR →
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

end NoCompiler.Deployment.Fixtures.Memory
