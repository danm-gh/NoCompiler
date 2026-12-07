import NoCompiler
import NoCompiler.Tactic.NativeGuard

/-!
Native-default proof mode (docs/trust.md, "Proof modes"): every checker the tools evaluate with
`native_decide` must not reach a non-core `@[implemented_by]`/`@[extern]` definition, so the
compiled code is the code of the definitions the kernel sees. Each line fails the build otherwise.
-/

open NoCompiler.Tactic

-- RV64 typed: function and program checks
#nocompiler_native_guard NoCompiler.Typed.Fn.check NoCompiler.Typed.Fn.instr
  NoCompiler.Typed.Prog.check
-- AArch64 typed
#nocompiler_native_guard NoCompiler.A64.Fn.check NoCompiler.A64.Fn.instr NoCompiler.A64.Prog.check
-- ARMv7E-M (Thumb-2) typed
#nocompiler_native_guard NoCompiler.Armv7em.Fn.check NoCompiler.Armv7em.Fn.instrOk
  NoCompiler.Armv7em.Prog.check
-- RV64 relational: path checkers with refutation tables, the split checker, the DAG checkers
#nocompiler_native_guard NoCompiler.Rel.check NoCompiler.Rel.checkV NoCompiler.Rel.checkVH
  NoCompiler.Rel.checkH NoCompiler.Rel.refCheck NoCompiler.Rel.Gen.checkWithZoneChecks
  NoCompiler.Rel.Dag.dagCheck NoCompiler.Rel.DagN.dagCheckN
  NoCompiler.Rel.DagSig.sigRegionsOk NoCompiler.Rel.DagSig.sigInputOk
-- AArch64 / ARMv7E-M relational
#nocompiler_native_guard NoCompiler.A64.Rel.check NoCompiler.A64.Rel.checkV
  NoCompiler.A64.Rel.checkVH NoCompiler.A64.Rel.Dag.dagCheckA
#nocompiler_native_guard NoCompiler.Armv7em.Rel.check NoCompiler.Armv7em.Rel.checkV
  NoCompiler.Armv7em.Rel.checkVH
-- deployment: the ELF parse and binding checks of `equiv prove --scope deployment`
#nocompiler_native_guard NoCompiler.Deployment.Image.parse NoCompiler.Deployment.Image.rvBind
  NoCompiler.Deployment.Image.thumbBind NoCompiler.Deployment.parseElfWith
  NoCompiler.Deployment.Image.linuxCheck NoCompiler.Deployment.Elf.sameOutside
-- L4 / multi-region generated region checks (RV64 and AArch64)
#nocompiler_native_guard NoCompiler.Rel.refuteQuery NoCompiler.Rel.sigEntails
  NoCompiler.Rel.sigPreOk2 NoCompiler.Rel.sigWeaker
  NoCompiler.Rel.ReplaceCtxRV64.outsAll NoCompiler.Rel.ReplaceCtxRV64.regionDL
  NoCompiler.Rel.ReplaceCtxRV64.regionDR NoCompiler.Rel.ReplaceMixed.noFpR
  NoCompiler.Rel.ReplaceMixed.freePre NoCompiler.Rel.ReplaceMixed.segCovers
  NoCompiler.A64.Rel.checkUV NoCompiler.A64.Rel.typedLeafOk NoCompiler.A64.Rel.uniOkWith
  NoCompiler.A64.Rel.sigEntails NoCompiler.A64.Rel.sigPreOk2 NoCompiler.A64.Rel.sigWeaker
  NoCompiler.Rel.ReplaceMixedA64Scan.outsAll NoCompiler.Rel.ReplaceMixedA64Scan.regionDL
  NoCompiler.Rel.ReplaceMixedA64Scan.regionDR NoCompiler.Rel.ReplaceMixedA64Scan.noFpR
  NoCompiler.Rel.ReplaceMixedA64Scan.noFlagsAuxCode

-- the guard itself: an `@[implemented_by]` checker is refused
/-- error: native guard failed:
  NoCompiler.Rel.refutesSMT: @[implemented_by NoCompiler.Rel.refutesSMTImpl] -/
#guard_msgs in #nocompiler_native_guard NoCompiler.Rel.refutesSMT

-- … also when it is reached only through another definition (`decInfer` uses `refutesSMT`)
/-- error: native guard failed:
  NoCompiler.Rel.refutesSMT: @[implemented_by NoCompiler.Rel.refutesSMTImpl] -/
#guard_msgs in #nocompiler_native_guard NoCompiler.Rel.decInfer
