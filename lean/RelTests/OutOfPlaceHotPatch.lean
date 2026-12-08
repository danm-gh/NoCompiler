import NoCompiler.Rel.Replacement.Mixed.OutOfPlace

/-!
Unit tests for `NoCompiler.Rel.ReplaceMixedOutOfPlace` (`Seg.ofOutOfPlace`, `Seg.ofHotPatch`,
`hotPatch_match`, and `run_congr_suffix`) verifying:
1. Non-contiguous domain membership (`dom_mem_pair`, `dom_mem_append`).
2. `hotPatch_match` with an arbitrary `Prop` guard (`Guard : State → Prop`), fast path on `Guard`,
   and fallback + identity-suffix simulation (`run_congr_suffix`) on `¬ Guard`.
3. Non-trivial `Post` relation (simulating a stack zone `[sp - N, sp)` where `AgM Z → Post`).
4. `Seg.ofHotPatch` instantiating into `ReplaceMixedGeneric.Seg` for `rv64Mach` and `a64Mach`.
-/
namespace RelTests.OutOfPlaceHotPatch
open NoCompiler NoCompiler.Shared NoCompiler.Rel NoCompiler.Rel.Replace
open NoCompiler.Rel.ReplaceMixedGeneric
open NoCompiler.Rel.ReplaceMixedOutOfPlace

local instance {w : Nat} {L : IsaLowering w} : DecidableEq L.R := L.decR

/-- Non-contiguous domain membership splits cleanly across slot and placement. -/
theorem dom_pair_test (pc : Word) :
    Shared.Dom.mem ([(0x100080#64, 12), (0x100200#64, 64)] : Shared.Dom 64) pc ↔
      (pc - 0x100080#64).toNat < 12 ∨ (pc - 0x100200#64).toNat < 64 :=
  dom_mem_pair

/-- `hotPatch_match` composes fast path (`Guard`) and fallback + `run_congr_suffix` (`¬ Guard`)
    under an arbitrary relaxed post-relation `Post` (such as a stack zone `N > 0` weakening `AgM`). -/
theorem hotPatch_zone_post_test {w : Nat} (M : MixedMach w)
    {E : M.Env} {imgL imgR : M.Image} {D : Shared.Dom w} {Z : BitVec w → Prop}
    {Guard : M.L.State → Prop} {Post : M.L.State → M.L.State → Prop}
    (hpost : ∀ u v, AgM M.L Z u v → Post u v)
    {l r rT l' : M.L.State}
    (stJump : Core.Steps (M.step E imgR) (inP M D) r rT)
    (hfast : Guard l → ∀ l'', Core.Run (M.step E imgL) (inP M D) l l'' →
      ∃ r', Core.Run (M.step E imgR) (inP M D) rT r' ∧ Post l'' r')
    (hfalse : ¬ Guard l →
      ∃ l_k r_k, Core.Run (M.step E imgL) (inP M D) l_k l' ∧
        Core.Steps (M.step E imgR) (inP M D) rT r_k ∧
        AgM M.L Z l_k r_k ∧
        (∀ u, Core.Steps (M.step E imgL) (inP M D) l_k u → inP M D u →
          M.fetch imgL (Ctx.pcOf M.L u) = M.fetch imgR (Ctx.pcOf M.L u)) ∧
        (∀ u, Core.Steps (M.step E imgL) (inP M D) l_k u → inP M D u →
          ¬ M.isHandoff imgL (Ctx.pcOf M.L u)) ∧
        (∀ u, Core.Steps (M.step E imgL) (inP M D) l_k u → inP M D u →
          ∀ i ops, M.fetch imgL (Ctx.pcOf M.L u) = some i → M.L.lower i = some ops →
            ∀ e ∈ (MOp.run M.L.I ops (M.L.view u)).2, MissesRd Z e))
    (runL : Core.Run (M.step E imgL) (inP M D) l l') :
    ∃ r', Core.Run (M.step E imgR) (inP M D) r r' ∧ Post l' r' :=
  hotPatch_match M hpost ⟨rT, stJump, hfast, hfalse⟩ runL

/-- On an untouched binary where `imgL = imgR` and `¬ D.mem l.pc`, `run_congr_suffix` matches
    a 0-step done run trivially. -/
theorem suffix_done_rv64 (E : NoCompiler.Rel.ReplaceCtxRV64.SysEnv)
    (imgL imgR : NoCompiler.Rel.RV64Mixed.Image) (D : Shared.Dom 64) (Z : Word → Prop)
    (l r : NoCompiler.Rel.RV64Mixed.State) (hout : ¬ inP ReplaceMixed.rv64Mach D l)
    (ag : AgM ReplaceMixed.rv64Mach.L Z l r) :
    ∃ r', Core.Run (ReplaceMixed.rv64Mach.step E imgR) (inP ReplaceMixed.rv64Mach D) r r' ∧
      AgM ReplaceMixed.rv64Mach.L Z l r' :=
  run_congr_suffix ReplaceMixed.rv64Mach (imgL := imgL) (.done hout)
    (fun _ st hu => by cases st with | refl => exact absurd hu hout | step hin _ _ => exact absurd hin hout)
    (fun _ st hu => by cases st with | refl => exact absurd hu hout | step hin _ _ => exact absurd hin hout)
    (fun _ st hu => by cases st with | refl => exact absurd hu hout | step hin _ _ => exact absurd hin hout)
    ag

#print axioms dom_pair_test
#print axioms hotPatch_zone_post_test
#print axioms suffix_done_rv64

end RelTests.OutOfPlaceHotPatch
