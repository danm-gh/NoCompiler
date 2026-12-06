import RelTests.ReplaceRV64Total
import NoCompiler.Rel.ReplaceCtxRV64

/-!
The RV64 integration test of `RelTests/ReplaceRV64` with every hypothesis from certificates
(plan P1-A item 3). The shared code is checked by the context table `C`
(`ReplaceCtxRV64.ctxOk`, kernel-decided), not by per-instruction proofs. The two regions come
from their typed + rel certificates through `regionSeg` (`regionChecks` / `regionFits`, kernel-decided).
-/
namespace RelTests.ReplaceRV64Ctx
open NoCompiler NoCompiler.Rel NoCompiler.Rel.ReplaceCtxRV64 RelTests.ReplaceLoop
open RelTests.ReplaceRV64Facts (cL cR DLall DRall eF eG M2 M3)

/-- The context table: every register agrees everywhere; `ra` is known at the two region
    entries (set by the `jal`s at `M1`, `M2`). -/
def C : CtxCert where
  pcs := [0x11120, 0x11124, 0x11128, 0x1112c, 0x11130]
  agr := fun _ _ => true
  ra := fun p => if p = eF then some M2 else if p = eG then some M3 else none
  entry := fun p => p == eF || p == eG
  domL := DLall
  domR := DRall

theorem ctx_ok : ctxOk C cL cR = true := by decide +kernel

theorem f_checks : regionChecks cL cR F.fnL F.fnR F.cert = true := by decide +kernel
theorem f_fits : regionFits C F.fnL F.fnR F.cert = true := by decide +kernel
theorem g_checks : regionChecks cL cR G.fnL G.fnR G.cert = true := by decide +kernel
theorem g_fits : regionFits C G.fnL G.fnR G.cert = true := by decide +kernel

/-- **`RelSim` from certificates only.** -/
theorem sim : Core.RelSim (stepOf cL) (stepOf cR) (inDom C.domL) (inDom C.domR) (Inv C) (Inv C) :=
  relSim ctx_ok fun l r inv _ hent hin => by
    simp only [C, Bool.or_eq_true, beq_iff_eq] at hent
    rcases hent with h | h
    · exact regionSeg RelTests.ReplaceRV64.T0 f_checks F.tab_ok f_fits inv
        (h.trans (by decide +kernel)) hin
    · exact regionSeg RelTests.ReplaceRV64.T0 g_checks G.tab_ok g_fits inv
        (h.trans (by decide +kernel)) hin

theorem okM0 : okPt C 0x11120 = true := by decide +kernel
theorem raM0 : C.ra 0x11120 = none := by decide +kernel

/-- **Whole-program total refinement**, the shared code and the regions from certificates. The
    original's totality is still `ReplaceRV64.left_total`. -/
theorem replace_loop {s : State} (hpc : s.pc = 0x11120) (hex : s.exit = none)
    (hsp : aligned (s.reg 2) 16) :
    Core.TotalRefine (stepOf cL) (stepOf cR) (inDom C.domL) (inDom C.domR) (Inv C) s s :=
  sim.totalRefine RelTests.ReplaceRV64Facts.det_R
    ⟨fun _ => ⟨hsp, fun v hv => by rw [hpc, raM0] at hv; cases hv⟩,
      ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl⟩, fun _ => hpc ▸ okM0⟩
    (RelTests.ReplaceRV64.left_total hpc hex hsp)

end RelTests.ReplaceRV64Ctx
