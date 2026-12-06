import NoCompiler.A64.Lower.Flow
import NoCompiler.A64.Lower.Svc

namespace NoCompiler.A64.Lower

open Shared Generic

/-- Check the ordinary prefix of a system handoff. The environment contract
checks the handoff itself against the unchanged concrete input state. -/
def checkHandoff (i : Arm64.Instr) (pc : Word) : Bool :=
  isaWithSvc.checkTransfer i fun ops =>
    match ops.reverse with
    | .sys :: rev => flowTransfer.check rev.reverse ⟨pc, 0⟩
        (fun q => (q.pc == pc) && (q.scratch == 0))
    | _ => false

theorem checkHandoff_svc (pc : Word) : checkHandoff svc pc = true := by
  change (pc == pc && (0#64 == 0#64)) = true
  simp

theorem checkHandoff_sound {i : Arm64.Instr} {s : Arm64.State} (hs : s.status = .Running)
    (P : Perm) (hc : checkHandoff i s.pc = true) :
    handoff i s = some s ∧ (sysEnv.Ok P s → instrOkWithSvc P i s) := by
  obtain ⟨ops, hl, hc⟩ := isaWithSvc.checkTransfer_sound hc
  cases hr : ops.reverse with
  | nil => rw [hr] at hc; contradiction
  | cons op rev =>
    cases op <;> rw [hr] at hc <;> try contradiction
    case sys =>
      have hshape : ops = rev.reverse ++ [.sys] := by
        rw [← List.reverse_reverse ops, hr, List.reverse_cons]
      have hb : flowTransfer.check rev.reverse ⟨s.pc, 0⟩
          (fun q => (q.pc == s.pc) && (q.scratch == 0)) = true := hc
      obtain ⟨m, es, q, hrun, hv, hpost, hperm⟩ :=
        Transfer.check_sound (flowTransfer_sound s hs P) (flowStart s).symm hb
      obtain ⟨hpc, ht⟩ := Bool.and_eq_true_iff.mp hpost
      have hm : m = view s := by
        rw [hv]
        cases q
        simp only at hpc ht
        rw [beq_iff_eq.mp hpc, beq_iff_eq.mp ht, flowStart]
      have hall : MOp.run sem ops (view s) = (.trap (view s), es) := by
        rw [hshape]
        refine (MOp.run_append sem (rev.reverse : List Op) [.sys] (view s)).trans ?_
        rw [hrun, hm]
        simp only [seqR, MOp.run_cons, MOp.exec1, MOp.step, List.append_nil]
      have htrap : (isaWithSvc.runAt i ops s).1 = .trap (view s) := congrArg Prod.fst hall
      refine ⟨?_, fun henv => ?_⟩
      · simpa [isaWithSvc, unview_view] using isaWithSvc.handoff_of_run_trap hl htrap
      · apply (isaWithSvc.lower_access_trap P hl htrap).mpr
        refine ⟨?_, by simpa [isaWithSvc, unview_view] using henv⟩
        intro e he
        change e ∈ (MOp.run sem (ops : List Op) (view s)).2 at he
        rw [hall] at he
        exact hperm e he

end NoCompiler.A64.Lower
