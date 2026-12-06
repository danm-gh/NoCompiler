import NoCompiler.ISA.AArch64.Lower.Flow
import NoCompiler.ISA.AArch64.Lower.Svc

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
      rw [hshape] at hl
      obtain ⟨t, q, hhand, hview, hpost, hallow⟩ :=
        Transfer.checkTerminalHandoff_sound isaWithSvc flowTransfer (flowTransfer_sound s hs P)
          hl (flowStart s).symm hc
      obtain ⟨hpc, ht⟩ := Bool.and_eq_true_iff.mp hpost
      have hm : view t = view s := by
        change view t = flowView s q at hview
        rw [hview]
        cases q
        simp only at hpc ht
        rw [beq_iff_eq.mp hpc, beq_iff_eq.mp ht, flowStart]
      have hts : t = s := by
        rw [← unview_view t, ← unview_view s, hm]
      subst t
      exact ⟨hhand, hallow⟩

end NoCompiler.A64.Lower
