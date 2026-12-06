import NoCompiler.A64.Lower.Flow
import NoCompiler.A64.Lower.Extension

namespace NoCompiler.A64.Lower

open Shared Generic

/-- Scalar operations that execute without a memory access or environment event.
The type's integer and flag facts are checked separately by the typed domain. -/
def scalarTransfer : Transfer 64 Slot Opaque Unit where
  step _
    | .setReg .. | .setFlags .. | .setPc .. | .branch .. | .opaque (.value _) _ _ | .opaque (.dot _) _ _ => some ()
    | _ => none
  assume _ _ _ := some ()

private theorem scalarTransfer_sound (P : Perm) :
    Transfer.Sound scalarTransfer sem P (fun _ _ => True) := by
  constructor
  · intro q q' op m he _
    cases op <;> simp only [scalarTransfer] at he <;> try contradiction
    case «opaque» x ds srcs =>
      cases x <;> simp only [scalarTransfer] at he <;> try contradiction
      all_goals exact ⟨_, [], rfl, trivial, by simp⟩
    all_goals exact ⟨_, [], rfl, trivial, by simp⟩
  · intro q c m _
    exact ⟨(), rfl, trivial⟩

def checkScalar (i : Arm64.Instr) : Bool :=
  isa.checkTransfer i fun ops => scalarTransfer.check (ops.drop running.length) () (fun _ => true)

theorem checkScalar_sound {i : Arm64.Instr} {s : Arm64.State} (hs : s.status = .Running)
    (P : Perm) (hc : checkScalar i = true) :
    InstrOk P i s ∧ (A64.exec i s).status = .Running := by
  obtain ⟨ops, hl, hc⟩ := isa.checkTransfer_sound hc
  change lower i = some ops at hl
  obtain ⟨suffix, _, rfl⟩ := Option.map_eq_some_iff.mp hl
  change scalarTransfer.check ((running ++ suffix).drop running.length) () (fun _ => true) = true at hc
  rw [List.drop_left] at hc
  obtain ⟨m, es, _, hr, _, _, hp⟩ := Transfer.check_sound (scalarTransfer_sound P) trivial hc
  have hrun : MOp.run sem (running ++ suffix) (view s) = (.ok m, es) := by
    rw [running_run, ite_eq_left hs, hr]
  have hfst : (isa.runAt i (running ++ suffix) s).1 = .ok m := congrArg Prod.fst hrun
  have hOk := (isa.lower_access_ok P hl hfst).mpr (by
    change ∀ e ∈ (MOp.run sem (running ++ suffix) (view s)).2, e.allowedBy P
    rw [hrun]
    exact hp)
  have he := isa.exec_of_run_ok hl hfst
  change execute i s = some (unview m) at he
  unfold execute at he
  split at he
  · rename_i hrun
    exact ⟨hOk, hrun.2⟩
  · contradiction

def checkScalarBody (i : Arm64.Instr) : Bool :=
  (body i).isNone || checkScalar i

theorem checkScalar_b (off : Word) : checkScalar (.b off) = true := rfl

theorem checkScalar_bl (off : Word) : checkScalar (.bl off) = true := rfl

theorem checkScalar_blr (r : Arm64.Reg) : checkScalar (.blr r) = true := rfl

def checkExtTransfer (i : Ext.Instr) : Bool :=
  isaAll.checkTransfer (.inr i) fun ops =>
    scalarTransfer.check (ops.drop running.length) () (fun _ => true)

theorem checkExtTransfer_sound {i : Ext.Instr} {s : Arm64.State} (hs : s.status = .Running)
    (P : Perm) (hc : checkExtTransfer i = true) : ExtOk P i s ∧ (Ext.exec i s).status = .Running := by
  obtain ⟨ops, hl, hc⟩ := isaAll.checkTransfer_sound hc
  cases i with
  | dot d =>
    change some (running ++ dot d) = some ops at hl
    cases hl
    change scalarTransfer.check ((running ++ dot d).drop running.length) () (fun _ => true) = true at hc
    rw [List.drop_left] at hc
    obtain ⟨m, es, _, hr, _, _, hp⟩ := Transfer.check_sound (scalarTransfer_sound P) trivial hc
    have hrun : MOp.run sem (running ++ dot d) (view s) = (.ok m, es) := by
      rw [running_run, ite_eq_left hs, hr]
    have hfst : (isaAll.runAt (.inr (.dot d)) (running ++ dot d) s).1 = .ok m := congrArg Prod.fst hrun
    have hok := (isaAll.lower_access_ok P (i := .inr (.dot d)) rfl hfst).mpr (by
      change ∀ e ∈ (MOp.run sem (running ++ dot d) (view s)).2, e.allowedBy P
      rw [hrun]
      exact hp)
    exact ⟨hok, hs⟩

end NoCompiler.A64.Lower
