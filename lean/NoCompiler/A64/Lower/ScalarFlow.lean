import NoCompiler.A64.Lower.Flow

namespace NoCompiler.A64.Lower

open Shared Generic

/-- Scalar operations that execute without a memory access or environment event.
The type's integer and flag facts are checked separately by the typed domain. -/
def scalarTransfer : Transfer 64 Slot Opaque Unit where
  step _
    | .setReg .. | .setFlags .. | .setPc .. | .branch .. | .opaque (.value _) _ _ => some ()
    | _ => none
  assume _ _ _ := some ()

private theorem scalarTransfer_sound (P : Perm) :
    Transfer.Sound scalarTransfer sem P (fun _ _ => True) := by
  constructor
  · intro q q' op m he _
    cases op <;> simp only [scalarTransfer] at he <;> try contradiction
    case «opaque» x ds srcs =>
      cases x <;> simp only at he <;> try contradiction
      exact ⟨_, [], rfl, trivial, by simp⟩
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

end NoCompiler.A64.Lower
