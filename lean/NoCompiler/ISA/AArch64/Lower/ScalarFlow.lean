import NoCompiler.ISA.AArch64.Lower.Flow
import NoCompiler.ISA.AArch64.Lower.Extension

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
  have hshape : ∀ ops, lower i = some ops → ∃ body, ops = running ++ body := by
    intro ops hl
    obtain ⟨body, _, rfl⟩ := Option.map_eq_some_iff.mp hl
    exact ⟨body, rfl⟩
  have hrun : MOp.run sem running (view s) = (.ok (view s), []) := by
    simpa [hs, MOp.run_nil] using running_run [] s
  obtain ⟨_, _, hok, hex, _, _⟩ := Transfer.checkInstructionSuffix_sound isa scalarTransfer
    (scalarTransfer_sound P) hshape hrun (q := ()) trivial hc
  change execute i s = some _ at hex
  unfold execute at hex
  split at hex
  · rename_i h
    exact ⟨hok, h.2⟩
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
  cases i with
  | dot d =>
    have hshape : ∀ ops : List Op, isaAll.lower (.inr (.dot d)) = some ops →
        ∃ body : List Op, ops = running ++ body := by
      intro ops hl
      change some (running ++ dot d) = some ops at hl
      cases hl
      exact ⟨dot d, rfl⟩
    have hrun : MOp.run sem running (view s) = (.ok (view s), []) := by
      simpa [hs, MOp.run_nil] using running_run [] s
    obtain ⟨_, _, hok, _, _, _⟩ := Transfer.checkInstructionSuffix_sound isaAll scalarTransfer
      (scalarTransfer_sound P) hshape hrun (q := ()) trivial hc
    exact ⟨hok, hs⟩

end NoCompiler.A64.Lower
