import NoCompiler.A64.Lower.Flow

namespace NoCompiler.A64.Lower

open Shared Generic

inductive MixedStage where
  | entry | input | result | done
  deriving DecidableEq

def mixedTransfer (v : MixedOp) : Transfer 64 Slot Opaque MixedStage where
  step q op :=
    match q, op with
    | .entry, .setReg d e =>
      if d = .scratch ∧ e = read v.source then some .input else none
    | .input, .opaque (.mixed u) dst args =>
      if u = v ∧ dst = .scratch :: (writeSlot v.destination).toList ∧ args = [.scratch]
      then some .result else none
    | .result, .guard c =>
      if c = .eq (.reg .scratch) (.lit 1#64) then some .done else none
    | .done, .setReg _ _ | .done, .setPc _ => some .done
    | _, _ => none
  assume q _ _ := some q

private def mixedHolds (v : MixedOp) (s : Arm64.State) (q : MixedStage)
    (m : MState 64 Slot Arm64.State) : Prop :=
  match q with
  | .entry => m = view s
  | .input => m = (view s).setReg .scratch (s.readReg64 v.source)
  | .result => m.reg .scratch = 1
  | .done => True

private theorem mixedTransfer_sound (v : MixedOp) (s : Arm64.State) (P : Perm)
    (hr : (v.eval s (s.readReg64 v.source)).status = .Running) :
    Transfer.Sound (mixedTransfer v) sem P (mixedHolds v s) := by
  constructor
  · intro q q' op m he hm
    cases q
    case entry =>
      cases op <;> try contradiction
      case setReg d e =>
        change (if d = .scratch ∧ e = read v.source then some .input else none) = some q' at he
        split at he
        · rename_i h
          obtain ⟨rfl, rfl⟩ := h
          cases he
          change m = view s at hm
          subst m
          exact ⟨_, [], rfl, by simp [mixedHolds, eval_read], by simp⟩
        · contradiction
    case input =>
      cases op <;> try contradiction
      case «opaque» cmd ds args =>
        cases cmd <;> try contradiction
        case mixed u =>
          change (if u = v ∧ ds = .scratch :: (writeSlot v.destination).toList ∧ args = [.scratch]
            then some .result else none) = some q' at he
          split at he
          · rename_i hh
            obtain ⟨hu, rfl, rfl⟩ := hh
            subst u
            cases he
            change m = (view s).setReg .scratch (s.readReg64 v.source) at hm
            subst m
            have hex := mixed_exec v s
            dsimp only at hex
            rw [ite_eq_left hr] at hex
            exact ⟨_, [], hex, by simp [mixedHolds, MState.setReg], by simp⟩
          · contradiction
    case result =>
      cases op <;> try contradiction
      case guard c =>
        change (if c = .eq (.reg .scratch) (.lit 1#64) then some .done else none) = some q' at he
        split at he
        · rename_i hh
          subst c
          cases he
          change m.reg .scratch = 1 at hm
          exact ⟨m, [], by simp [MOp.step, CExp.eval, VExp.eval, hm], trivial, by simp⟩
        · contradiction
    case done =>
      cases op <;> try contradiction
      all_goals cases he
      all_goals exact ⟨_, [], rfl, trivial, by simp⟩
  · intro q c m hm
    exact ⟨q, rfl, hm⟩

def checkMixed (v : MixedOp) : Bool :=
  isa.checkTransfer v.val fun ops =>
    (mixedTransfer v).check (ops.drop running.length) .entry (fun q => decide (q = .done))

private theorem lower_mixed_op (v : MixedOp) : lower v.val = some (running ++ mixed v) := by
  have hv : mixedOp? v.val = some v := dite_eq_left v.property
  have hmem : memoryBody v.val = none := by
    rcases v with ⟨i, hi⟩
    cases i <;> simp only [mixedVector] at hi <;> first | contradiction | rfl
  simp [lower, hmem, hv]

theorem checkMixed_sound (v : MixedOp) (s : Arm64.State) (P : Perm)
    (hs : s.status = .Running) (hr : (A64.exec v.val s).status = .Running)
    (hc : checkMixed v = true) : InstrOk P v.val s ∧ (A64.exec v.val s).status = .Running := by
  have hEval : (v.eval s (s.readReg64 v.source)).status = .Running := by
    by_cases hgood : (v.eval s (s.readReg64 v.source)).status = .Running
    · exact hgood
    · rw [mixed_result v s hs] at hr
      simp [hgood, vectorResult] at hr
  unfold checkMixed IsaLowering.checkTransfer at hc
  change (lower v.val).any _ = true at hc
  rw [lower_mixed_op v] at hc
  change (mixedTransfer v).check ((running ++ mixed v).drop running.length) .entry
    (fun q => decide (q = .done)) = true at hc
  rw [List.drop_left] at hc
  obtain ⟨m, es, _, hrun, _, _, hp⟩ :=
    Transfer.check_sound (mixedTransfer_sound v s P hEval) (show mixedHolds v s .entry (view s) from rfl) hc
  have hall : MOp.run sem (running ++ mixed v) (view s) = (.ok m, es) := by
    rw [running_run, ite_eq_left hs, hrun]
  have hfst : (isa.runAt v.val (running ++ mixed v) s).1 = .ok m := congrArg Prod.fst hall
  have hallow := (isa.lower_access_ok P (lower_mixed_op v) hfst).mpr (by
    change ∀ e ∈ (MOp.run sem (running ++ mixed v) (view s)).2, e.allowedBy P
    rw [hall]
    exact hp)
  exact ⟨hallow, hr⟩

def checkSimdShape (i : Arm64.Instr) : Bool :=
  match mixedOp? i with
  | some v => checkMixed v
  | none => vectorOnly i

end NoCompiler.A64.Lower
