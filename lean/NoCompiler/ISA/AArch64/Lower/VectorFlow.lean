import NoCompiler.ISA.AArch64.Lower.ValueFlow

namespace NoCompiler.A64.Lower

open Shared Generic

def vectorTransfer (update : T → VectorOp → Option T) : Transfer 64 Slot Opaque (ValueFlow T) where
  step q
    | .opaque (.vector op) dst args =>
      if dst = [.scratch] ∧ args = [] then
        (update q.ty op).map (fun ty => ⟨ty, { q.flow with scratch := 1 }⟩)
      else none
    | op => (flowTransfer.step q.flow op).map (fun flow => { q with flow })
  assume q _ _ := some q

structure VectorDomainSound (update : T → VectorOp → Option T)
    (holds : T → Arm64.State → Prop) : Prop where
  running : ∀ {ty s}, holds ty s → s.status = .Running
  pc : ∀ {ty s}, holds ty s → ∀ a, holds ty (s.setPC a)
  vector : ∀ {ty ty' s op}, holds ty s → update ty op = some ty' →
    (op.eval s).status = .Running ∧ holds ty' (vectorResult s (op.eval s))

private theorem flow_vector (s : Arm64.State) (q : Flow) (op : VectorOp)
    (hpc : s.pc = q.pc) (hrun : (op.eval s).status = .Running) :
    MOp.step sem (flowView s q) (.opaque (.vector op) [.scratch] []) =
      (.ok (flowView (vectorResult s (op.eval s)) { q with scratch := 1 }), []) := by
  have hs : flowView s q = (view s).setReg .scratch q.scratch := by
    unfold flowView
    rw [← hpc]
    rfl
  have he : op.eval { (view s).aux with
      pstate := ⟨(view s).flags.n, (view s).flags.z, (view s).flags.c, (view s).flags.v⟩ } =
      op.eval s := rfl
  rw [hs]
  simp only [MOp.step, List.map_nil, sem, MState.setRegs, MState.setReg, he]
  change _ = (Out.ok (flowView (vectorResult s (op.eval s)) { q with scratch := 1 }), [])
  simp only [hrun, ↓reduceIte, flowView, MState.setReg, Out.ok.injEq,
    Prod.mk.injEq, MState.mk.injEq, and_true]
  refine ⟨?_, rfl, rfl, hpc, by simp [view, vectorResult, hrun]⟩
  funext r
  cases r <;> rfl

theorem vectorTransfer_sound (update : T → VectorOp → Option T)
    (H : VectorDomainSound update holds) (P : Perm) :
    Transfer.Sound (vectorTransfer update) sem P (valueHolds holds) := by
  constructor
  · intro q q' op m he hm
    obtain ⟨s, hs, hpc, rfl⟩ := hm
    have keep {op : Op} {flow' : Flow} (hf : flowTransfer.step q.flow op = some flow') :
        ∃ m es, MOp.step sem (flowView s q.flow) op = (.ok m, es) ∧
          valueHolds holds { q with flow := flow' } m ∧ ∀ e ∈ es, e.allowedBy P := by
      obtain ⟨m, es, hr, hv, hp⟩ := (flowTransfer_sound s (H.running hs) P).step hf rfl
      exact ⟨m, es, hr, ⟨s.setPC flow'.pc, H.pc hs _, rfl, hv⟩, hp⟩
    cases op
    case «opaque» cmd dst args =>
      cases cmd
      case vector v =>
        simp only [vectorTransfer] at he
        split at he
        · rename_i hshape
          rcases hshape with ⟨rfl, rfl⟩
          obtain ⟨ty, ht, rfl⟩ := Option.map_eq_some_iff.mp he
          obtain ⟨hstatus, ht'⟩ := H.vector hs ht
          exact ⟨_, [], flow_vector s q.flow v hpc hstatus, ⟨_, ht', hpc, rfl⟩, by simp⟩
        · contradiction
      all_goals
        simp only [vectorTransfer] at he
        obtain ⟨flow', hf, rfl⟩ := Option.map_eq_some_iff.mp he
        exact keep hf
    all_goals
      simp only [vectorTransfer] at he
      obtain ⟨flow', hf, rfl⟩ := Option.map_eq_some_iff.mp he
      exact keep hf
  · intro q c m hm
    exact ⟨q, rfl, hm⟩

def checkVector (update : T → VectorOp → Option T) (i : Arm64.Instr) (pc : Word) (ty : T)
    (post : ValueFlow T → Bool) : Bool :=
  isa.checkTransfer i (fun ops => (vectorTransfer update).check ops ⟨ty, ⟨pc, 0⟩⟩ post)

theorem checkVector_sound (update : T → VectorOp → Option T) (H : VectorDomainSound update holds)
    (P : Perm) {i : Arm64.Instr} {s : Arm64.State} {ty : T} {post : ValueFlow T → Bool}
    (hs : holds ty s) (hc : checkVector update i s.pc ty post = true) :
    ∃ t q, InstrOk P i s ∧ A64.exec i s = t ∧ t.pc = q.flow.pc ∧
      holds q.ty t ∧ post q = true := by
  obtain ⟨t, q, hp, he, ⟨u, hu, hupc, hv⟩, hpost⟩ :=
    Transfer.checkInstruction_sound isa (vectorTransfer update) (vectorTransfer_sound update H P)
      (show valueHolds holds ⟨ty, ⟨s.pc, 0⟩⟩ (view s) from ⟨s, hs, rfl, (flowStart s).symm⟩) hc
  change view t = flowView u q.flow at hv
  have htu : t = u := by
    rw [← unview_view t, hv, unview_flowView, ← hupc]
    rfl
  change execute i s = some t at he
  unfold execute at he
  split at he
  · exact ⟨t, q, hp, Option.some.inj he, htu ▸ hupc, htu ▸ hu, hpost⟩
  · contradiction

private theorem lower_vector_op (v : VectorOp) : lower v.val = some (running ++ vector v) := by
  have hv : vectorOp? v.val = some v := dite_eq_left v.property
  have hmem : memoryBody v.val = none := by
    rcases v with ⟨i, hi⟩
    cases i <;> simp only [vectorOnly] at hi <;> first | contradiction | rfl
  have hmix : mixedOp? v.val = none := by
    rcases v with ⟨i, hi⟩
    cases i <;> simp only [vectorOnly] at hi <;> first | contradiction | rfl
  simp [lower, hmem, hmix, hv]

theorem checkVector_lower (update : T → VectorOp → Option T) (v : VectorOp)
    (pc : Word) (ty : T) (post : ValueFlow T → Bool) :
    checkVector update v.val pc ty post =
      (update ty v).any (fun ty' => post ⟨ty', ⟨pc + 4#64, 0⟩⟩) := by
  unfold checkVector IsaLowering.checkTransfer
  change (lower v.val).any _ = _
  rw [lower_vector_op]
  change ((vectorTransfer update).step ⟨ty, ⟨pc, 0⟩⟩ (.opaque (.vector v) [.scratch] [])).any _ = _
  simp only [vectorTransfer, true_and, ↓reduceIte]
  cases update ty v <;> rfl

end NoCompiler.A64.Lower
