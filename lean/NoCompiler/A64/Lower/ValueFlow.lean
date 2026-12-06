import NoCompiler.A64.Lower.Flow
import NoCompiler.Generic.Affine

namespace NoCompiler.A64.Lower

open Shared Generic Typed

/-- The typed register operations used by the scalar micro-operation transfer. -/
structure ValueDomain (T : Type) where
  read : T → Arm64.Reg → Option IExpr
  write : T → Arm64.Reg → IExpr → Option T

structure ValueFlow (T : Type) where
  ty : T
  flow : Flow

private def writableSlot : Slot → Option Arm64.Reg
  | .gpr i => if i = 31#5 then none else some (.gpr i)
  | .sp => some .sp
  | _ => none

def wordLiteral (w : Word) : IExpr := .lit (Int.ofNat w.toNat)

private def valueReg (D : ValueDomain T) (q : ValueFlow T) : Slot → Option IExpr
  | .scratch => some (wordLiteral q.flow.scratch)
  | r => (writableSlot r).bind (D.read q.ty)

private def valueExpr (D : ValueDomain T) (q : ValueFlow T) (e : Exp) : Option IExpr :=
  (Known.eval q.flow.known q.flow.pc (fun _ => none) e).map wordLiteral <|>
    Affine.eval wordLiteral (valueReg D q) (wordLiteral q.flow.pc) e

def valueTransfer (D : ValueDomain T) : Transfer 64 Slot Opaque (ValueFlow T) where
  step q
    | .setReg r e =>
      match writableSlot r with
      | some rd => (valueExpr D q e).bind (D.write q.ty rd) |>.map (fun ty => { q with ty })
      | none => (flowTransfer.step q.flow (.setReg r e)).map (fun flow => { q with flow })
    | op => (flowTransfer.step q.flow op).map (fun flow => { q with flow })
  assume q _ _ := some q

structure ValueDomain.Sound (D : ValueDomain T) (ι : Val) (holds : T → Arm64.State → Prop) : Prop where
  running : ∀ {ty s}, holds ty s → s.status = .Running
  pc : ∀ {ty s}, holds ty s → ∀ a, holds ty (s.setPC a)
  read : ∀ {ty s r e}, holds ty s → D.read ty r = some e → HasIntW 64 ι (s.readReg64 r) e
  write : ∀ {ty ty' s r e v}, holds ty s → D.write ty r e = some ty' →
    HasIntW 64 ι v e → holds ty' (s.writeReg64 r v)

def valueHolds (holds : T → Arm64.State → Prop) (q : ValueFlow T)
    (m : MState 64 Slot Arm64.State) : Prop :=
  ∃ s, holds q.ty s ∧ s.pc = q.flow.pc ∧ m = flowView s q.flow

private theorem writableSlot_inverse {r : Slot} {d : Arm64.Reg} (h : writableSlot r = some d) :
    writeSlot d = some r := by
  cases r <;> simp only [writableSlot, Option.some.injEq] at h <;> try contradiction
  · split at h
    · contradiction
    · injection h with h
      subst d
      simp [writeSlot, *]
  · subst d
    rfl

private theorem wordLiteral_sound (ι : Val) (w : Word) : HasIntW 64 ι w (wordLiteral w) := by
  have h := @HasIntW.ofInt 64 ι (Int.ofNat w.toNat)
  simpa [wordLiteral, BitVec.ofInt_natCast] using h

private theorem valueReg_sound (D : ValueDomain T) (H : D.Sound ι holds)
    (s : Arm64.State) (q : ValueFlow T) (hs : holds q.ty s)
    (r : Slot) (e : IExpr) (hr : valueReg D q r = some e) :
    HasIntW 64 ι ((flowView s q.flow).reg r) e := by
  cases r with
  | scratch =>
    cases hr
    simpa [flowView, MState.setReg] using wordLiteral_sound ι q.flow.scratch
  | gpr i =>
    simp only [valueReg, writableSlot] at hr
    by_cases h : i = 31#5
    · simp [h] at hr
    · simp only [h, ↓reduceIte, Option.bind_some] at hr
      simpa [flowView, view, MState.setReg, Arm64.State.readReg64, h] using H.read hs hr
  | sp => exact H.read hs hr
  | _ => contradiction

private theorem valueExpr_sound (D : ValueDomain T) (H : D.Sound ι holds)
    (s : Arm64.State) (q : ValueFlow T) (hs : holds q.ty s)
    (a : Exp) (e : IExpr) (he : valueExpr D q a = some e) :
    HasIntW 64 ι (a.eval (flowView s q.flow)) e := by
  unfold valueExpr at he
  cases hk : Known.eval q.flow.known q.flow.pc (fun _ => none) a with
  | none =>
    rw [hk] at he
    change Affine.eval wordLiteral (valueReg D q) (wordLiteral q.flow.pc) a = some e at he
    exact Affine.eval_sound (wordLiteral_sound ι) (valueReg_sound D H s q hs)
      (wordLiteral_sound ι q.flow.pc) he
  | some val =>
    rw [hk] at he
    change some (wordLiteral val) = some e at he
    injection he with he
    subst e
    rw [Known.eval_sound (s := flowView s q.flow)
      (fun r x hx => by cases r <;> simp_all [Flow.known, flowView, MState.setReg])
      rfl (by simp) hk]
    exact wordLiteral_sound ι val

private theorem setValue (s : Arm64.State) (q : Flow) (r : Slot) (d : Arm64.Reg)
    (v : Word) (hd : writeSlot d = some r) :
    (flowView s q).setReg r v = flowView (s.writeReg64 d v) q := by
  have h := put_scratch ({ view s with pc := q.pc }) d q.scratch v
  simp only [flowView, put, hd, Option.elim_some] at h ⊢
  rw [h]
  have hv : ({ view s with pc := q.pc } : MState 64 Slot Arm64.State).setReg r v =
      { view (s.writeReg64 d v) with pc := q.pc } := by
    have hput := put_view s d v
    simp only [put, hd, Option.elim_some] at hput
    rw [← hput]
    rfl
  rw [hv]

theorem valueTransfer_sound (D : ValueDomain T) (H : D.Sound ι holds) (P : Perm) :
    Transfer.Sound (valueTransfer D) sem P (valueHolds holds) := by
  constructor
  · intro q q' op m he hm
    obtain ⟨s, hs, hpc, rfl⟩ := hm
    have keep {op : Op} {flow' : Flow} (hf : flowTransfer.step q.flow op = some flow') :
        ∃ m es, MOp.step sem (flowView s q.flow) op = (.ok m, es) ∧
          valueHolds holds { q with flow := flow' } m ∧ ∀ e ∈ es, e.allowedBy P := by
      obtain ⟨m, es, hr, hv, hp⟩ := (flowTransfer_sound s (H.running hs) P).step hf rfl
      exact ⟨m, es, hr, ⟨s.setPC flow'.pc, H.pc hs _, rfl, hv⟩, hp⟩
    cases op
    case setReg reg exp =>
      simp only [valueTransfer] at he
      cases hr : writableSlot reg with
      | none =>
        simp only [hr] at he
        obtain ⟨flow', hf, rfl⟩ := Option.map_eq_some_iff.mp he
        exact keep hf
      | some dst =>
        simp only [hr] at he
        obtain ⟨ty, ht, rfl⟩ := Option.map_eq_some_iff.mp he
        cases hx : valueExpr D q exp with
        | none => simp [hx] at ht
        | some expr =>
          simp only [hx, Option.bind_some] at ht
          let v := exp.eval (flowView s q.flow)
          have hw := H.write hs ht (valueExpr_sound D H s q hs exp expr hx)
          have hwp : (s.writeReg64 dst v).pc = q.flow.pc := by
            cases dst <;> exact hpc
          refine ⟨_, [], ?_, ⟨_, hw, hwp, rfl⟩, by simp⟩
          simp only [MOp.step, setValue s q.flow reg dst _ (writableSlot_inverse hr)]
    all_goals
      simp only [valueTransfer] at he
      obtain ⟨flow', hf, rfl⟩ := Option.map_eq_some_iff.mp he
      exact keep hf
  · intro q c m hm
    exact ⟨q, rfl, hm⟩

def checkValue (D : ValueDomain T) (i : Arm64.Instr) (pc : Word) (ty : T)
    (post : ValueFlow T → Bool) : Bool :=
  isa.checkTransfer i (fun ops => (valueTransfer D).check ops ⟨ty, ⟨pc, 0⟩⟩ post)

/-- Evaluate a lowered constant assignment and its fallthrough with the typed transfer. -/
theorem checkValue_write (D : ValueDomain T) (i : Arm64.Instr) (pc : Word) (ty : T)
    (rd : Arm64.Reg) (e : Exp) (v : Word) (post : ValueFlow T → Bool)
    (hl : lower i = some (running ++ write rd e ++ [.setPc nextPc]))
    (he : Known.eval (Flow.known ⟨pc, 0⟩) pc (fun _ => none) e = some v) :
    checkValue D i pc ty post =
      match writeSlot rd with
      | none => post ⟨ty, ⟨pc + 4#64, 0⟩⟩
      | some _ => (D.write ty rd (wordLiteral v)).any
          (fun ty' => post ⟨ty', ⟨pc + 4#64, 0⟩⟩) := by
  have hv : valueExpr D ⟨ty, ⟨pc, 0⟩⟩ e = some (wordLiteral v) := by
    unfold valueExpr
    rw [he]
    rfl
  have hstore (r : Slot) (d : Arm64.Reg) (hslot : writableSlot r = some d) :
      (valueTransfer D).check (running ++ [MOp.setReg r e] ++ [MOp.setPc nextPc])
          ⟨ty, ⟨pc, 0⟩⟩ post =
        (D.write ty d (wordLiteral v)).any (fun ty' => post ⟨ty', ⟨pc + 4#64, 0⟩⟩) := by
    change ((valueTransfer D).step ⟨ty, ⟨pc, 0⟩⟩ (.setReg r e)).any
      (fun q => ((valueTransfer D).step q (.setPc nextPc)).any post) = _
    simp only [valueTransfer, hslot, hv, Option.bind_some]
    cases D.write ty d (wordLiteral v) <;> rfl
  unfold checkValue IsaLowering.checkTransfer
  change (lower i).any _ = _
  rw [hl]
  cases rd with
  | xzr => rfl
  | sp => exact hstore .sp .sp rfl
  | gpr r =>
    by_cases hr : r = 31#5
    · simp only [write, writeSlot, hr, ↓reduceIte]
      rfl
    · simp only [write, writeSlot, hr, ↓reduceIte]
      exact hstore (.gpr r) (.gpr r) (by simp [writableSlot, hr])

theorem checkValue_adr (D : ValueDomain T) (pc : Word) (ty : T)
    (page : Bool) (rd : Arm64.Reg) (off : Word) (post : ValueFlow T → Bool) :
    checkValue D (.adr page rd off) pc ty post =
      let e := wordLiteral ((if page then pc &&& 0xfffffffffffff000#64 else pc) + off)
      match writeSlot rd with
      | none => post ⟨ty, ⟨pc + 4#64, 0⟩⟩
      | some _ => (D.write ty rd e).any (fun ty' => post ⟨ty', ⟨pc + 4#64, 0⟩⟩) := by
  let base : Exp := if page then .bin .and .pc (.lit 0xfffffffffffff000#64) else .pc
  exact checkValue_write D (.adr page rd off) pc ty rd (.bin .add base (.lit off))
    ((if page then pc &&& 0xfffffffffffff000#64 else pc) + off) post rfl (by cases page <;> rfl)

theorem checkValue_sound (D : ValueDomain T) (H : D.Sound ι holds) (P : Perm)
    {i : Arm64.Instr} {s : Arm64.State} {ty : T} {post : ValueFlow T → Bool}
    (hs : holds ty s) (hc : checkValue D i s.pc ty post = true) :
    ∃ t q, InstrOk P i s ∧ A64.exec i s = t ∧ t.pc = q.flow.pc ∧
      holds q.ty t ∧ post q = true := by
  obtain ⟨t, q, hp, he, ⟨u, hu, hupc, hv⟩, hpost⟩ :=
    Transfer.checkInstruction_sound isa (valueTransfer D) (valueTransfer_sound D H P)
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

end NoCompiler.A64.Lower
