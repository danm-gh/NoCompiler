import NoCompiler.ISA.AArch64.Lower.Flow

namespace NoCompiler.A64.Lower

open Shared Generic

structure AccessFlow where
  flow : Flow
  accessed : Bool := false

private def supportsAddress (addr : Arm64.AddrMode) (a : Exp) : Prop :=
  a = (address addr).1 ∨ (addr = structureAddr addr.baseReg ∧ a = read addr.baseReg)

private instance (addr : Arm64.AddrMode) (a : Exp) : Decidable (supportsAddress addr a) :=
  inferInstanceAs (Decidable (_ ∨ (_ ∧ _)))

/-- Check one access to the authorized range, followed by scalar commits. Before the
access, only the running-state temporary and PC may change. -/
def accessTransfer (wr : Bool) (acc : Shared.Access) (addr : Arm64.AddrMode) : Transfer 64 Slot Opaque AccessFlow where
  step q op :=
    if q.accessed then
      match op with
      | .setReg .. | .setPc .. | .opaque (.replicate ..) [] _ => some q
      | _ => none
    else
      let plain := (flowTransfer.step q.flow op).map (fun flow => ⟨flow, false⟩)
      match op with
      | .guard c => if c = spAligned addr.baseReg then some q else plain
      | .load _ width a =>
        if wr = false ∧ width = acc ∧ supportsAddress addr a then some { q with accessed := true } else none
      | .store width a _ =>
        if wr = true ∧ width = acc ∧ a = (address addr).1 then some { q with accessed := true } else none
      | _ => plain
  assume q _ _ := some q

private def accessHolds (s : Arm64.State) (q : AccessFlow) (m : MState 64 Slot Arm64.State) : Prop :=
  q.accessed = false → m = flowView s q.flow

private theorem flow_readReg (s : Arm64.State) (q : Flow) (r : Arm64.Reg) :
    (read r).eval (flowView s q) = s.readReg64 r := by
  change (read r).eval ((view (s.setPC q.pc)).setReg .scratch q.scratch) = _
  rw [eval_read_scratch]
  cases r <;> rfl

private theorem flow_spAligned (s : Arm64.State) (q : Flow) (r : Arm64.Reg) :
    (spAligned r).eval (flowView s q) = Arm64.checkRegSPAligned s r := by
  cases r <;> simp [spAligned, CExp.eval, VExp.eval, BinOp.eval, read, flowView, MState.setReg,
    Arm64.checkRegSPAligned, Arm64.State.spAligned, view] <;> rfl

private theorem flow_address (s : Arm64.State) (q : Flow) (addr : Arm64.AddrMode) :
    (address addr).1.eval (flowView s q) = A64.ea s addr := by
  cases addr <;> simp [address, A64.ea, Arm64.evalAddrMode, baseOffset, VExp.eval, BinOp.eval,
    flow_readReg, eval_extendShift_raw]

private theorem flow_loadAddress (s : Arm64.State) (q : Flow) (addr : Arm64.AddrMode)
    (a : Exp) (h : supportsAddress addr a) : a.eval (flowView s q) = A64.ea s addr := by
  rcases h with rfl | ⟨h, rfl⟩
  · exact flow_address s q addr
  · rw [flow_readReg, show A64.ea s addr = A64.ea s (structureAddr addr.baseReg) by rw [← h],
      structure_ea]

theorem accessTransfer_sound (s : Arm64.State) (hs : s.status = .Running) (P : Perm)
    (wr : Bool) (acc : Shared.Access) (addr : Arm64.AddrMode) (hsp : Arm64.checkAddrSPAligned s addr = true)
    (hphys : physicalPerm s.mem wr (A64.ea s addr) acc.bytes = true)
    (ha : (A64.ea s addr).toNat % acc.align = 0)
    (hp : if wr then P.canWrite (A64.ea s addr) acc.bytes else P.canRead (A64.ea s addr) acc.bytes) :
    Transfer.Sound (accessTransfer wr acc addr) sem P (accessHolds s) := by
  constructor
  · intro q q' op m hstep hm
    cases hq : q.accessed
    · have he := hm hq
      subst m
      have keep {flow' : Flow} (hf : flowTransfer.step q.flow op = some flow') :
          ∃ m es, MOp.step sem (flowView s q.flow) op = (.ok m, es) ∧
            accessHolds s ⟨flow', false⟩ m ∧ ∀ e ∈ es, e.allowedBy P := by
        obtain ⟨m, es, hstep, hv, ht⟩ := (flowTransfer_sound s hs P).step hf rfl
        exact ⟨m, es, hstep, fun _ => hv, ht⟩
      cases op
      case guard c =>
        simp only [accessTransfer, hq, Bool.false_eq_true, ↓reduceIte] at hstep
        split at hstep
        · rename_i he
          subst c
          cases hstep
          refine ⟨_, [], ?_, fun _ => rfl, by simp⟩
          simp only [MOp.step, flow_spAligned, Arm64.checkAddrSPAligned] at hsp ⊢
          simp [hsp]
        · obtain ⟨flow', hf, rfl⟩ := Option.map_eq_some_iff.mp hstep
          exact keep hf
      case load d size a =>
        simp only [accessTransfer, hq, Bool.false_eq_true, ↓reduceIte] at hstep
        split at hstep
        · rename_i hin
          rcases hin with ⟨hwr, hsize, haddr⟩
          subst wr size
          have hea := flow_loadAddress s q.flow addr a haddr
          cases hstep
          have hread : sem.accessOk (flowView s q.flow).aux false (A64.ea s addr) acc.bytes = true :=
            (erase_canRead s.mem _ _).trans hphys
          let m := flowView s q.flow
          let v := Shared.loadVal m.mem acc (A64.ea s addr)
          refine ⟨m.setReg d v, [.rd (A64.ea s addr) acc.bytes], ?_, by simp [accessHolds], ?_⟩
          · simp [MOp.step, hea, hread, ha, m, v]
          · simpa [Ev.allowedBy] using hp
        · contradiction
      case store size a e =>
        simp only [accessTransfer, hq, Bool.false_eq_true, ↓reduceIte] at hstep
        split at hstep
        · rename_i hin
          rcases hin with ⟨hwr, hsize, haddr⟩
          subst wr size a
          cases hstep
          let m := flowView s q.flow
          have hwrite : sem.accessOk m.aux true (A64.ea s addr) acc.bytes = true :=
            (erase_canWrite s.mem _ _).trans hphys
          let t := { m with
            mem := writeLE m.mem (A64.ea s addr) (e.eval m).toNat acc.bytes
            aux := sem.storeAux m.aux (A64.ea s addr) acc.bytes }
          dsimp only [m] at hwrite
          refine ⟨t, [.wr (A64.ea s addr) acc.bytes], ?_, by simp [accessHolds], ?_⟩
          · simp [MOp.step, flow_address, hwrite, ha, t, m]
          · simpa [Ev.allowedBy] using hp
        · contradiction
      all_goals
        simp only [accessTransfer, hq, Bool.false_eq_true, ↓reduceIte] at hstep
        obtain ⟨flow', hf, rfl⟩ := Option.map_eq_some_iff.mp hstep
        exact keep hf
    · have finish {op : Op} {m' : MState 64 Slot Arm64.State}
          (he : MOp.step sem m op = (.ok m', [])) :
          ∃ t es, MOp.step sem m op = (.ok t, es) ∧
            accessHolds s q t ∧ ∀ e ∈ es, e.allowedBy P :=
        ⟨m', [], he, by simp [accessHolds, hq], by simp⟩
      cases op <;> simp only [accessTransfer, hq, ↓reduceIte, Option.some.injEq] at hstep <;> try contradiction
      case «opaque» cmd dst args =>
        cases cmd <;> try contradiction
        case replicate =>
          cases dst <;> try contradiction
          cases hstep
          exact finish rfl
      all_goals subst q'
      all_goals exact finish rfl
  · intro q c m hm
    exact ⟨q, rfl, hm⟩

def checkAccess (i : Arm64.Instr) (pc : Word) (wr : Bool) (acc : Shared.Access) (addr : Arm64.AddrMode) : Bool :=
  isa.checkTransfer i (fun ops => (accessTransfer wr acc addr).check ops ⟨⟨pc, 0⟩, false⟩ (·.accessed))

theorem checkAccess_sound {s : Arm64.State} (hs : s.status = .Running) (P : Perm)
    {i : Arm64.Instr} {wr : Bool} {acc : Shared.Access} {addr : Arm64.AddrMode}
    (hc : checkAccess i s.pc wr acc addr = true) (hsp : Arm64.checkAddrSPAligned s addr = true)
    (hphys : physicalPerm s.mem wr (A64.ea s addr) acc.bytes = true)
    (ha : (A64.ea s addr).toNat % acc.align = 0)
    (hp : if wr then P.canWrite (A64.ea s addr) acc.bytes else P.canRead (A64.ea s addr) acc.bytes) :
    InstrOk P i s ∧ (A64.exec i s).status = .Running := by
  have hi : accessHolds s ⟨⟨s.pc, 0⟩, false⟩ (view s) := fun _ => (flowStart s).symm
  obtain ⟨t, _, hok, he, _, _⟩ := Transfer.checkInstruction_sound isa (accessTransfer wr acc addr)
    (accessTransfer_sound s hs P wr acc addr hsp hphys ha hp) hi hc
  change execute i s = some t at he
  unfold execute at he
  split at he
  · rename_i hrun
    exact ⟨hok, hrun.2⟩
  · contradiction

def checkReplicate (pc : Word) (q : Bool) (size : BitVec 2) (rn : Arm64.Reg)
    (post : Bool) (rm vt : BitVec 5) : Bool :=
  checkAccess (.simdLd1r q size rn post rm vt) pc false
    (accessSize (.ofBits size)) (structureAddr rn)

theorem checkedReplicate {s : Arm64.State} (hs : s.status = .Running) (P : Perm)
    (q : Bool) (size : BitVec 2) (rn : Arm64.Reg) (post : Bool) (rm vt : BitVec 5)
    (hc : checkReplicate s.pc q size rn post rm vt = true)
    (hsp : Arm64.checkRegSPAligned s rn = true)
    (hm : s.mem.canRead (s.readReg64 rn) (Arm64.MemWidth.ofBits size).bytes = true)
    (hp : P.canRead (s.readReg64 rn) (Arm64.MemWidth.ofBits size).bytes) :
    InstrOk P (.simdLd1r q size rn post rm vt) s ∧
      (A64.exec (.simdLd1r q size rn post rm vt) s).status = .Running := by
  have hpc : checkAccess (.simdLd1r q size rn post rm vt) s.pc false
      (accessSize (.ofBits size)) (structureAddr rn) = true := hc
  exact checkAccess_sound hs P hpc hsp
    (by simpa [structure_ea, accessSize, physicalPerm] using hm)
    (by simp [accessSize, Nat.mod_one])
    (by simpa [structure_ea, accessSize] using hp)

end NoCompiler.A64.Lower
