import NoCompiler.A64.Lower.AccessFlow

namespace NoCompiler.A64.Lower

open Shared Generic

/-- The next access consumes bytes at the current offset of the authorized span. -/
def groupTransfer (wr : Bool) (total : Nat) : Transfer 64 Slot Opaque Nat where
  step off
    | .load d size a =>
      if wr = false ∧ d ≠ .addressTemp ∧ a = atOffset off ∧
          size.align = 1 ∧ off + size.bytes ≤ total then some (off + size.bytes) else none
    | .store size a _ =>
      if wr = true ∧ a = atOffset off ∧ size.align = 1 ∧ off + size.bytes ≤ total
      then some (off + size.bytes) else none
    | .setReg d _ => if d ≠ .addressTemp then some off else none
    | .opaque (.packVector ..) dst _ => if dst = [] then some off else none
    | .opaque (.splitVector _) dst args =>
      if dst = [.scratch, .pairSecond] ∧ args = [] then some off else none
    | _ => none
  assume off _ _ := some off

private def groupHolds (wr : Bool) (base : Word) (total : Nat) (_ : Nat)
    (m : MState 64 Slot Arm64.State) : Prop :=
  m.reg .addressTemp = base ∧ physicalPerm m.aux.mem wr base total = true

private theorem metadata_perm (m : Arm64.Memory) (a : Word) (n : Nat) (x : Word) :
    (storeMetadata m a n).perm x = m.perm x := by
  induction n generalizing m a with
  | zero => rfl
  | succ n ih => rw [storeMetadata, ih, perm_write_byte]

private theorem metadata_write (m : Arm64.Memory) (a : Word) (n : Nat) (x : Word) (k : Nat) :
    (storeMetadata m a n).canWrite x k = m.canWrite x k := by
  unfold Arm64.Memory.canWrite
  induction k generalizing x with
  | zero => rfl
  | succ k ih => simp only [Arm64.Memory.allPerm, metadata_perm, ih]

private theorem subspan_physical {m : Arm64.Memory} {wr : Bool} {base : Word} {total off bytes : Nat}
    (h : physicalPerm m wr base total = true) (hb : off + bytes ≤ total) :
    physicalPerm m wr (base + BitVec.ofNat 64 off) bytes = true := by
  rw [show total = off + (bytes + (total - (off + bytes))) by omega, physical_split,
    physical_split] at h
  exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).2).1

private theorem subspan_allowed {p : Word → Prop} {base : Word} {total off bytes : Nat}
    (h : ∀ j < total, p (base + BitVec.ofNat 64 j)) (hb : off + bytes ≤ total) :
    ∀ j < bytes, p ((base + BitVec.ofNat 64 off) + BitVec.ofNat 64 j) :=
  fun j hj => add_offset base off j ▸ h (off + j) (by omega)

private theorem eval_offset (m : MState 64 Slot Arm64.State) {base : Word}
    (h : m.reg .addressTemp = base) (off : Nat) :
    (atOffset off).eval m = base + BitVec.ofNat 64 off := by
  simp [atOffset, VExp.eval, BinOp.eval, h]

theorem groupTransfer_sound (wr : Bool) (base : Word) (total : Nat) (P : Perm)
    (hp : if wr then P.canWrite base total else P.canRead base total) :
    Transfer.Sound (groupTransfer wr total) sem P (groupHolds wr base total) := by
  constructor
  · intro off off' op m he hm
    obtain ⟨ha, hphys⟩ := hm
    cases op <;> simp only [groupTransfer] at he <;> try contradiction
    case load d size a =>
      split at he
      · rename_i h
        obtain ⟨rfl, hd, rfl, hal, hb⟩ := h
        cases he
        have hr : sem.accessOk m.aux false (base + BitVec.ofNat 64 off) size.bytes = true :=
          subspan_physical hphys hb
        let ea := base + BitVec.ofNat 64 off
        refine ⟨m.setReg d (Shared.loadVal m.mem size ea), [.rd ea size.bytes],
          ?_, ⟨?_, hphys⟩, ?_⟩
        · simp [MOp.step, eval_offset m ha, hal, hr, ea, Nat.mod_one]
        · simp [MState.setReg, Ne.symm hd, ha]
        · simpa [Ev.allowedBy, Perm.canRead, ea] using
            (subspan_allowed (p := P.readable) hp hb)
      · contradiction
    case store size a e =>
      split at he
      · rename_i h
        obtain ⟨rfl, rfl, hal, hb⟩ := h
        cases he
        have hr : sem.accessOk m.aux true (base + BitVec.ofNat 64 off) size.bytes = true :=
          subspan_physical hphys hb
        let ea := base + BitVec.ofNat 64 off
        let t := { m with
          mem := writeLE m.mem ea (e.eval m).toNat size.bytes
          aux := sem.storeAux m.aux ea size.bytes }
        refine ⟨t, [.wr ea size.bytes], ?_, ⟨ha, ?_⟩, ?_⟩
        · simp [MOp.step, eval_offset m ha, hal, hr, ea, t, Nat.mod_one]
        · change (storeMetadata m.aux.mem (base + BitVec.ofNat 64 off) size.bytes).canWrite base total = true
          rw [metadata_write]
          exact hphys
        · simpa [Ev.allowedBy, Perm.canWrite, ea] using
            (subspan_allowed (p := P.writable) hp hb)
      · contradiction
    case setReg d e =>
      split at he
      · rename_i hd
        cases he
        exact ⟨_, [], rfl, ⟨by simp [MState.setReg, Ne.symm hd, ha], hphys⟩, by simp⟩
      · contradiction
    case «opaque» cmd ds args =>
      cases cmd <;> try contradiction
      case packVector wide vt =>
        change (if ds = [] then some off else none) = some off' at he
        split at he
        · rename_i h
          subst ds
          cases he
          exact ⟨_, [], rfl, ⟨ha, hphys⟩, by simp⟩
        · contradiction
      case splitVector vt =>
        change (if ds = [.scratch, .pairSecond] ∧ args = [] then some off else none) = some off' at he
        split at he
        · rename_i h
          obtain ⟨rfl, rfl⟩ := h
          cases he
          exact ⟨_, [], rfl, ⟨ha, hphys⟩, by simp⟩
        · contradiction
  · intro off c m hm
    exact ⟨off, rfl, hm⟩

def checkGroup (wr : Bool) (sz : Arm64.SimdMemSize) (vs : List (BitVec 5)) : Bool :=
  let total := vs.length * sz.bytes
  (groupTransfer wr total).check (groupOps wr sz 0 vs) 0 (· == total)

theorem checkGroup_sound (s : Arm64.State) (P : Perm)
    (wr : Bool) (sz : Arm64.SimdMemSize) (base : Word) (vs : List (BitVec 5))
    (hc : checkGroup wr sz vs = true)
    (hh : physicalPerm s.mem wr base (vs.length * sz.bytes) = true)
    (hp : if wr then P.canWrite base (vs.length * sz.bytes)
          else P.canRead base (vs.length * sz.bytes)) :
    ∀ e ∈ groupTrace wr sz base vs, e.allowedBy P := by
  have hmem : (addressView s base).aux.mem = eraseBytes s.mem := rfl
  have hphys : physicalPerm (addressView s base).aux.mem wr base (vs.length * sz.bytes) = true := by
    rw [hmem]
    cases wr <;> simpa [physicalPerm] using hh
  have hinit : groupHolds wr base (vs.length * sz.bytes) 0 (addressView s base) :=
    ⟨by simp [addressView, MState.setReg], hphys⟩
  obtain ⟨_, es, _, he, _, _, hallowed⟩ :=
    Transfer.check_sound (groupTransfer_sound wr base (vs.length * sz.bytes) P hp) hinit hc
  have hexact := run_group wr sz vs s base 0 (by simpa using hh)
  simp only [BitVec.add_zero] at hexact
  rw [hexact] at he
  cases he
  exact hallowed

def checkVectorMemory (pc : Word) : Arm64.Instr → Bool
  | .ldrSimd sz v _ => checkGroup false sz [v]
  | .strSimd sz v _ => checkGroup true sz [v]
  | .ldpSimd sz v1 v2 _ => checkGroup false sz [v1, v2]
  | .stpSimd sz v1 v2 _ => checkGroup true sz [v1, v2]
  | .simdLd1r q size rn post rm vt => checkReplicate pc q size rn post rm vt
  | .simdLdSt1Multi load q _ n _ _ _ v =>
    checkGroup (!load) (Arm64.SimdMemSize.ofQ q) (adjacentRegs n v)
  | _ => true

theorem vectorAccess_sound {i : Arm64.Instr} {s : Arm64.State} (hr : s.status = .Running)
    (P : Perm) {ops : List Op} {t : MState 64 Slot Arm64.State} {es : List (Ev 64)}
    (hl : lower i = some (running ++ ops))
    (hx : MOp.run sem ops (view s) = (.ok t, es))
    (ha : ∀ e ∈ es, e.allowedBy P) :
    InstrOk P i s ∧ (A64.exec i s).status = .Running := by
  have hrun : MOp.run sem (running ++ ops) (view s) = (.ok t, es) := by
    rw [running_run, ite_eq_left hr, hx]
  have hfst : (isa.runAt i (running ++ ops) s).1 = .ok t := congrArg Prod.fst hrun
  have hok := (isa.lower_access_ok P hl hfst).mpr (by
    change ∀ e ∈ (MOp.run sem (running ++ ops) (view s)).2, e.allowedBy P
    rw [hrun]
    exact ha)
  have he := isa.exec_of_run_ok hl hfst
  change execute i s = some (unview t) at he
  unfold execute at he
  split at he
  · rename_i hrun
    exact ⟨hok, hrun.2⟩
  · contradiction

theorem checkedVectorBlock {i : Arm64.Instr} {s : Arm64.State}
    (hs : s.status = .Running) (P : Perm) (wr : Bool) (sz : Arm64.SimdMemSize)
    (vs : List (BitVec 5)) (addr : Arm64.AddrMode)
    (hl : lower i = some (running ++ vectorBlock wr sz vs addr))
    (hc : checkGroup wr sz vs = true)
    (hsp : Arm64.checkAddrSPAligned s addr = true)
    (hm : physicalPerm s.mem wr (A64.ea s addr) (vs.length * sz.bytes) = true)
    (hp : if wr then P.canWrite (A64.ea s addr) (vs.length * sz.bytes)
          else P.canRead (A64.ea s addr) (vs.length * sz.bytes)) :
    InstrOk P i s ∧ (A64.exec i s).status = .Running := by
  have hv : vectorOk s wr (vs.length * sz.bytes) addr = true := by
    simp [vectorOk, hsp, hm]
  have hx := run_vectorBlock s wr sz vs addr
  rw [ite_eq_left hv] at hx
  exact vectorAccess_sound hs P hl hx (checkGroup_sound s P wr sz (A64.ea s addr) vs hc hm hp)

theorem checkedVectorStructure {s : Arm64.State} (hs : s.status = .Running) (P : Perm)
    (load q : Bool) (size : BitVec 2) (n : Nat) (rn : Arm64.Reg) (post : Bool) (rm vt : BitVec 5)
    (hc : checkGroup (!load) (Arm64.SimdMemSize.ofQ q) (adjacentRegs n vt) = true)
    (hsp : Arm64.checkRegSPAligned s rn = true)
    (hm : physicalPerm s.mem (!load) (s.readReg64 rn) (n * (Arm64.SimdMemSize.ofQ q).bytes) = true)
    (hp : if !load then P.canWrite (s.readReg64 rn) (n * (Arm64.SimdMemSize.ofQ q).bytes)
          else P.canRead (s.readReg64 rn) (n * (Arm64.SimdMemSize.ofQ q).bytes)) :
    InstrOk P (.simdLdSt1Multi load q size n rn post rm vt) s ∧
      (A64.exec (.simdLdSt1Multi load q size n rn post rm vt) s).status = .Running := by
  have hv : vectorOk s (!load) (n * (Arm64.SimdMemSize.ofQ q).bytes) (structureAddr rn) = true := by
    simp [vectorOk, structure_ea, structure_aligned, hsp, hm]
  have hx := run_vectorStructure s load q size n rn post rm vt
  dsimp only at hx
  rw [ite_eq_left hv] at hx
  exact vectorAccess_sound hs P rfl hx
    (checkGroup_sound s P _ _ _ _ hc (by simpa [adjacentRegs_length] using hm)
      (by simpa [adjacentRegs_length] using hp))

end NoCompiler.A64.Lower
