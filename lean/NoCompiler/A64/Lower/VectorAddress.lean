import NoCompiler.A64.Lower.VectorGroup

namespace NoCompiler.A64.Lower

open Shared

theorem groupReg (write : Bool) (sz : Arm64.SimdMemSize) (a : Word) (s : Arm64.State)
    (vs : List (BitVec 5)) (r : Arm64.Reg) :
    (groupEffect write sz a s vs).readReg64 r = s.readReg64 r := by
  induction vs generalizing a s with
  | nil => rfl
  | cons v vs ih =>
    simp only [groupEffect, ih]
    cases write <;> cases r <;> rfl

theorem groupAddr (write : Bool) (sz : Arm64.SimdMemSize) (a : Word) (s : Arm64.State)
    (vs : List (BitVec 5)) (addr : Arm64.AddrMode) :
    Arm64.evalAddrMode (groupEffect write sz a s vs) addr = Arm64.evalAddrMode s addr := by
  cases addr <;> simp only [Arm64.evalAddrMode, groupReg]

theorem groupStatus (write : Bool) (sz : Arm64.SimdMemSize) (a : Word) (s : Arm64.State)
    (vs : List (BitVec 5)) : (groupEffect write sz a s vs).status = s.status := by
  induction vs generalizing a s with
  | nil => rfl
  | cons v vs ih => cases write <;> simp only [groupEffect, ↓reduceIte, Bool.false_eq_true, ih] <;> rfl

theorem groupWrite (write : Bool) (sz : Arm64.SimdMemSize) (a : Word) (s : Arm64.State)
    (vs : List (BitVec 5)) (r : Arm64.Reg) (x : Word) :
    groupEffect write sz a (s.writeReg64 r x) vs =
      (groupEffect write sz a s vs).writeReg64 r x := by
  induction vs generalizing a s with
  | nil => rfl
  | cons v vs ih =>
    cases write <;> simp only [groupEffect, ↓reduceIte, Bool.false_eq_true]
    all_goals
      have hc : ∀ m : Arm64.Memory, (s.writeReg64 r x).setMem m = (s.setMem m).writeReg64 r x := by
        cases r <;> intro m <;> rfl
      first
      | rw [show (s.writeReg64 r x).writeVReg128 v ((s.writeReg64 r x).mem.readSimdSized sz a) =
            (s.writeVReg128 v (s.mem.readSimdSized sz a)).writeReg64 r x by cases r <;> rfl, ih]
      | rw [show (s.writeReg64 r x).mem.writeSimdSized sz a ((s.writeReg64 r x).readVReg128 v) =
            s.mem.writeSimdSized sz a (s.readVReg128 v) by cases r <;> rfl, hc, ih]

def vectorBlock (write : Bool) (sz : Arm64.SimdMemSize)
    (vs : List (BitVec 5)) (addr : Arm64.AddrMode) : List Op :=
  vectorPrepare write (vs.length * sz.bytes) addr ++
    groupOps write sz 0 vs ++
    [.setReg .addressTemp (.lit 0#64)] ++ writeback addr ++ [.setPc nextPc]

def blockResult (s : Arm64.State) (write : Bool) (sz : Arm64.SimdMemSize)
    (vs : List (BitVec 5)) (addr : Arm64.AddrMode) : Arm64.State :=
  (applyWriteback (groupEffect write sz (A64.ea s addr) s vs) (Arm64.evalAddrMode s addr).2).advancePC

theorem run_vectorBlock (s : Arm64.State) (write : Bool) (sz : Arm64.SimdMemSize)
    (vs : List (BitVec 5)) (addr : Arm64.AddrMode) :
    MOp.run sem (vectorBlock write sz vs addr) (view s) =
      if vectorOk s write (vs.length * sz.bytes) addr then
        (.ok (view (blockResult s write sz vs addr)), groupTrace write sz (A64.ea s addr) vs)
      else (.fault, []) := by
  simp only [vectorBlock, MOp.run_append, run_vectorPrepare]
  by_cases hp : vectorOk s write (vs.length * sz.bytes) addr = true
  · have h := Bool.and_eq_true_iff.mp hp |>.2
    have h' := run_group write sz vs s (A64.ea s addr) 0 (by simpa using h)
    simp only [BitVec.add_zero] at h'
    simp only [hp, ↓reduceIte, seqR, List.nil_append]
    rw [h']
    simp only [run_clear_address, run_writeback, groupAddr]
    rw [run_pc]
    simp only [List.append_nil]
    rfl
  · simp [hp, seqR]


theorem blockStatus (s : Arm64.State) (write : Bool) (sz : Arm64.SimdMemSize)
    (vs : List (BitVec 5)) (addr : Arm64.AddrMode) :
    (blockResult s write sz vs addr).status = s.status := by
  unfold blockResult applyWriteback
  split
  · exact groupStatus ..
  · rename_i h r v e
    cases r <;> exact groupStatus ..

private theorem block_load_writeback (s : Arm64.State) (sz : Arm64.SimdMemSize)
    (vs : List (BitVec 5)) (addr : Arm64.AddrMode) :
    blockResult s false sz vs addr =
      (groupEffect false sz (A64.ea s addr)
        (applyWriteback s (Arm64.evalAddrMode s addr).2) vs).advancePC := by
  unfold blockResult applyWriteback
  split
  · rfl
  · rw [groupWrite]

def vectorInstr (write pair : Bool) (sz : Arm64.SimdMemSize) (v1 v2 : BitVec 5)
    (addr : Arm64.AddrMode) : Arm64.Instr :=
  if pair then (if write then .stpSimd sz v1 v2 addr else .ldpSimd sz v1 v2 addr)
  else (if write then .strSimd sz v1 addr else .ldrSimd sz v1 addr)

def vectorRegs (pair : Bool) (v1 v2 : BitVec 5) : List (BitVec 5) :=
  if pair then [v1, v2] else [v1]

theorem vectorInstr_exec (s : Arm64.State) (write pair : Bool) (sz : Arm64.SimdMemSize)
    (v1 v2 : BitVec 5) (addr : Arm64.AddrMode) :
    A64.exec (vectorInstr write pair sz v1 v2 addr) s =
      if !Arm64.checkAddrSPAligned s addr then s.setStatus (.Exception "SP alignment fault")
      else if !physicalPerm s.mem write (A64.ea s addr) ((vectorRegs pair v1 v2).length * sz.bytes) then
        s.setStatus (.Exception "permission fault")
      else blockResult s write sz (vectorRegs pair v1 v2) addr := by
  have he : (Arm64.evalAddrMode s addr).1 = A64.ea s addr := rfl
  have hm : (2 : Nat) * sz.bytes = sz.bytes + sz.bytes := by omega
  cases pair <;> cases write <;>
    simp only [vectorInstr, vectorRegs, A64.exec, Arm64.execInstWithSvc, Bool.false_eq_true,
      ↓reduceIte, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.one_mul, he, hm, physical_split]
  all_goals first | rw [block_load_writeback] | unfold blockResult
  all_goals
    simp only [groupEffect, Bool.false_eq_true, ↓reduceIte, physicalPerm]
    cases hwb : (Arm64.evalAddrMode s addr).2 with
    | none => cases sz <;> rfl
    | some wb =>
      obtain ⟨r, x⟩ := wb
      cases r <;> cases sz <;> rfl

theorem vectorInstr_status (s : Arm64.State) (write pair : Bool) (sz : Arm64.SimdMemSize)
    (v1 v2 : BitVec 5) (addr : Arm64.AddrMode) :
    (A64.exec (vectorInstr write pair sz v1 v2 addr) s).status = .Running ↔
      s.status = .Running ∧ vectorOk s write ((vectorRegs pair v1 v2).length * sz.bytes) addr = true := by
  rw [vectorInstr_exec]
  simp only [vectorOk, Bool.and_eq_true]
  by_cases hs : Arm64.checkAddrSPAligned s addr = true <;>
    by_cases hp : physicalPerm s.mem write (A64.ea s addr) ((vectorRegs pair v1 v2).length * sz.bytes) = true <;>
    simp [hs, hp, Arm64.State.setStatus, blockStatus]

theorem run_vectorInstr (s : Arm64.State) (write pair : Bool) (sz : Arm64.SimdMemSize)
    (v1 v2 : BitVec 5) (addr : Arm64.AddrMode) :
    let vs := vectorRegs pair v1 v2
    MOp.run sem (vectorBlock write sz vs addr) (view s) =
      if vectorOk s write (vs.length * sz.bytes) addr then
        (.ok (view (A64.exec (vectorInstr write pair sz v1 v2 addr) s)), groupTrace write sz (A64.ea s addr) vs)
      else (.fault, []) := by
  dsimp only
  rw [run_vectorBlock, vectorInstr_exec]
  by_cases h : vectorOk s write ((vectorRegs pair v1 v2).length * sz.bytes) addr = true
  · obtain ⟨hs, hp⟩ := Bool.and_eq_true_iff.mp h
    simp [h, hs, hp]
  · simp [h]

theorem vectorInstr_perm (s : Arm64.State) (P : Perm) (write pair : Bool)
    (sz : Arm64.SimdMemSize) (v1 v2 : BitVec 5) (addr : Arm64.AddrMode) :
    InstrOk P (vectorInstr write pair sz v1 v2 addr) s ↔
      ∀ e ∈ groupTrace write sz (A64.ea s addr) (vectorRegs pair v1 v2), e.allowedBy P := by
  cases pair <;> cases write
  · change P.canRead (A64.ea s addr) sz.bytes ↔ ∀ e ∈ groupTrace false sz (A64.ea s addr) [v1], e.allowedBy P
    have h := groupTrace_perm P false sz (A64.ea s addr) [v1]
    change P.canRead (A64.ea s addr) (1 * sz.bytes) ↔ _ at h
    rw [Nat.one_mul] at h
    exact h
  · change P.canWrite (A64.ea s addr) sz.bytes ↔ ∀ e ∈ groupTrace true sz (A64.ea s addr) [v1], e.allowedBy P
    have h := groupTrace_perm P true sz (A64.ea s addr) [v1]
    change P.canWrite (A64.ea s addr) (1 * sz.bytes) ↔ _ at h
    rw [Nat.one_mul] at h
    exact h
  · exact groupTrace_perm P false sz (A64.ea s addr) [v1, v2]
  · exact groupTrace_perm P true sz (A64.ea s addr) [v1, v2]

end NoCompiler.A64.Lower
