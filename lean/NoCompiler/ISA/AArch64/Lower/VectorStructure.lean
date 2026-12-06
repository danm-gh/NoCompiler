import NoCompiler.ISA.AArch64.Lower.VectorAddress
import NoCompiler.ISA.AArch64.Lower.Replicate

namespace NoCompiler.A64.Lower

open Shared

def adjacentRegs : Nat → BitVec 5 → List (BitVec 5)
  | 0, _ => []
  | n + 1, v => v :: adjacentRegs n (v + 1#5)

theorem adjacentRegs_length (n : Nat) (v : BitVec 5) : (adjacentRegs n v).length = n := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih => simp [adjacentRegs, ih]

private theorem group_load (s : Arm64.State) (sz : Arm64.SimdMemSize) (a : Word)
    (n : Nat) (v : BitVec 5) :
    groupEffect false sz a s (adjacentRegs n v) = Arm64.simdLoadRegs sz s.mem n v a s := by
  induction n generalizing s a v with
  | zero => rfl
  | succ n ih =>
    simp only [adjacentRegs, groupEffect, Bool.false_eq_true, ↓reduceIte, ih]
    rfl

private theorem group_store (s : Arm64.State) (sz : Arm64.SimdMemSize) (a : Word)
    (n : Nat) (v : BitVec 5) :
    groupEffect true sz a s (adjacentRegs n v) = s.setMem (Arm64.simdStoreRegs sz s.readVReg128 n v a s.mem) := by
  induction n generalizing s a v with
  | zero => rfl
  | succ n ih =>
    simp only [adjacentRegs, groupEffect, ↓reduceIte, ih]
    rfl

def structureAddr (rn : Arm64.Reg) : Arm64.AddrMode := .Offset rn 0

def vectorStructure (load q : Bool) (n : Nat) (rn : Arm64.Reg) (post : Bool)
    (rm vt : BitVec 5) : List Op :=
  let sz := Arm64.SimdMemSize.ofQ q
  let total := n * sz.bytes
  vectorPrepare (!load) total (structureAddr rn) ++
    groupOps (!load) sz 0 (adjacentRegs n vt) ++
    [.setReg .addressTemp (.lit 0#64)] ++
    structureWriteback rn post rm total ++ [.setPc nextPc]

theorem structure_ea (s : Arm64.State) (rn : Arm64.Reg) :
    A64.ea s (structureAddr rn) = s.readReg64 rn := by
  simp [A64.ea, structureAddr, Arm64.evalAddrMode]

theorem structure_aligned (s : Arm64.State) (rn : Arm64.Reg) :
    Arm64.checkAddrSPAligned s (structureAddr rn) = Arm64.checkRegSPAligned s rn := rfl

def structureResult (s : Arm64.State) (load q : Bool) (n : Nat) (rn : Arm64.Reg)
    (post : Bool) (rm vt : BitVec 5) : Arm64.State :=
  let sz := Arm64.SimdMemSize.ofQ q
  (applyStructureWriteback (groupEffect (!load) sz (s.readReg64 rn) s (adjacentRegs n vt))
    s rn post rm (n * sz.bytes)).advancePC

theorem structure_exec (s : Arm64.State) (load q : Bool) (size : BitVec 2)
    (n : Nat) (rn : Arm64.Reg) (post : Bool) (rm vt : BitVec 5) :
    A64.exec (.simdLdSt1Multi load q size n rn post rm vt) s =
      if !Arm64.checkRegSPAligned s rn then s.setStatus (.Exception "SP alignment fault")
      else if !physicalPerm s.mem (!load) (s.readReg64 rn) (n * (Arm64.SimdMemSize.ofQ q).bytes) then
        s.setStatus (.Exception "permission fault")
      else structureResult s load q n rn post rm vt := by
  cases load <;> simp [A64.exec, Arm64.execInstWithSvc, structureResult, physicalPerm,
    group_load, group_store, applyStructureWriteback]
  all_goals cases post <;> rfl

theorem structure_status (s : Arm64.State) (load q : Bool) (size : BitVec 2)
    (n : Nat) (rn : Arm64.Reg) (post : Bool) (rm vt : BitVec 5) :
    (A64.exec (.simdLdSt1Multi load q size n rn post rm vt) s).status = .Running ↔
      s.status = .Running ∧
        vectorOk s (!load) (n * (Arm64.SimdMemSize.ofQ q).bytes) (structureAddr rn) = true := by
  rw [structure_exec]
  have hr : (structureResult s load q n rn post rm vt).status = s.status := by
    unfold structureResult applyStructureWriteback
    split
    · cases rn <;> exact groupStatus ..
    · exact groupStatus ..
  simp only [vectorOk, Bool.and_eq_true, structure_ea, structure_aligned]
  by_cases hs : Arm64.checkRegSPAligned s rn = true <;>
    by_cases hp : physicalPerm s.mem (!load) (s.readReg64 rn) (n * (Arm64.SimdMemSize.ofQ q).bytes) = true <;>
    simp [hs, hp, Arm64.State.setStatus, hr]

theorem run_vectorStructure (s : Arm64.State) (load q : Bool) (size : BitVec 2)
    (n : Nat) (rn : Arm64.Reg) (post : Bool) (rm vt : BitVec 5) :
    let sz := Arm64.SimdMemSize.ofQ q
    MOp.run sem (vectorStructure load q n rn post rm vt) (view s) =
      if vectorOk s (!load) (n * sz.bytes) (structureAddr rn) then
        (.ok (view (A64.exec (.simdLdSt1Multi load q size n rn post rm vt) s)),
          groupTrace (!load) sz (s.readReg64 rn) (adjacentRegs n vt))
      else (.fault, []) := by
  dsimp only
  simp only [vectorStructure, MOp.run_append, run_vectorPrepare, structure_ea]
  by_cases hp : vectorOk s (!load) (n * (Arm64.SimdMemSize.ofQ q).bytes) (structureAddr rn) = true
  · obtain ⟨hs, h⟩ := Bool.and_eq_true_iff.mp hp
    rw [structure_ea] at h
    rw [structure_aligned] at hs
    have h' := run_group (!load) (.ofQ q) (adjacentRegs n vt) s (s.readReg64 rn) 0
      (by simpa [adjacentRegs_length] using h)
    simp only [BitVec.add_zero] at h'
    have hw := run_structureWriteback
      (groupEffect (!load) (.ofQ q) (s.readReg64 rn) s (adjacentRegs n vt))
      s rn post rm (n * (Arm64.SimdMemSize.ofQ q).bytes)
      (fun r => groupReg (!load) (.ofQ q) (s.readReg64 rn) s (adjacentRegs n vt) r)
    simp only [hp, ↓reduceIte, seqR, List.nil_append, h', run_clear_address, hw, run_pc, List.append_nil]
    rw [structure_exec]
    simp only [hs, h, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rfl
  · simp only [hp, Bool.false_eq_true, ↓reduceIte, seqR]

theorem vectorStructure_perm (s : Arm64.State) (P : Perm) (load q : Bool)
    (size : BitVec 2) (n : Nat) (rn : Arm64.Reg) (post : Bool) (rm vt : BitVec 5) :
    InstrOk P (.simdLdSt1Multi load q size n rn post rm vt) s ↔
      ∀ e ∈ groupTrace (!load) (.ofQ q) (s.readReg64 rn) (adjacentRegs n vt), e.allowedBy P := by
  rw [← groupTrace_perm P (!load) (.ofQ q) (s.readReg64 rn) (adjacentRegs n vt), adjacentRegs_length]
  cases load <;> rfl

end NoCompiler.A64.Lower
