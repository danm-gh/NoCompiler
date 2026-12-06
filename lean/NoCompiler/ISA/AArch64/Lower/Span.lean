import NoCompiler.ISA.AArch64.Lower.Base

namespace NoCompiler.A64.Lower

open Shared

theorem add_offset (a : Word) (n k : Nat) :
    a + BitVec.ofNat 64 (n + k) = a + BitVec.ofNat 64 n + BitVec.ofNat 64 k := by
  rw [BitVec.ofNat_add, BitVec.add_assoc]

theorem range_split (P : Word → Prop) (a : Word) (n k : Nat) :
    (∀ i, i < n + k → P (a + BitVec.ofNat 64 i)) ↔
      (∀ i, i < n → P (a + BitVec.ofNat 64 i)) ∧
      (∀ j, j < k → P (a + BitVec.ofNat 64 n + BitVec.ofNat 64 j)) := by
  constructor
  · intro h
    exact ⟨fun i hi => h i (by omega), fun j hj => add_offset a n j ▸ h (n + j) (by omega)⟩
  · rintro ⟨h1, h2⟩ i hi
    by_cases h : i < n
    · exact h1 i h
    · have e : i = n + (i - n) := by omega
      rw [e, add_offset]
      exact h2 _ (by omega)

private theorem allPerm_split (m : Arm64.Memory) (p : Option Arm64.Perm → Bool)
    (a : Word) (n k : Nat) :
    m.allPerm p a (n + k) =
      (m.allPerm p a n && m.allPerm p (a + BitVec.ofNat 64 n) k) := by
  induction n generalizing a with
  | zero => simp [Arm64.Memory.allPerm]
  | succ n ih =>
    rw [show n + 1 + k = (n + k) + 1 by omega]
    simp only [Arm64.Memory.allPerm, ih, Bool.and_assoc]
    rw [show a + 1#64 + BitVec.ofNat 64 n = a + BitVec.ofNat 64 (n + 1) by
      rw [BitVec.ofNat_add]; bv_omega]

private theorem allNoLazyFree_split (m : Arm64.Memory) (a : Word) (n k : Nat) :
    m.allNoLazyFree a (n + k) =
      (m.allNoLazyFree a n && m.allNoLazyFree (a + BitVec.ofNat 64 n) k) := by
  induction n generalizing a with
  | zero => simp [Arm64.Memory.allNoLazyFree]
  | succ n ih =>
    rw [show n + 1 + k = (n + k) + 1 by omega]
    simp only [Arm64.Memory.allNoLazyFree, ih, Bool.and_assoc]
    rw [show a + 1#64 + BitVec.ofNat 64 n = a + BitVec.ofNat 64 (n + 1) by
      rw [BitVec.ofNat_add]; bv_omega]

theorem physical_split (m : Arm64.Memory) (wr : Bool) (a : Word) (n k : Nat) :
    physicalPerm m wr a (n + k) =
      (physicalPerm m wr a n && physicalPerm m wr (a + BitVec.ofNat 64 n) k) := by
  cases wr
  · simp [physicalPerm, Arm64.Memory.canRead, allPerm_split, allNoLazyFree_split,
      Bool.and_assoc, Bool.and_left_comm, Bool.and_comm]
  · exact allPerm_split m _ a n k

end NoCompiler.A64.Lower
