import NoCompiler.Shared.MOp
import NoCompiler.ISA.AArch64.Rel.Lemmas

namespace NoCompiler.A64.Lower

open Shared

def accessSize (size : Arm64.MemWidth) (signed : Bool := false) : Shared.Access :=
  { bytes := size.bytes, signed := signed }

theorem loadVal_readSized (m : Arm64.Memory) (a : Word) (size : Arm64.MemWidth) (signed : Bool) :
    Shared.loadVal (A64.Rel.view m) (accessSize size signed) a = m.readSized size signed a := by
  cases size <;> cases signed <;>
    simp only [Shared.loadVal, accessSize, Arm64.Memory.readSized, Arm64.MemWidth.bytes,
      A64.Rel.readLE_view1, A64.Rel.readLE_view2, A64.Rel.readLE_view4, A64.Rel.readLE_view8,
      ↓reduceIte, Bool.false_eq_true, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.signExtend_eq] <;> rfl

/-- Native permission checks do not inspect stored byte values. -/
def eraseBytes (m : Arm64.Memory) : Arm64.Memory :=
  ⟨fun a => (m.cells a).map fun (p, _) => (p, 0)⟩

def restoreBytes (m : Arm64.Memory) (bytes : Word → Byte) : Arm64.Memory :=
  ⟨fun a => (m.cells a).map fun (p, _) => (p, bytes a)⟩

theorem restore_erase (m : Arm64.Memory) :
    restoreBytes (eraseBytes m) (A64.Rel.view m) = m := by
  cases m with
  | mk cells =>
    unfold restoreBytes
    congr 1
    funext a
    cases h : cells a with
    | none => simp [eraseBytes, A64.Rel.view, Arm64.Memory.read8, h]
    | some c =>
      cases c
      simp [eraseBytes, A64.Rel.view, Arm64.Memory.read8, h]

theorem erase_perm (m : Arm64.Memory) (a : Word) : (eraseBytes m).perm a = m.perm a := by
  unfold eraseBytes Arm64.Memory.perm
  cases h : m.cells a with
  | none => simp [h]
  | some c =>
    rcases c with ⟨p, b⟩
    cases p <;> simp [h]

theorem erase_lazyFree (m : Arm64.Memory) (a : Word) :
    (eraseBytes m).isLazyFree a = m.isLazyFree a := by
  unfold eraseBytes Arm64.Memory.isLazyFree
  cases h : m.cells a with
  | none => simp [h]
  | some c =>
    rcases c with ⟨p, b⟩
    cases p <;> simp [h]

private theorem erase_allPerm (m : Arm64.Memory) (p : Option Arm64.Perm → Bool)
    (a : Word) (n : Nat) : (eraseBytes m).allPerm p a n = m.allPerm p a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => simp only [Arm64.Memory.allPerm, erase_perm, ih]

private theorem erase_allNoLazyFree (m : Arm64.Memory) (a : Word) (n : Nat) :
    (eraseBytes m).allNoLazyFree a n = m.allNoLazyFree a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => simp only [Arm64.Memory.allNoLazyFree, erase_lazyFree, ih]

@[simp] theorem erase_canRead (m : Arm64.Memory) (a : Word) (n : Nat) :
    (eraseBytes m).canRead a n = m.canRead a n := by
  simp [Arm64.Memory.canRead, erase_allPerm, erase_allNoLazyFree]

@[simp] theorem erase_canWrite (m : Arm64.Memory) (a : Word) (n : Nat) :
    (eraseBytes m).canWrite a n = m.canWrite a n :=
  erase_allPerm m _ a n

private theorem erase_rawPerm (m : Arm64.Memory) (a : Word) :
    (eraseBytes m).rawPerm a = m.rawPerm a := by
  unfold eraseBytes Arm64.Memory.rawPerm
  cases h : m.cells a <;> simp [h]

theorem erase_write8 (m : Arm64.Memory) (a : Word) (v : Byte) :
    eraseBytes (m.write8 a v) = (eraseBytes m).write8 a 0 := by
  unfold eraseBytes Arm64.Memory.write8
  congr 1
  funext p
  by_cases hp : p = a
  · subst p
    simp [← erase_rawPerm m a, eraseBytes]
  · simp [hp]

def storeMetadata (m : Arm64.Memory) (a : Word) : Nat → Arm64.Memory
  | 0 => m
  | n + 1 => storeMetadata (m.write8 a 0) (a + 1#64) n

theorem erase_writeSized (m : Arm64.Memory) (size : Arm64.MemWidth) (a : Word) (v : Word) :
    eraseBytes (m.writeSized size a v) = storeMetadata (eraseBytes m) a size.bytes := by
  cases size <;>
    simp only [Arm64.Memory.writeSized, Arm64.Memory.write16, Arm64.Memory.write32,
      Arm64.Memory.write64, storeMetadata, erase_write8,
      BitVec.add_assoc, BitVec.reduceAdd] <;> try rw [BitVec.add_zero]

end NoCompiler.A64.Lower
