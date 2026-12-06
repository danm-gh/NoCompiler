import NoCompiler.Rel.Replacement.Mixed.Elf
import NoCompiler.Rel.Replacement.Mixed.Multi

/-!
ELF helpers for replacing several regions of one file (docs/implementation/multi-region.md): the size of a
patched file, fetches that do not depend on the bytes of another patch, and `bindF` from equal
fetches at the region's words. With these, the candidate file is the original patched once per
region (`patchElf` repeatedly), and each fact about one patch carries over to the file with all
patches.
-/
namespace NoCompiler.Rel.ReplaceMixedElf
open NoCompiler NoCompiler.Rel

/-- Patching inside the file keeps its size. -/
theorem patch_size {b : ByteArray} {fo : Nat} {nb : List UInt8} (hs : fo + nb.length ≤ b.size) :
    (patchBytes b fo nb).size = b.size := by
  show (b.data.toList.take fo ++ nb ++ b.data.toList.drop (fo + nb.length)).toArray.size = b.size
  have hl : b.data.toList.length = b.size :=
    (by simp : b.data.toList.length = b.data.size).trans rfl
  simp only [List.size_toArray, List.length_append, List.length_take, List.length_drop, hl]
  omega

/-- Two readers that agree on the two bytes at the pc fetch the same when that halfword is a
    compressed instruction or the start of a longer (unsupported) encoding: the other two bytes
    are not read. -/
theorem fetchG_congr2 {g h : Nat → Option Byte} {base pc : Word}
    (e0 : g (pc - base).toNat = h (pc - base).toNat)
    (e1 : g ((pc - base).toNat + 1) = h ((pc - base).toNat + 1))
    (hs : ∀ a b, h (pc - base).toNat = some a → h ((pc - base).toNat + 1) = some b →
      (a.toNat + 256 * b.toNat) % 4 ≠ 3 ∨ (a.toNat + 256 * b.toNat) % 32 = 31) :
    fetchG g base pc = fetchG h base pc := by
  unfold fetchG
  dsimp only
  rw [e0, e1]
  split
  · rfl
  · cases ha : h (pc - base).toNat with
    | none => rfl
    | some a =>
      cases hb : h ((pc - base).toNat + 1) with
      | none => rfl
      | some b =>
        rcases hs a b ha hb with h1 | h1
        · simp [h1]
        · simp [h1]

/-- `bindF` reads the fetch only at the region's words. -/
theorem bindF_congr {f g : Word → Option (RV64Mixed.Width × BitVec 32)} {c : Code}
    (h : ∀ k < c.words.size,
      f (c.base + BitVec.ofNat 64 (4 * k)) = g (c.base + BitVec.ofNat 64 (4 * k))) :
    bindF f c = bindF g c := by
  unfold bindF
  rw [Bool.eq_iff_iff]
  simp only [List.all_eq_true, List.mem_range]
  constructor
  · intro H k hk
    have := H k hk
    rwa [h k hk] at this
  · intro H k hk
    have := H k hk
    rwa [← h k hk] at this

end NoCompiler.Rel.ReplaceMixedElf
