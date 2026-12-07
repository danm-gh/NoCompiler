import NoCompiler.ISA.AArch64.Lower

/-!
# Two memories that differ only in a zone

The original and the patched process hold the same memory except crc32's code bytes (the zone
`Z`): each holds its own crc32. `MemZ Z m m'`: the bytes agree outside `Z` and the mappings and
permissions agree everywhere (`eraseBytes`, what the lowered view's `aux` keeps). Reads outside
`Z` and every permission check then agree.
-/
namespace NoCompiler.Unzip
open NoCompiler Arm64

structure MemZ (Z : BitVec 64 → Prop) (m m' : Memory) : Prop where
  bytes : ∀ a, ¬ Z a → m'.read8 a = m.read8 a
  perms : A64.Lower.eraseBytes m' = A64.Lower.eraseBytes m

theorem MemZ.refl (Z : BitVec 64 → Prop) (m : Memory) : MemZ Z m m := ⟨fun _ _ => rfl, rfl⟩

theorem MemZ.cell {Z : BitVec 64 → Prop} {m m' : Memory} (h : MemZ Z m m') (a : BitVec 64) :
    (m'.cells a).map (fun c => (c.1, (0 : BitVec 8))) = (m.cells a).map (fun c => (c.1, 0)) := by
  have := congrArg (fun x : Memory => x.cells a) h.perms
  simpa [A64.Lower.eraseBytes] using this

theorem MemZ.perm {Z : BitVec 64 → Prop} {m m' : Memory} (h : MemZ Z m m') (a : BitVec 64) :
    m'.perm a = m.perm a := by
  have := h.cell a
  unfold Memory.perm
  revert this
  cases m'.cells a <;> cases m.cells a <;> simp
  rename_i c c'
  obtain ⟨p, v⟩ := c
  obtain ⟨p', v'⟩ := c'
  intro e
  simp only at e
  subst e
  cases p <;> rfl

theorem MemZ.lazy {Z : BitVec 64 → Prop} {m m' : Memory} (h : MemZ Z m m') (a : BitVec 64) :
    m'.isLazyFree a = m.isLazyFree a := by
  have := h.cell a
  unfold Memory.isLazyFree
  revert this
  cases m'.cells a <;> cases m.cells a <;> simp
  rename_i c c'
  obtain ⟨p, v⟩ := c
  obtain ⟨p', v'⟩ := c'
  intro e
  simp only at e
  subst e
  cases p <;> rfl

theorem MemZ.allPerm {Z : BitVec 64 → Prop} {m m' : Memory} (h : MemZ Z m m') (p : Option Arm64.Perm → Bool) :
    ∀ n a, m'.allPerm p a n = m.allPerm p a n
  | 0, _ => rfl
  | n + 1, a => by simp only [Memory.allPerm, h.perm, MemZ.allPerm h p n]

theorem MemZ.allNoLazy {Z : BitVec 64 → Prop} {m m' : Memory} (h : MemZ Z m m') :
    ∀ n a, m'.allNoLazyFree a n = m.allNoLazyFree a n
  | 0, _ => rfl
  | n + 1, a => by simp only [Memory.allNoLazyFree, h.lazy, MemZ.allNoLazy h n]

theorem MemZ.canRead {Z : BitVec 64 → Prop} {m m' : Memory} (h : MemZ Z m m') (a : BitVec 64)
    (n : Nat) : m'.canRead a n = m.canRead a n := by
  simp only [Memory.canRead, h.allPerm, h.allNoLazy]

/-- `[a, a + n)` misses `Z`. -/
def Off (Z : BitVec 64 → Prop) (a : BitVec 64) (n : Nat) : Prop :=
  ∀ k, k < n → ¬ Z (a + BitVec.ofNat 64 k)

theorem Off.mono {Z : BitVec 64 → Prop} {a : BitVec 64} {n n' : Nat} (h : Off Z a n) (hn : n' ≤ n) :
    Off Z a n' := fun k hk => h k (by omega)

theorem Off.shift {Z : BitVec 64 → Prop} {a : BitVec 64} {n : Nat} (h : Off Z a n) (d : Nat)
    (hd : d ≤ n) : Off Z (a + BitVec.ofNat 64 d) (n - d) := by
  intro k hk
  have := h (d + k) (by omega)
  rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this

theorem MemZ.read8 {Z : BitVec 64 → Prop} {m m' : Memory} (h : MemZ Z m m') {a : BitVec 64}
    (ha : ¬ Z a) : m'.read8 a = m.read8 a := h.bytes a ha

theorem MemZ.read64 {Z : BitVec 64 → Prop} {m m' : Memory} (h : MemZ Z m m') {a : BitVec 64}
    (ha : Off Z a 8) : m'.read64 a = m.read64 a := by
  simp only [Memory.read64]
  rw [h.bytes _ (ha 0 (by omega)), h.bytes _ (ha 1 (by omega)), h.bytes _ (ha 2 (by omega)),
    h.bytes _ (ha 3 (by omega)), h.bytes _ (ha 4 (by omega)), h.bytes _ (ha 5 (by omega)),
    h.bytes _ (ha 6 (by omega)), h.bytes _ (ha 7 (by omega))]

end NoCompiler.Unzip
