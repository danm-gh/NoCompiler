import Unzip.Prog.Bind

/-!
# Binding a segment's words in one comparison

`wordsOk` (`Bind.lean`) looks up each byte in the file's tree (`getP`: 15 steps, the index split
in the kernel), one lookup per byte. Here the file is one number instead: `pNat` reads the tree
in order as a little-endian number (each leaf is 8 bytes), and the segment's bytes are the window
`pNat / 256 ^ off % 256 ^ (4 * n)`. The words are the little-endian number `wNat`. One `Nat.beq`
(GMP in the kernel) compares the two (`winOk`), and `wordsOk_of_win` gives `wordsOk`, so
`rvBind_of` and upstream's `Image.rvBind` follow as before.
-/
namespace NoCompiler.Unzip.Prog
open NoCompiler NoCompiler.Rel.ReplaceMixedElf

/-- The tree's bytes as a little-endian number. -/
def pNat : (d : Nat) → PTree d → Nat
  | 0, c => Nat.mod c (256 ^ 8)
  | d + 1, t => pNat d t.1 + 256 ^ (8 * 2 ^ d) * pNat d t.2

/-- Words as a little-endian number. -/
def wNat : List (BitVec 32) → Nat
  | [] => 0
  | w :: ws => w.toNat + 256 ^ 4 * wNat ws

/-- The `4 * n` bytes of the file from `off` are the words. -/
def winOk (t : PTree 15) (off : Nat) (words : Array (BitVec 32)) : Bool :=
  pNat 15 t / 256 ^ off % 256 ^ (4 * words.size) == wNat words.toList

theorem byte_mod {x i m : Nat} (h : i < m) : x % 256 ^ m / 256 ^ i % 256 = x / 256 ^ i % 256 := by
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self (m := x), ← Nat.pow_succ]
  rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 256 (by omega))]

theorem byte_low {a b K i : Nat} (h : i < K) : (a + 256 ^ K * b) / 256 ^ i % 256 = a / 256 ^ i % 256 := by
  rw [← byte_mod h, Nat.add_mul_mod_self_left, byte_mod h]

theorem byte_high {a b K j : Nat} (ha : a < 256 ^ K) :
    (a + 256 ^ K * b) / 256 ^ (K + j) % 256 = b / 256 ^ j % 256 := by
  rw [Nat.pow_add, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (Nat.pow_pos (by omega)),
    Nat.div_eq_of_lt ha, Nat.zero_add]

theorem pNat_lt : ∀ (d : Nat) (t : PTree d), pNat d t < 256 ^ (8 * 2 ^ d)
  | 0, c => by
    show Nat.mod c (256 ^ 8) < 256 ^ (8 * 2 ^ 0)
    exact Nat.mod_lt _ (by decide)
  | d + 1, t => by
    have h1 := pNat_lt d t.1
    have h2 := pNat_lt d t.2
    have e : 256 ^ (8 * 2 ^ (d + 1)) = 256 ^ (8 * 2 ^ d) * 256 ^ (8 * 2 ^ d) := by
      rw [← Nat.pow_add, Nat.pow_succ]; congr 1; omega
    show pNat d t.1 + 256 ^ (8 * 2 ^ d) * pNat d t.2 < _
    rw [e]
    have : 256 ^ (8 * 2 ^ d) * pNat d t.2 + 256 ^ (8 * 2 ^ d) ≤ 256 ^ (8 * 2 ^ d) * 256 ^ (8 * 2 ^ d) := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ h2
    omega

theorem leaf_byte (n : Nat) {i : Nat} (h : i < 8) :
    leafByte n i = UInt8.ofNat (Nat.mod n (256 ^ 8) / 256 ^ i % 256) := by
  rw [show Nat.mod n (256 ^ 8) = n % 256 ^ 8 from rfl, byte_mod h]
  rfl

/-- A byte of the tree is a byte of `pNat`. -/
theorem getP_pNat : ∀ (d : Nat) (t : PTree d) (i : Nat), i < 8 * 2 ^ d →
    getP d t i = some (UInt8.ofNat (pNat d t / 256 ^ i % 256))
  | 0, c, i, h => by
    have h8 : i < 8 := by simpa using h
    simp only [getP, h8, ↓reduceIte]
    exact congrArg some (leaf_byte c h8)
  | d + 1, t, i, h => by
    unfold getP
    split
    · rename_i hi
      rw [getP_pNat d t.1 i hi]
      show _ = some (UInt8.ofNat ((pNat d t.1 + 256 ^ (8 * 2 ^ d) * pNat d t.2) / 256 ^ i % 256))
      rw [byte_low hi]
    · rename_i hi
      obtain ⟨j, rfl⟩ : ∃ j, i = 8 * 2 ^ d + j := ⟨i - 8 * 2 ^ d, by omega⟩
      have hlt : j < 8 * 2 ^ d := by rw [Nat.pow_succ] at h; omega
      rw [Nat.add_sub_cancel_left, getP_pNat d t.2 j hlt]
      show _ = some (UInt8.ofNat ((pNat d t.1 + 256 ^ (8 * 2 ^ d) * pNat d t.2) / 256 ^ (8 * 2 ^ d + j) % 256))
      rw [byte_high (pNat_lt d t.1)]

/-- A byte of `wNat` is a byte of a word. -/
theorem byte_wNat : ∀ (ws : List (BitVec 32)) (i : Nat), i < 4 * ws.length →
    wNat ws / 256 ^ i % 256 = (ws[i / 4]?.getD 0).toNat / 256 ^ (i % 4) % 256
  | [], i, h => by simp at h
  | w :: r, i, h => by
    simp only [wNat]
    by_cases hi : i < 4
    · rw [byte_low hi, Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi]
      simp
    · obtain ⟨j, rfl⟩ : ∃ j, i = 4 + j := ⟨i - 4, by omega⟩
      have hw : w.toNat < 256 ^ 4 := by have := w.isLt; simpa using this
      rw [byte_high hw, byte_wNat r j (by simp at h; omega)]
      rw [show (4 + j) / 4 = j / 4 + 1 by omega, show (4 + j) % 4 = j % 4 by omega]
      simp

theorem uint8_mod (n : Nat) : UInt8.ofNat (n % 256) = UInt8.ofNat n := by
  apply UInt8.toNat_inj.mp
  simp [UInt8.toNat_ofNat]

/-- **The window comparison gives `wordsOk`.** -/
theorem wordsOk_of_win {t : PTree 15} {off : Nat} {words : Array (BitVec 32)}
    (hsz : off + 4 * words.size ≤ 8 * 2 ^ 15) (h : winOk t off words = true) :
    wordsOk t off words = true := by
  simp only [winOk, beq_iff_eq] at h
  unfold wordsOk
  apply List.all_eq_true.mpr
  intro i hi
  have hi : i < 4 * words.size := List.mem_range.mp hi
  rw [getP_pNat 15 t (off + i) (by omega), beq_iff_eq, Option.some.injEq,
    Nat.pow_add, ← Nat.div_div_eq_div_mul, ← byte_mod hi, h,
    byte_wNat _ _ (by simpa using hi), uint8_mod]
  simp

end NoCompiler.Unzip.Prog
