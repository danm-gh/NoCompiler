import NoCompiler.Rel.Replacement.Mixed.Cfi

/-!
# The address-taken scan (supporting H-call, docs/implementation/replacement-notes.md §16)

H-call (`CallHyp`) is an input contract: a dynamic jump into the replaced function comes from one
of its listed call sites. This file gives a cheap check, decided in the kernel over the file
embedding, that the program has none of the usual ways to obtain the function's address other
than at those call sites:

- **data** (`dataLeaf`, `dataFree_of_walk`): no 4-byte little-endian value at any byte offset of
  the scanned file range equals the entry's low 32 bits (so neither a 64-bit pointer nor a
  32-bit table entry holds it);
- **immediate pairs** (`addrOk`, `addrOk_of_walks`): at every 2-aligned pc of the text, an
  `auipc`/`lui rd` whose value reaches the entry with a 12-bit immediate is followed by an
  instruction that adds an immediate to `rd` (`addi`, `addiw`, `jalr`, a load) and overwrites `rd`,
  and the sum (with bit 0 cleared) is not the entry, unless it is a `jalr ra` at a listed call
  site. An `auipc`/`lui` into `x0` writes nothing.

Relocations are checked outside the kernel: the generator requires an `ET_EXEC` image without
`.rela`/`.rel` sections (crates/nocompiler-rel/src/l4gen.rs).

The scan does not imply H-call (an address can be computed arithmetically or read from outside
the file); it rules out a function-pointer table, a relocation and an `la`.
-/
namespace NoCompiler.Rel.ReplaceMixed
open NoCompiler NoCompiler.Shared NoCompiler.Rel
open NoCompiler.Rel.RV64Mixed (Image Width Operation decodeFetched)
open NoCompiler.Rel.ReplaceMixedElf (PTree getP leafByte toByte fetchG fetchG_congr)

/-! ## The two-leaf reader -/

/-- A file byte within 16 bytes of leaf `q`'s start, read from leaf `q` and its successor. -/
theorem getP_pair {d : Nat} {t : PTree d} {q y : Nat} (hd : y < 8 * 2 ^ d) (h1 : 8 * q ≤ y)
    (h2 : y < 8 * q + 16) :
    getP d t y = some (leafPair (8 * q) (leafAt d t q)
      (if q + 1 < 2 ^ d then leafAt d t (q + 1) else 0) y) := by
  unfold leafPair
  by_cases h3 : y < 8 * q + 8
  · rw [if_pos h3]
    have e : y = 8 * q + y % 8 := by omega
    rw [e, getP_leaf d t q _ (by omega) (Nat.mod_lt _ (by omega)), ← e]
  · rw [if_neg h3]
    have hq1 : q + 1 < 2 ^ d := by omega
    rw [if_pos hq1]
    have e : y = 8 * (q + 1) + y % 8 := by omega
    rw [e, getP_leaf d t (q + 1) _ hq1 (Nat.mod_lt _ (by omega)), ← e]

theorem pairGet_eq' {d : Nat} {t : PTree d} {T0 TS FS q j : Nat} (hFS : FS ≤ 8 * 2 ^ d)
    (hq : (T0 + j) / 8 = q) (k : Nat) (hk : (T0 + j) % 8 + k < 16) :
    pairGet T0 TS FS (8 * q) (leafAt d t q) (if q + 1 < 2 ^ d then leafAt d t (q + 1) else 0)
      (j + k) = treeGet d t T0 TS FS (j + k) := by
  unfold pairGet treeGet
  by_cases h1 : j + k < TS
  · rw [if_pos h1, if_pos h1]
    by_cases h2 : T0 + (j + k) < FS
    · rw [if_pos h2, if_pos h2, getP_pair (q := q) (by omega) (by omega) (by omega)]
    · rw [if_neg h2, if_neg h2]
  · rw [if_neg h1, if_neg h1]

/-! ## Data -/

/-- The 4-byte little-endian value at file offset `x`. -/
def le32At (d : Nat) (t : PTree d) (x : Nat) : Option Nat :=
  match getP d t x, getP d t (x + 1), getP d t (x + 2), getP d t (x + 3) with
  | some b0, some b1, some b2, some b3 =>
    some (b0.toNat + 256 * b1.toNat + 65536 * b2.toNat + 16777216 * b3.toNat)
  | _, _, _, _ => none

/-- The same from two leaves. -/
def le32Pair (off c nxt x : Nat) : Nat :=
  (leafPair off c nxt x).toNat + 256 * (leafPair off c nxt (x + 1)).toNat +
    65536 * (leafPair off c nxt (x + 2)).toNat + 16777216 * (leafPair off c nxt (x + 3)).toNat

/-- The value at `off + r` is not `a`, if its four bytes lie in `[lo, hi)` (the low byte first,
    so most offsets cost one comparison). -/
def dataAt (a lo hi off c nxt r : Nat) : Bool :=
  !(decide (lo ≤ off + r) && decide (off + r + 4 ≤ hi)) ||
    (leafPair off c nxt (off + r)).toNat != a % 256 || le32Pair off c nxt (off + r) != a

/-- The eight offsets of the leaf at `off`. -/
def dataLeaf (a lo hi off c nxt : Nat) : Bool :=
  dataAt a lo hi off c nxt 0 && dataAt a lo hi off c nxt 1 && dataAt a lo hi off c nxt 2 &&
    dataAt a lo hi off c nxt 3 && dataAt a lo hi off c nxt 4 && dataAt a lo hi off c nxt 5 &&
    dataAt a lo hi off c nxt 6 && dataAt a lo hi off c nxt 7

/-- **The data scan**: no 4-byte value in `[lo, hi)` is `a`. -/
theorem dataFree_of_walk {d : Nat} {t : PTree d} {a lo hi : Nat} (hhi : hi ≤ 8 * 2 ^ d)
    (h : walkT (dataLeaf a lo hi) lo hi d t 0 0 = true) :
    ∀ x, lo ≤ x → x + 4 ≤ hi → le32At d t x ≠ some a := by
  intro x h1 h2
  have ws := walkT_sound d t 0 0 h (x / 8) (by omega) (by omega) (by omega)
  simp only [Nat.zero_add] at ws
  generalize hq : x / 8 = q at ws
  generalize hn : (if q + 1 < 2 ^ d then leafAt d t (q + 1) else 0) = nxt at ws
  have hat : dataAt a lo hi (8 * q) (leafAt d t q) nxt (x % 8) = true := by
    simp only [dataLeaf, Bool.and_eq_true] at ws
    obtain ⟨⟨⟨⟨⟨⟨⟨w0, w1⟩, w2⟩, w3⟩, w4⟩, w5⟩, w6⟩, w7⟩ := ws
    have : x % 8 < 8 := Nat.mod_lt _ (by omega)
    have h8 : x % 8 = 0 ∨ x % 8 = 1 ∨ x % 8 = 2 ∨ x % 8 = 3 ∨ x % 8 = 4 ∨ x % 8 = 5 ∨
        x % 8 = 6 ∨ x % 8 = 7 := by omega
    rcases h8 with h8 | h8 | h8 | h8 | h8 | h8 | h8 | h8 <;> rw [h8] <;> assumption
  have hx : 8 * q + x % 8 = x := by omega
  simp only [dataAt, hx, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    decide_eq_false_iff_not, bne_iff_ne, ne_eq] at hat
  have g := fun k (hk : k < 4) => (hn ▸ getP_pair (t := t) (q := q) (y := x + k) (by omega)
    (by omega) (by omega))
  unfold le32At
  have g0 := g 0 (by omega)
  rw [Nat.add_zero] at g0
  rw [g0, g 1 (by omega), g 2 (by omega), g 3 (by omega)]
  intro he
  simp only [Option.some.injEq] at he
  rcases hat with ((h | h) | h) | h
  · omega
  · omega
  · have u0 := (leafPair (8 * q) (leafAt d t q) nxt x).toNat_lt
    omega
  · exact h (by unfold le32Pair; omega)

/-! ## Immediate pairs -/

/-- The value an `auipc`/`lui` writes, and its destination. -/
def upperOf (pc : Word) : Instr → Option (Reg × Word)
  | .lui rd imm => some (rd, (imm.setWidth 32 <<< 12).signExtend 64)
  | .auipc rd imm => some (rd, pc + (imm.setWidth 32 <<< 12).signExtend 64)
  | _ => none

/-- An instruction adding a 12-bit immediate to a base register: base, immediate, destination,
    and whether it is a `jalr`. -/
def lowOf : Instr → Option (Reg × BitVec 12 × Reg × Bool)
  | .iop .addi rd rs1 imm => some (rs1, imm, rd, false)
  | .addiw rd rs1 imm => some (rs1, imm, rd, false)
  | .jalr rd rs1 off => some (rs1, off, rd, true)
  | .load _ rd rs1 off => some (rs1, off, rd, false)
  | _ => none

/-- A 12-bit immediate added to `hi` can reach `e`. -/
def nearB (hi e : Word) : Bool := decide ((e - hi + 2048).toNat < 4096)

/-- The instruction after an `auipc`/`lui rd` (value `hi`) at `pc`, next pc `n`: it adds an
    immediate to `rd` and overwrites `rd`, and the sum is not `e`, unless it is a `jalr ra` at a
    call site. -/
def pairOk (e : Word) (S : List Word) (rd : Reg) (hi n : Word) : Option Operation → Bool
  | some (.integer j) =>
    match lowOf j with
    | some (b, off, rd', isJ) =>
      b == rd && rd' == rd &&
        ((hi + off.signExtend 64) &&& ~~~1 != e || (isJ && rd == Reg.ra && S.contains n))
    | none => false
  | _ => false

/-- **The immediate-pair check at `pc`** (see the module doc). -/
def addrOk (fetch : Word → Option (Width × BitVec 32)) (e : Word) (S : List Word) (pc : Word) :
    Bool :=
  match fetch pc with
  | none => true
  | some raw =>
    match decodeFetched raw with
    | some (.integer i) =>
      match upperOf pc i with
      | none => true
      | some (rd, hi) =>
        rd == 0 || !nearB hi e ||
          pairOk e S rd hi (pc + raw.1.bytes) ((fetch (pc + raw.1.bytes)).bind decodeFetched)
    | _ => true

theorem addrOk_none {f : Word → Option (Width × BitVec 32)} {e : Word} {S : List Word} {pc : Word}
    (h : f pc = none) : addrOk f e S pc = true := by
  simp [addrOk, h]

theorem addrOk_congr {f g : Word → Option (Width × BitVec 32)} {e : Word} {S : List Word}
    {pc : Word} (h0 : f pc = g pc) (h1 : ∀ raw, f pc = some raw →
      f (pc + raw.1.bytes) = g (pc + raw.1.bytes)) : addrOk f e S pc = addrOk g e S pc := by
  unfold addrOk
  cases hf : f pc with
  | none => rw [← h0, hf]
  | some raw => rw [← h0, hf]; dsimp only; rw [h1 raw hf]

/-- `addrOk` at the halfword at file offset `off + r`, if it lies in the text and in `[lo, hi)`. -/
def addrAt (base T0 TS FS : Nat) (e : Word) (S : List Word) (lo hi off c nxt r : Nat) : Bool :=
  !(decide (lo ≤ off + r) && decide (off + r < hi) && decide (T0 ≤ off + r) &&
      decide (off + r < T0 + TS)) ||
    addrOk (fetchG (pairGet T0 TS FS off c nxt) (BitVec.ofNat 64 base)) e S
      (BitVec.ofNat 64 (base + (off + r - T0)))

/-- The four halfwords of the leaf at `off`. -/
def addrLeaf (base T0 TS FS : Nat) (e : Word) (S : List Word) (lo hi off c nxt : Nat) : Bool :=
  addrAt base T0 TS FS e S lo hi off c nxt 0 && addrAt base T0 TS FS e S lo hi off c nxt 2 &&
    addrAt base T0 TS FS e S lo hi off c nxt 4 && addrAt base T0 TS FS e S lo hi off c nxt 6

theorem width_bytes (w : Width) : w.bytes.toNat = 2 ∨ w.bytes.toNat = 4 := by
  cases w <;> simp [Width.bytes]

/-- **The immediate-pair scan from leaf walks**: when walks cover every file offset of the text,
    `addrOk` holds at every pc of the text image read through the tree. -/
theorem addrOk_of_walks {d : Nat} {t : PTree d} {base T0 TS FS : Nat} {e : Word} {S : List Word}
    (hFS : FS ≤ 8 * 2 ^ d) (hTS : T0 + TS ≤ FS) (hT0 : T0 % 2 = 0) (hb : base % 2 = 0)
    (hw : base + TS + 8 < 2 ^ 64)
    (hwalk : ∀ x, T0 ≤ x → x < T0 + TS → ∃ lo hi, lo ≤ x ∧ x < hi ∧
      walkT (addrLeaf base T0 TS FS e S lo hi) lo hi d t 0 0 = true) :
    ∀ pc, addrOk (fetchG (treeGet d t T0 TS FS) (BitVec.ofNat 64 base)) e S pc = true := by
  intro pc
  cases hf : fetchG (treeGet d t T0 TS FS) (BitVec.ofNat 64 base) pc with
  | none => exact addrOk_none hf
  | some raw =>
    obtain ⟨hal, hge, a, b, ha, _, _, _⟩ := fetchG_some hf
    have hjT : (pc - BitVec.ofNat 64 base).toNat < TS := by
      unfold treeGet at ha; split at ha
      · assumption
      · cases ha
    have hbase : (BitVec.ofNat 64 base).toNat = base := by
      simp only [BitVec.toNat_ofNat]; omega
    have hge' : base ≤ pc.toNat := by
      simp only [BitVec.lt_def, hbase] at hge; omega
    have hj : (pc - BitVec.ofNat 64 base).toNat = pc.toNat - base := by
      rw [BitVec.toNat_sub, hbase]; omega
    rw [hj] at hjT
    generalize hJ : pc.toNat - base = j at hjT hj
    have hpc : BitVec.ofNat 64 (base + j) = pc := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega
    have hjeven : j % 2 = 0 := by
      unfold aligned at hal; omega
    obtain ⟨lo, hi, hlo, hhi, hwk⟩ := hwalk (T0 + j) (by omega) (by omega)
    have ws := walkT_sound d t 0 0 hwk ((T0 + j) / 8) (by omega) (by omega) (by omega)
    simp only [Nat.zero_add] at ws
    generalize hq : (T0 + j) / 8 = q at ws
    have hr : (T0 + j) % 8 = 0 ∨ (T0 + j) % 8 = 2 ∨ (T0 + j) % 8 = 4 ∨ (T0 + j) % 8 = 6 := by
      omega
    have hagree := fun k (hk : (T0 + j) % 8 + k < 16) =>
      pairGet_eq' (t := t) (TS := TS) (FS := FS) hFS hq k hk
    generalize (if q + 1 < 2 ^ d then leafAt d t (q + 1) else 0) = nxt at ws hagree
    have hh : addrAt base T0 TS FS e S lo hi (8 * q) (leafAt d t q) nxt ((T0 + j) % 8) = true := by
      simp only [addrLeaf, Bool.and_eq_true] at ws
      obtain ⟨⟨⟨w0, w2⟩, w4⟩, w6⟩ := ws
      rcases hr with h | h | h | h <;> rw [h] <;> assumption
    have hx : 8 * q + (T0 + j) % 8 = T0 + j := by omega
    simp only [addrAt, hx, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_false_iff_not] at hh
    rcases hh with (((h | h) | h) | h) | h
    all_goals try omega
    have hxj : T0 + j - T0 = j := by omega
    rw [hxj, hpc] at h
    rw [← h]
    refine addrOk_congr ?_ ?_
    · apply fetchG_congr; intro k hk; rw [hj]; exact (hagree k (by omega)).symm
    · intro raw' hf'
      apply fetchG_congr; intro k hk
      have hw2 := width_bytes raw'.1
      have e2 : (pc + raw'.1.bytes - BitVec.ofNat 64 base).toNat = j + raw'.1.bytes.toNat := by
        rw [BitVec.toNat_sub, BitVec.toNat_add, hbase]; omega
      rw [e2, Nat.add_assoc]
      exact (hagree _ (by omega)).symm

end NoCompiler.Rel.ReplaceMixed
