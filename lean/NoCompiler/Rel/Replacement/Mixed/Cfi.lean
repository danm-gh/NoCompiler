import NoCompiler.Rel.Replacement.Mixed.Elf

/-!
Discharging hypotheses of the table-free mixed replacement (docs/implementation/replacement-notes.md §13, §15) by
scans of the original's image.

**H-cfi, static part.** A machine step's next pc is one of the instruction's static successors
(`staticSuccs`: the fall-through, a `jal` or branch target), except for dynamic jumps (`jalr`)
and `ecall` (answered by the environment). `cfiScan` checks, for every 2-aligned pc of the image
outside the region `D`, that no static successor lies in `D` except its entry `e`.
`cfiHyp_of_scan` then reduces `CfiHyp` to H-dyn (`DynHyp`): a reached dynamic jump or `ecall`
outside `D` does not land strictly inside `D`.
-/
namespace NoCompiler.Rel.ReplaceMixed
open NoCompiler NoCompiler.Shared NoCompiler.Rel
open NoCompiler.Rel.RV64Mixed (Image Width Operation decodeFetched)
open NoCompiler.Rel.ReplaceCtxRV64 (SysEnv)
open NoCompiler.Rel.ReplaceMixedElf (fetchG fetchG_congr)

/-- The static successors of an integer instruction at `pc` (`next` the fall-through). -/
def succI (pc next : Word) : Instr → Option (List Word)
  | .jal _ off => some [pc + off.signExtend 64]
  | .jalr .. => none
  | .ecall => none
  | .branch _ _ _ off => some [pc + off.signExtend 64, next]
  | .lui .. | .auipc .. | .load .. | .store .. | .iop .. | .addiw .. | .shift .. | .shiftw ..
  | .rop .. | .rwop .. | .uop .. | .unimp => some [next]

/-- The static successors of an instruction at `pc`, or `none` for a dynamic one (`jalr`, whose
    target is a register, and `ecall`, answered by the environment). -/
def staticSuccs (pc : Word) (w : Width) : Operation → Option (List Word)
  | .integer i => succI pc (pc + w.bytes) i
  | .flw .. | .fsw .. | .fmvToFp .. | .fmvFromFp .. | .fld .. | .fsd .. => some [pc + w.bytes]
  | .lr .. | .sc .. | .amo .. | .unmodeled _ => some [pc + w.bytes]

/-- At `pc` (outside `D`), no static successor lies in `D` except `e`. -/
def cfiOk (fetch : Word → Option (Width × BitVec 32)) (D : Dom) (e pc : Word) : Bool :=
  decide (D.mem pc) ||
    match fetch pc with
    | none => true
    | some raw =>
      match decodeFetched raw with
      | none => true
      | some op =>
        match staticSuccs pc raw.1 op with
        | none => true
        | some L => L.all fun t => !decide (D.mem t) || t == e

/-- The low halfword of an instruction may be a static jump: an ordinary `jal` (opcode 0x6f) or
    branch (0x63), or a compressed `c.j`, `c.beqz`, `c.bnez` (quadrant 1, funct3 5, 6, 7). -/
def jumpLike (low : Nat) : Bool :=
  (low % 4 == 3 && (low % 128 == 0x6f || low % 128 == 0x63)) ||
    (low % 4 == 1 && 5 ≤ (low >>> 13) % 8)

/-- An integer instruction's next pc is one of its static successors. -/
theorem execInteger_pc {w : Width} {i : Instr} {s u : NoCompiler.State}
    (h : RV64Mixed.execInteger w i s = some u) {L : List Word}
    (hs : staticSuccs s.pc w (.integer i) = some L) : u.pc ∈ L := by
  unfold RV64Mixed.execInteger at h
  split at h
  · simp only [staticSuccs, succI, Option.some.injEq] at hs
    subst hs
    dsimp only at h
    split at h
    · cases h; simp [NoCompiler.State.setPc]
    · cases h
  · simp [staticSuccs, succI] at hs
  · simp only [staticSuccs, succI, Option.some.injEq] at hs
    subst hs
    dsimp only at h
    split at h
    · split at h
      · cases h; simp [NoCompiler.State.setPc]
      · cases h
    · cases h; simp [NoCompiler.State.setPc]
  · obtain ⟨v, _, rfl⟩ := Option.map_eq_some_iff.mp h
    have hL : L = [s.pc + w.bytes] := by
      rename_i h1 h2 h3
      cases i <;> simp_all [staticSuccs, succI]
      all_goals exact absurd rfl (h2 _ _ _ _ rfl rfl rfl)
    subst hL
    simp [NoCompiler.State.setPc]

/-- **A machine step goes to a static successor** (when the instruction has them). -/
theorem step_succ {img : Image} {P : Perm} {s t : RV64Mixed.State} (st : RV64Mixed.Step img P s t)
    {raw : Width × BitVec 32} {op : Operation} (hf : img.fetch s.integer.pc = some raw)
    (hd : decodeFetched raw = some op) {L : List Word}
    (hs : staticSuccs s.integer.pc raw.1 op = some L) : t.integer.pc ∈ L := by
  cases st with
  | exec f d _ _ run =>
    rw [hf] at f; cases f
    rw [hd] at d; cases d
    cases op with
    | integer i =>
      obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp run
      exact execInteger_pc hu hs
    | flw | fld =>
      simp only [staticSuccs, Option.some.injEq] at hs; subst hs
      simp only [RV64Mixed.exec] at run
      split at run
      · cases run; simp [NoCompiler.State.setPc]
      · cases run
    | fsw | fsd =>
      simp only [staticSuccs, Option.some.injEq] at hs; subst hs
      simp only [RV64Mixed.exec] at run
      split at run
      · cases run; simp [NoCompiler.State.setPc]
      · cases run
    | fmvToFp | fmvFromFp =>
      simp only [staticSuccs, Option.some.injEq] at hs; subst hs
      simp only [RV64Mixed.exec] at run
      cases run; simp [NoCompiler.State.setPc]
    | lr | sc | amo =>
      simp only [staticSuccs, Option.some.injEq] at hs; subst hs
      simp only [RV64Mixed.exec] at run
      repeat' split at run
      all_goals first | cases run | skip
      all_goals simp [NoCompiler.State.setPc, NoCompiler.State.setReg, NoCompiler.State.setMem]
    | unmodeled =>
      simp only [staticSuccs, Option.some.injEq] at hs; subst hs
      simp only [RV64Mixed.exec] at run
      cases run; simp

/-! ## The jump filter: only jump-like halfwords have a static successor other than the
fall-through -/

set_option maxHeartbeats 2000000 in
/-- The base decoder gives a `jal` only for opcode 0x6f. -/
theorem decode_jal {w : BitVec 32} {rd : Reg} {off : BitVec 21} (h : decode w = some (.jal rd off)) :
    bits w 0 7 = 0x6f := by
  unfold decode at h
  generalize hop : bits w 0 7 = opc at h
  dsimp only at h
  split at h
  all_goals first
    | rfl
    | (repeat' split at h) <;> simp at h

set_option maxHeartbeats 2000000 in
/-- The base decoder gives a branch only for opcode 0x63. -/
theorem decode_branch {w : BitVec 32} {op : BrOp} {a b : Reg} {off : BitVec 13}
    (h : decode w = some (.branch op a b off)) : bits w 0 7 = 0x63 := by
  unfold decode at h
  generalize hop : bits w 0 7 = opc at h
  dsimp only at h
  split at h
  all_goals first
    | rfl
    | (repeat' split at h) <;> simp at h

/-- `f` at `a, a + 1, …` (`n` of them). -/
def allFrom (f : Nat → Bool) (a : Nat) : Nat → Bool
  | 0 => true
  | n + 1 => f a && allFrom f (a + 1) n

theorem allFrom_sound {f : Nat → Bool} : ∀ {a n : Nat}, allFrom f a n = true →
    ∀ x, a ≤ x → x < a + n → f x = true
  | _, 0, _, _, h1, h2 => absurd h2 (by omega)
  | a, n + 1, h, x, h1, h2 => by
    simp only [allFrom, Bool.and_eq_true] at h
    by_cases e : x = a
    · exact e ▸ h.1
    · exact allFrom_sound h.2 x (by omega) (by omega)

/-- A compressed halfword that decodes to a `jal` or a branch is jump-like. -/
def notJumpC (x : Nat) : Bool :=
  match decodeFetched (.compressed, BitVec.ofNat 32 x) with
  | some (.integer (.jal ..)) | some (.integer (.branch ..)) => jumpLike x
  | _ => true

section
set_option maxRecDepth 100000
theorem notJumpC_0 : allFrom notJumpC 0 8192 = true := by decide +kernel
theorem notJumpC_1 : allFrom notJumpC 8192 8192 = true := by decide +kernel
theorem notJumpC_2 : allFrom notJumpC 16384 8192 = true := by decide +kernel
theorem notJumpC_3 : allFrom notJumpC 24576 8192 = true := by decide +kernel
theorem notJumpC_4 : allFrom notJumpC 32768 8192 = true := by decide +kernel
theorem notJumpC_5 : allFrom notJumpC 40960 8192 = true := by decide +kernel
theorem notJumpC_6 : allFrom notJumpC 49152 8192 = true := by decide +kernel
theorem notJumpC_7 : allFrom notJumpC 57344 8192 = true := by decide +kernel
end

/-- `notJumpC` on every halfword (the compressed decoder is checked on all 2^16 inputs). -/
theorem notJumpC_all (x : Nat) (hx : x < 65536) : notJumpC x = true := by
  have hs := fun k (h : allFrom notJumpC (k * 8192) 8192 = true) =>
    allFrom_sound h x
  by_cases h0 : x < 8192; · exact hs 0 notJumpC_0 (by omega) (by omega)
  by_cases h1 : x < 16384; · exact hs 1 notJumpC_1 (by omega) (by omega)
  by_cases h2 : x < 24576; · exact hs 2 notJumpC_2 (by omega) (by omega)
  by_cases h3 : x < 32768; · exact hs 3 notJumpC_3 (by omega) (by omega)
  by_cases h4 : x < 40960; · exact hs 4 notJumpC_4 (by omega) (by omega)
  by_cases h5 : x < 49152; · exact hs 5 notJumpC_5 (by omega) (by omega)
  by_cases h6 : x < 57344; · exact hs 6 notJumpC_6 (by omega) (by omega)
  exact hs 7 notJumpC_7 (by omega) (by omega)

/-- An ordinary word decoded as an integer instruction is the base decoder's. -/
theorem decodeOrdinary_integer {x : BitVec 32} {i : Instr}
    (h : RV64Mixed.decodeOrdinary x = some (.integer i)) : decode x = some i := by
  unfold RV64Mixed.decodeOrdinary RV64Mixed.decodeAmo at h
  dsimp only at h
  repeat' split at h
  all_goals simp_all

/-- **The filter is sound**: an instruction whose low halfword is not jump-like has no static
    successor but the fall-through (or none). -/
theorem succs_fall {raw : Width × BitVec 32} {op : Operation} (pc : Word)
    (hd : decodeFetched raw = some op) (hc : raw.1 = .compressed → raw.2.toNat < 65536)
    (hj : jumpLike (raw.2.toNat % 65536) = false) :
    staticSuccs pc raw.1 op = none ∨ staticSuccs pc raw.1 op = some [pc + raw.1.bytes] := by
  obtain ⟨wd, x⟩ := raw
  cases wd with
  | compressed =>
    have hx := hc rfl
    have hn := notJumpC_all x.toNat hx
    simp only [Nat.mod_eq_of_lt hx] at hj
    unfold notJumpC at hn
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, hd] at hn
    cases op with
    | integer i =>
      cases i <;> simp_all [staticSuccs, succI]
    | _ => simp [staticSuccs]
  | ordinary =>
    have hjo : ∀ k, x.toNat % 128 = k → (k = 0x6f ∨ k = 0x63) → False := by
      intro k hk hk'
      have h4 : x.toNat % 65536 % 4 = 3 := by omega
      have h128 : x.toNat % 65536 % 128 = k := by omega
      simp only [jumpLike, h4, h128, Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_iff_eq,
        bne_iff_ne, ne_eq] at hj
      rcases hk' with rfl | rfl <;> simp_all
    change RV64Mixed.decodeOrdinary x = some op at hd
    cases op with
    | integer i =>
      have hi := decodeOrdinary_integer hd
      cases i with
      | jal rd off =>
        exact absurd (decode_jal hi) fun h => hjo _ (by simpa [bits] using h) (.inl rfl)
      | branch o a b off =>
        exact absurd (decode_branch hi) fun h => hjo _ (by simpa [bits] using h) (.inr rfl)
      | _ => simp [staticSuccs, succI]
    | _ => simp [staticSuccs]

/-! ## Scanning a tree-embedded file leaf by leaf

Reading every byte through `getP` costs a 17-level descent; the scan instead walks the tree's
8-byte leaves in order (`walkT`), each with its successor leaf, and checks the halfwords of each
leaf from those two leaves only (`chkLeaf`). -/

open NoCompiler.Rel.ReplaceMixedElf (PTree getP leafByte toByte)

/-- Leaf `q` of the tree. -/
def leafAt : (d : Nat) → PTree d → Nat → Nat
  | 0, c, _ => c
  | d + 1, t, q => if q < 2 ^ d then leafAt d t.1 q else leafAt d t.2 (q - 2 ^ d)

theorem getP_leaf : ∀ (d : Nat) (t : PTree d) (q r : Nat), q < 2 ^ d → r < 8 →
    getP d t (8 * q + r) = some (leafByte (leafAt d t q) r)
  | 0, c, q, r, hq, hr => by
    have : q = 0 := by simp at hq; omega
    subst this
    simp [getP, leafAt, hr]
  | d + 1, t, q, r, hq, hr => by
    simp only [getP, leafAt]
    rw [Nat.pow_succ] at hq
    by_cases h : q < 2 ^ d
    · rw [if_pos (by omega), if_pos h]
      exact getP_leaf d t.1 q r h hr
    · rw [if_neg (by omega), if_neg h]
      have e : 8 * q + r - 8 * 2 ^ d = 8 * (q - 2 ^ d) + r := by omega
      rw [e]
      exact getP_leaf d t.2 _ r (by omega) hr

/-- `chk off c nxt` at every leaf `c` (file offset `off`, successor leaf `nxt`) meeting
    `[lo, hi)`; subtrees outside the range are skipped. -/
def walkT (chk : Nat → Nat → Nat → Bool) (lo hi : Nat) : (d : Nat) → PTree d → Nat → Nat → Bool
  | 0, c, off, nxt => chk off c nxt
  | d + 1, t, off, nxt =>
    (decide (off + 8 * 2 ^ (d + 1) ≤ lo) || decide (hi ≤ off)) ||
      (walkT chk lo hi d t.1 off (leafAt d t.2 0) && walkT chk lo hi d t.2 (off + 8 * 2 ^ d) nxt)

theorem walkT_sound {chk : Nat → Nat → Nat → Bool} {lo hi : Nat} :
    ∀ (d : Nat) (t : PTree d) (off nxt : Nat), walkT chk lo hi d t off nxt = true →
    ∀ q < 2 ^ d, lo < off + 8 * q + 8 → off + 8 * q < hi →
      chk (off + 8 * q) (leafAt d t q) (if q + 1 < 2 ^ d then leafAt d t (q + 1) else nxt) = true
  | 0, c, off, nxt, h, q, hq, _, _ => by
    have : q = 0 := by simp at hq; omega
    subst this
    simpa [walkT, leafAt] using h
  | d + 1, t, off, nxt, h, q, hq, h1, h2 => by
    simp only [walkT, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [Nat.pow_succ] at hq h
    have l0 : ∀ q', q' < 2 ^ d → leafAt (d + 1) t q' = leafAt d t.1 q' := fun q' h' => by
      simp only [leafAt]; rw [if_pos h']
    have l1 : ∀ q', 2 ^ d ≤ q' → leafAt (d + 1) t q' = leafAt d t.2 (q' - 2 ^ d) := fun q' h' => by
      simp only [leafAt]; rw [if_neg (by omega)]
    rcases h with (h | h) | ⟨hl, hr⟩
    · omega
    · omega
    · rw [Nat.pow_succ]
      by_cases hq' : q < 2 ^ d
      · have := walkT_sound d t.1 off _ hl q hq' h1 h2
        rw [l0 q hq']
        by_cases hq1 : q + 1 < 2 ^ d
        · rw [if_pos hq1] at this
          rw [if_pos (by omega), l0 _ hq1]
          exact this
        · rw [if_neg hq1] at this
          have e : q + 1 = 2 ^ d := by omega
          rw [if_pos (by omega), l1 _ (by omega), e, Nat.sub_self]
          exact this
      · have := walkT_sound d t.2 (off + 8 * 2 ^ d) nxt hr (q - 2 ^ d) (by omega) (by omega)
          (by omega)
        have e1 : off + 8 * 2 ^ d + 8 * (q - 2 ^ d) = off + 8 * q := by omega
        rw [e1] at this
        rw [l1 q (by omega)]
        by_cases hq1 : q + 1 < 2 ^ d * 2
        · have e2 : q + 1 - 2 ^ d = q - 2 ^ d + 1 := by omega
          rw [if_pos (by omega)] at this
          rw [if_pos hq1, l1 _ (by omega), e2]
          exact this
        · rw [if_neg (by omega)] at this
          rw [if_neg hq1]
          exact this

/-- What a successful `fetchG` read: an aligned pc at or above the base, the two low bytes, and
    the halfword they form (the whole word when compressed). -/
theorem fetchG_some {get : Nat → Option Byte} {base pc : Word} {raw : Width × BitVec 32}
    (h : fetchG get base pc = some raw) :
    aligned pc 2 ∧ ¬ pc < base ∧ ∃ a b, get (pc - base).toNat = some a ∧
      get ((pc - base).toNat + 1) = some b ∧ raw.2.toNat % 65536 = a.toNat + 256 * b.toNat ∧
      (raw.1 = .compressed → raw.2.toNat < 65536) := by
  unfold fetchG at h
  split at h
  · cases h
  · rename_i hc
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq,
      not_or, Decidable.not_not] at hc
    refine ⟨hc.1, hc.2, ?_⟩
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨a, ha, b, hb, h⟩ := h
    have ha8 := a.isLt
    have hb8 := b.isLt
    refine ⟨a, b, ha, hb, ?_⟩
    split at h
    · cases h
      simp only [BitVec.toNat_ofNat]
      exact ⟨by omega, fun _ => by omega⟩
    · split at h
      · cases h
      · simp only [Option.bind_eq_some_iff] at h
        obtain ⟨c, _, d, _, h⟩ := h
        cases h
        have hc8 := c.isLt
        have hd8 := d.isLt
        simp only [BitVec.toNat_ofNat]
        constructor
        · omega
        · intro h; cases h

/-- The byte at file offset `x` from the leaf `c` at file offset `off` or its successor `nxt`. -/
def leafPair (off c nxt x : Nat) : UInt8 := leafByte (if x < off + 8 then c else nxt) (x % 8)

/-- The text (`TS` bytes at file offset `T0` of a file of `FS` bytes) read through the tree. -/
def treeGet (d : Nat) (t : PTree d) (T0 TS FS j : Nat) : Option Byte :=
  if j < TS then (if T0 + j < FS then getP d t (T0 + j) else none).map toByte else none

/-- **The text of an embedded file, as a code image, reads through `treeGet`.** -/
theorem textImage_tree_get (d FS : Nat) (t : PTree d) (base : Word) (T0 TS : Nat) :
    (fun j => (ReplaceMixedElf.textImage (ReplaceMixedElf.treeBytes d FS t) base T0 TS).bytes[j]?) = treeGet d t T0 TS FS := by
  funext j
  simp only [ReplaceMixedElf.textImage_get, ReplaceMixedElf.treeBytes_get, treeGet]

/-- **The text of an embedded file fetches through `treeGet`** (a generated module's `fetchL`). -/
theorem fetch_textImage_tree (d FS : Nat) (t : PTree d) (base : Word) (T0 TS : Nat) :
    (ReplaceMixedElf.textImage (ReplaceMixedElf.treeBytes d FS t) base T0 TS).fetch = fetchG (treeGet d t T0 TS FS) base := by
  rw [ReplaceMixedElf.fetch_eq_fetchG, textImage_tree_get]; rfl

/-- The text of an embedded file with the bytes `nb` patched in at file offset `fo`. -/
def treePatchGet (d : Nat) (t : PTree d) (T0 TS FS fo : Nat) (nb : List UInt8) (j : Nat) :
    Option Byte :=
  if j < TS then
    (if fo ≤ T0 + j ∧ T0 + j < fo + nb.length then nb[T0 + j - fo]?
     else if T0 + j < FS then getP d t (T0 + j) else none).map toByte
  else none

/-- **The text of a patched embedded file, as a code image, reads through `treePatchGet`.** -/
theorem textImage_patch_tree_get {d FS : Nat} {t : PTree d} {fo : Nat} {nb : List UInt8}
    (hs : fo + nb.length ≤ (ReplaceMixedElf.treeBytes d FS t).size) (base : Word) (T0 TS : Nat) :
    (fun j => (ReplaceMixedElf.textImage (ReplaceMixedElf.patchBytes (ReplaceMixedElf.treeBytes d FS t) fo nb)
      base T0 TS).bytes[j]?) = treePatchGet d t T0 TS FS fo nb := by
  funext j
  simp only [ReplaceMixedElf.textImage_get, ReplaceMixedElf.patch_get hs,
    ReplaceMixedElf.treeBytes_get, treePatchGet]

/-- **A patched embedded file's text fetches through `treePatchGet`** (`fetchR`). -/
theorem fetch_textImage_patch_tree {d FS : Nat} {t : PTree d} {fo : Nat} {nb : List UInt8}
    (hs : fo + nb.length ≤ (ReplaceMixedElf.treeBytes d FS t).size) (base : Word) (T0 TS : Nat) :
    (ReplaceMixedElf.textImage (ReplaceMixedElf.patchBytes (ReplaceMixedElf.treeBytes d FS t) fo nb)
      base T0 TS).fetch = fetchG (treePatchGet d t T0 TS FS fo nb) base := by
  rw [ReplaceMixedElf.fetch_eq_fetchG, textImage_patch_tree_get hs]; rfl

/-- The same text read from two leaves only. -/
def pairGet (T0 TS FS off c nxt j : Nat) : Option Byte :=
  if j < TS then (if T0 + j < FS then some (leafPair off c nxt (T0 + j)) else none).map toByte
  else none

/-- The check of the halfword at file offset `x` (pc `base + x - T0`): `cfiOk` read from the two
    leaves, only where the halfword is jump-like or the fall-through meets `D`. -/
def hwChk (base T0 TS FS : Nat) (D : Dom) (e : Word) (off c nxt x : Nat) : Bool :=
  if jumpLike ((leafPair off c nxt x).toNat + 256 * (leafPair off c nxt (x + 1)).toNat) ||
      decide (D.mem (BitVec.ofNat 64 (base + (x - T0)) + 2)) ||
      decide (D.mem (BitVec.ofNat 64 (base + (x - T0)) + 4)) then
    cfiOk (fetchG (pairGet T0 TS FS off c nxt) (BitVec.ofNat 64 base)) D e
      (BitVec.ofNat 64 (base + (x - T0)))
  else true

/-- `hwChk` at the halfword `off + r`, if it lies in the text and in `[lo, hi)`. -/
def hwAt (base T0 TS FS : Nat) (D : Dom) (e : Word) (lo hi off c nxt r : Nat) : Bool :=
  !(decide (lo ≤ off + r) && decide (off + r < hi) && decide (T0 ≤ off + r) &&
      decide (off + r < T0 + TS)) ||
    hwChk base T0 TS FS D e off c nxt (off + r)

/-- The four halfwords of the leaf at `off`. -/
def chkLeaf (base T0 TS FS : Nat) (D : Dom) (e : Word) (lo hi off c nxt : Nat) : Bool :=
  hwAt base T0 TS FS D e lo hi off c nxt 0 && hwAt base T0 TS FS D e lo hi off c nxt 2 &&
    hwAt base T0 TS FS D e lo hi off c nxt 4 && hwAt base T0 TS FS D e lo hi off c nxt 6

theorem pairGet_some {T0 TS FS off c nxt j : Nat} {a : Byte}
    (h : pairGet T0 TS FS off c nxt j = some a) : a = toByte (leafPair off c nxt (T0 + j)) := by
  unfold pairGet at h
  split at h
  · split at h
    · simp only [Option.map_some, Option.some.injEq] at h; exact h.symm
    · cases h
  · cases h

theorem cfiOk_congr {f g : Word → Option (Width × BitVec 32)} {D : Dom} {e pc : Word}
    (h : f pc = g pc) : cfiOk f D e pc = cfiOk g D e pc := by
  simp only [cfiOk, h]

/-- **The strict scan** (`e = 0`, outside `D`: no static successor in `D` at all) gives the scan
    at any entry. -/
theorem cfiOk_strict {f : Word → Option (Width × BitVec 32)} {D : Dom} {pc : Word} (e : Word)
    (h0 : ¬ D.mem 0) (h : cfiOk f D 0 pc = true) : cfiOk f D e pc = true := by
  unfold cfiOk at h ⊢
  cases hf : f pc with
  | none => simp [hf]
  | some raw =>
    cases hd : decodeFetched raw with
    | none => simp [hf, hd]
    | some op =>
      cases hs : staticSuccs pc raw.1 op with
      | none => simp [hf, hd, hs]
      | some L =>
        simp only [hf, hd, hs, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
          decide_eq_false_iff_not, beq_iff_eq] at h ⊢
        rcases h with h | h
        · exact Or.inl h
        · refine Or.inr fun t ht => ?_
          rcases h t ht with h1 | h1
          · exact Or.inl h1
          · subst h1; exact Or.inl h0

theorem cfiOk_none {f : Word → Option (Width × BitVec 32)} {D : Dom} {e pc : Word}
    (h : f pc = none) : cfiOk f D e pc = true := by
  simp [cfiOk, h]

/-- Where the halfword is not jump-like and the fall-through misses `D`, `cfiOk` holds. -/
theorem cfiOk_fall {get : Nat → Option Byte} {base : Word} {D : Dom} {e pc : Word}
    (h2 : ¬ D.mem (pc + 2)) (h4 : ¬ D.mem (pc + 4))
    (hj : ∀ a b, get (pc - base).toNat = some a → get ((pc - base).toNat + 1) = some b →
      jumpLike (a.toNat + 256 * b.toNat) = false) :
    cfiOk (fetchG get base) D e pc = true := by
  cases hf : fetchG get base pc with
  | none => exact cfiOk_none hf
  | some raw =>
    obtain ⟨_, _, a, b, ha, hb, hlow, hc⟩ := fetchG_some hf
    have hjr : jumpLike (raw.2.toNat % 65536) = false := by rw [hlow]; exact hj a b ha hb
    unfold cfiOk
    rw [hf]
    cases hd : decodeFetched raw with
    | none => simp [hd]
    | some op =>
      rcases succs_fall pc hd hc hjr with hs | hs
      · simp [hd, hs]
      · obtain ⟨wd, x⟩ := raw
        cases wd <;> simp_all [RV64Mixed.Width.bytes]

/-- The two-leaf reader agrees with the tree reader on the four bytes at text offset `j`
    (file offset `x = T0 + j` in leaf `q`, `x % 8` even so the four bytes lie in leaves `q` and
    `q + 1`). -/
theorem pairGet_eq {d : Nat} {t : PTree d} {T0 TS FS q j : Nat} (hFS : FS ≤ 8 * 2 ^ d)
    (hq : (T0 + j) / 8 = q) (hr : (T0 + j) % 8 ≤ 6) (k : Nat) (hk : k < 4) :
    pairGet T0 TS FS (8 * q) (leafAt d t q) (if q + 1 < 2 ^ d then leafAt d t (q + 1) else 0)
      (j + k) = treeGet d t T0 TS FS (j + k) := by
  unfold pairGet treeGet
  by_cases h1 : j + k < TS
  · rw [if_pos h1, if_pos h1]
    by_cases h2 : T0 + (j + k) < FS
    · rw [if_pos h2, if_pos h2]
      congr 1
      unfold leafPair
      by_cases h3 : T0 + (j + k) < 8 * q + 8
      · rw [if_pos h3]
        have e : T0 + (j + k) = 8 * q + (T0 + (j + k)) % 8 := by omega
        have hq' : q < 2 ^ d := by omega
        rw [e, getP_leaf d t q _ hq' (Nat.mod_lt _ (by omega)), ← e]
      · rw [if_neg h3]
        have hq1 : q + 1 < 2 ^ d := by omega
        rw [if_pos hq1]
        have e : T0 + (j + k) = 8 * (q + 1) + (T0 + (j + k)) % 8 := by omega
        rw [e, getP_leaf d t (q + 1) _ hq1 (Nat.mod_lt _ (by omega)), ← e]
    · rw [if_neg h2, if_neg h2]
  · rw [if_neg h1, if_neg h1]

/-- **H-cfi's scan from leaf walks**: when walks of the tree (`walkT` with `chkLeaf`) cover every
    file offset of the text, `cfiOk` holds at every pc of the text image read through the tree. -/
theorem cfiOk_of_walks {d : Nat} {t : PTree d} {base T0 TS FS : Nat} {D : Dom} {e : Word}
    (hFS : FS ≤ 8 * 2 ^ d) (hTS : T0 + TS ≤ FS) (hT0 : T0 % 2 = 0) (hb : base % 2 = 0)
    (hw : base + TS < 2 ^ 64)
    (hwalk : ∀ x, T0 ≤ x → x < T0 + TS → ∃ lo hi, lo ≤ x ∧ x < hi ∧
      walkT (chkLeaf base T0 TS FS D e lo hi) lo hi d t 0 0 = true) :
    ∀ pc, cfiOk (fetchG (treeGet d t T0 TS FS) (BitVec.ofNat 64 base)) D e pc = true := by
  intro pc
  cases hf : fetchG (treeGet d t T0 TS FS) (BitVec.ofNat 64 base) pc with
  | none => exact cfiOk_none hf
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
    have hx : 8 * q + (T0 + j) % 8 = T0 + j := by omega
    have hh : hwChk base T0 TS FS D e (8 * q) (leafAt d t q)
        (if q + 1 < 2 ^ d then leafAt d t (q + 1) else 0) (T0 + j) = true := by
      simp only [chkLeaf, Bool.and_eq_true] at ws
      obtain ⟨⟨⟨w0, w2⟩, w4⟩, w6⟩ := ws
      have pick : ∀ r, hwAt base T0 TS FS D e lo hi (8 * q) (leafAt d t q)
          (if q + 1 < 2 ^ d then leafAt d t (q + 1) else 0) r = true → 8 * q + r = T0 + j →
          hwChk base T0 TS FS D e (8 * q) (leafAt d t q)
            (if q + 1 < 2 ^ d then leafAt d t (q + 1) else 0) (T0 + j) = true := by
        intro r h e
        simp only [hwAt, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
          decide_eq_false_iff_not, e] at h
        rcases h with (((h | h) | h) | h) | h
        all_goals first | exact h | omega
      rcases hr with h | h | h | h
      · exact pick 0 w0 (by omega)
      · exact pick 2 w2 (by omega)
      · exact pick 4 w4 (by omega)
      · exact pick 6 w6 (by omega)
    have hagree := fun k (hk : k < 4) =>
      pairGet_eq (t := t) (TS := TS) hFS hq (by omega) k hk
    have hxj : T0 + j - T0 = j := by omega
    generalize (if q + 1 < 2 ^ d then leafAt d t (q + 1) else 0) = nxt at hh hagree
    unfold hwChk at hh
    rw [hxj, hpc] at hh
    split at hh
    · rw [cfiOk_congr (fetchG_congr (g := treeGet d t T0 TS FS) (base := BitVec.ofNat 64 base)
        (pc := pc) (h := pairGet T0 TS FS (8 * q) (leafAt d t q) nxt) (fun k hk => by
          rw [hj]; exact (hagree k hk).symm))]
      exact hh
    · rename_i hn
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hn
      obtain ⟨⟨hn1, hn2⟩, hn3⟩ := hn
      refine cfiOk_fall hn2 hn3 fun a' b' ha' hb' => ?_
      rw [hj] at ha' hb'
      have h0 := hagree 0 (by omega)
      simp only [Nat.add_zero] at h0
      rw [← h0] at ha'
      rw [← hagree 1 (by omega)] at hb'
      have ea := pairGet_some ha'
      have eb := pairGet_some hb'
      subst ea eb
      have e1 : T0 + (j + 1) = T0 + j + 1 := by omega
      rw [e1] at *
      simp only [toByte, BitVec.toNat_ofNat]
      have u1 := (leafPair (8 * q) (leafAt d t q) nxt (T0 + j)).toNat_lt
      have u2 := (leafPair (8 * q) (leafAt d t q) nxt (T0 + j + 1)).toNat_lt
      rw [Nat.mod_eq_of_lt u1, Nat.mod_eq_of_lt u2]
      simpa using hn1

section
variable (E : SysEnv) (imgL : Image) (P : Dom) (s0 : RV64Mixed.State)

/-- **H-dyn** (input contract): a step of a reached running state outside the region `D` whose
    instruction has no static successors (a dynamic jump `jalr`, or `ecall`, answered by the
    environment) does not land strictly inside `D`. **The original program never enters the
    replaced function partway, after an indirect jump or a system call.** -/
def DynHyp (D : Dom) (e : Word) : Prop :=
  ∀ l l', ReachedM E imgL P s0 l → inP P l → ¬ D.mem l.integer.pc → stepM E imgL l l' →
    (∀ raw op, imgL.fetch l.integer.pc = some raw → decodeFetched raw = some op →
      staticSuccs l.integer.pc raw.1 op = none) →
    AtEntry D e l'

variable {E imgL P s0}

/-- **H-cfi from the image scan and H-dyn.** -/
theorem cfiHyp_of_scan {D : Dom} {e : Word} (hscan : ∀ pc, cfiOk imgL.fetch D e pc = true)
    (h0 : AtEntry D e s0) (hdyn : DynHyp E imgL P s0 D e) : CfiHyp E imgL P s0 D e := by
  refine ⟨h0, fun l l' reach hl hD st => ?_⟩
  by_cases hdy : ∀ raw op, imgL.fetch l.integer.pc = some raw → decodeFetched raw = some op →
      staticSuccs l.integer.pc raw.1 op = none
  · exact hdyn l l' reach hl hD st hdy
  · have hex : ∃ raw op, imgL.fetch l.integer.pc = some raw ∧ decodeFetched raw = some op ∧
        staticSuccs l.integer.pc raw.1 op ≠ none := by
      apply Classical.byContradiction; intro hn; apply hdy; intro raw op hf hd
      apply Classical.byContradiction; intro hne; exact hn ⟨raw, op, hf, hd, hne⟩
    obtain ⟨raw, op, hf, hd, hL⟩ := hex
    obtain ⟨L, hL⟩ := Option.ne_none_iff_exists'.mp hL
    rcases st with sm | ⟨f, _, _⟩
    · have hmem := step_succ sm hf hd hL
      have hc := hscan l.integer.pc
      simp only [cfiOk, hD, decide_false, Bool.false_or, hf, hd, hL, List.all_eq_true] at hc
      intro _ hD'
      have := hc _ hmem
      simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, beq_iff_eq] at this
      rcases this with h | h
      · exact absurd hD' h
      · exact h
    · rw [f] at hf; cases hf
      have : decodeFetched (.ordinary, 0x00000073) = some (.integer .ecall) := by decide +kernel
      rw [this] at hd; cases hd
      simp [staticSuccs, succI] at hL

end

end NoCompiler.Rel.ReplaceMixed
