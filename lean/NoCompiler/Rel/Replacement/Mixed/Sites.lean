import NoCompiler.Rel.Replacement.Mixed.Entry

/-!
Generalising the H-cfi and H-entry scans of the mixed replacement (docs/implementation/replacement-notes.md §19)
beyond person:
- **exceptions `X`**: pcs never executed (they lie inside an instruction of the original, where a
  halfword decodes to a jump into the region). The scan checks every other pc, and that no static
  successor lands in `X`. A dynamic step never lands in `X` (**H-dynx**, input contract).
- **static entry sites `S`**: a static jump into the region is allowed at the entry from a pc of
  `S` (a `jal ra` call, or a `jal x0` tail jump).
- **tail sites**: an entry site may be a tail jump (`jal`/`jalr` writing neither `ra` nor `sp`),
  which leaves `ra` as it is. At a tail site `ra` is 4-aligned and outside the region
  (**H-tailra**, input contract).
-/
namespace NoCompiler.Rel.ReplaceMixed
open NoCompiler NoCompiler.Shared NoCompiler.Rel
open NoCompiler.Rel.RV64Mixed (Image Width Operation decodeFetched)
open NoCompiler.Rel.ReplaceCtxRV64 (SysEnv regionDL)
open NoCompiler.Rel.ReplaceMixedElf (fetchG fetchG_congr PTree getP leafByte toByte)

/-! ## The scan with exceptions -/

/-- At `pc`: an exception (`X`), or every static successor avoids `X` and, outside `D`, lies
    outside `D` or is the entry `e` reached from a static entry site (`S`). -/
def cfiOkS (fetch : Word → Option (Width × BitVec 32)) (D : Dom) (e : Word) (X S : List Word)
    (pc : Word) : Bool :=
  decide (pc ∈ X) ||
    match fetch pc with
    | none => true
    | some raw =>
      match decodeFetched raw with
      | none => true
      | some op =>
        match staticSuccs pc raw.1 op with
        | none => true
        | some L => L.all (fun t => !decide (t ∈ X)) &&
            (decide (D.mem pc) || L.all fun t => !decide (D.mem t) || (t == e && decide (pc ∈ S)))

theorem cfiOkS_congr {f g : Word → Option (Width × BitVec 32)} {D : Dom} {e : Word}
    {X S : List Word} {pc : Word} (h : f pc = g pc) :
    cfiOkS f D e X S pc = cfiOkS g D e X S pc := by
  simp only [cfiOkS, h]

theorem cfiOkS_none {f : Word → Option (Width × BitVec 32)} {D : Dom} {e : Word}
    {X S : List Word} {pc : Word} (h : f pc = none) : cfiOkS f D e X S pc = true := by
  simp [cfiOkS, h]

/-- Where the halfword is not jump-like and the fall-through misses `D` and `X`, `cfiOkS` holds. -/
theorem cfiOkS_fall {get : Nat → Option Byte} {base : Word} {D : Dom} {e : Word}
    {X S : List Word} {pc : Word}
    (h2 : ¬ D.mem (pc + 2)) (h4 : ¬ D.mem (pc + 4)) (x2 : ¬ pc + 2 ∈ X) (x4 : ¬ pc + 4 ∈ X)
    (hj : ∀ a b, get (pc - base).toNat = some a → get ((pc - base).toNat + 1) = some b →
      jumpLike (a.toNat + 256 * b.toNat) = false) :
    cfiOkS (fetchG get base) D e X S pc = true := by
  cases hf : fetchG get base pc with
  | none => exact cfiOkS_none hf
  | some raw =>
    obtain ⟨_, _, a, b, ha, hb, hlow, hc⟩ := fetchG_some hf
    have hjr : jumpLike (raw.2.toNat % 65536) = false := by rw [hlow]; exact hj a b ha hb
    unfold cfiOkS
    rw [hf]
    cases hd : decodeFetched raw with
    | none => simp [hd]
    | some op =>
      rcases succs_fall pc hd hc hjr with hs | hs
      · simp [hd, hs]
      · obtain ⟨wd, x⟩ := raw
        cases wd <;> simp_all [RV64Mixed.Width.bytes]

/-- The check of the halfword at file offset `x` (pc `base + x - T0`): `cfiOkS` read from the two
    leaves, only where the halfword is jump-like or the fall-through meets `D` or `X`. -/
def hwChkS (base T0 TS FS : Nat) (D : Dom) (e : Word) (X S : List Word) (off c nxt x : Nat) : Bool :=
  if jumpLike ((leafPair off c nxt x).toNat + 256 * (leafPair off c nxt (x + 1)).toNat) ||
      decide (D.mem (BitVec.ofNat 64 (base + (x - T0)) + 2)) ||
      decide (D.mem (BitVec.ofNat 64 (base + (x - T0)) + 4)) ||
      decide (BitVec.ofNat 64 (base + (x - T0)) + 2 ∈ X) ||
      decide (BitVec.ofNat 64 (base + (x - T0)) + 4 ∈ X) then
    cfiOkS (fetchG (pairGet T0 TS FS off c nxt) (BitVec.ofNat 64 base)) D e X S
      (BitVec.ofNat 64 (base + (x - T0)))
  else true

/-- `hwChk` at the halfword `off + r`, if it lies in the text and in `[lo, hi)`. -/
def hwAtS (base T0 TS FS : Nat) (D : Dom) (e : Word) (X S : List Word) (lo hi off c nxt r : Nat) : Bool :=
  !(decide (lo ≤ off + r) && decide (off + r < hi) && decide (T0 ≤ off + r) &&
      decide (off + r < T0 + TS)) ||
    hwChkS base T0 TS FS D e X S off c nxt (off + r)

/-- The four halfwords of the leaf at `off`. -/
def chkLeafS (base T0 TS FS : Nat) (D : Dom) (e : Word) (X S : List Word) (lo hi off c nxt : Nat) : Bool :=
  hwAtS base T0 TS FS D e X S lo hi off c nxt 0 && hwAtS base T0 TS FS D e X S lo hi off c nxt 2 &&
    hwAtS base T0 TS FS D e X S lo hi off c nxt 4 && hwAtS base T0 TS FS D e X S lo hi off c nxt 6

/-- **The scan with exceptions from leaf walks**: when walks of the tree (`walkT` with `chkLeafS`) cover every
    file offset of the text, `cfiOkS` holds at every pc of the text image read through the tree. -/
theorem cfiOkS_of_walks {d : Nat} {t : PTree d} {base T0 TS FS : Nat} {D : Dom} {e : Word}
    {X S : List Word}
    (hFS : FS ≤ 8 * 2 ^ d) (hTS : T0 + TS ≤ FS) (hT0 : T0 % 2 = 0) (hb : base % 2 = 0)
    (hw : base + TS < 2 ^ 64)
    (hwalk : ∀ x, T0 ≤ x → x < T0 + TS → ∃ lo hi, lo ≤ x ∧ x < hi ∧
      walkT (chkLeafS base T0 TS FS D e X S lo hi) lo hi d t 0 0 = true) :
    ∀ pc, cfiOkS (fetchG (treeGet d t T0 TS FS) (BitVec.ofNat 64 base)) D e X S pc = true := by
  intro pc
  cases hf : fetchG (treeGet d t T0 TS FS) (BitVec.ofNat 64 base) pc with
  | none => exact cfiOkS_none hf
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
    have hh : hwChkS base T0 TS FS D e X S (8 * q) (leafAt d t q)
        (if q + 1 < 2 ^ d then leafAt d t (q + 1) else 0) (T0 + j) = true := by
      simp only [chkLeafS, Bool.and_eq_true] at ws
      obtain ⟨⟨⟨w0, w2⟩, w4⟩, w6⟩ := ws
      have pick : ∀ r, hwAtS base T0 TS FS D e X S lo hi (8 * q) (leafAt d t q)
          (if q + 1 < 2 ^ d then leafAt d t (q + 1) else 0) r = true → 8 * q + r = T0 + j →
          hwChkS base T0 TS FS D e X S (8 * q) (leafAt d t q)
            (if q + 1 < 2 ^ d then leafAt d t (q + 1) else 0) (T0 + j) = true := by
        intro r h e
        simp only [hwAtS, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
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
    unfold hwChkS at hh
    rw [hxj, hpc] at hh
    split at hh
    · rw [cfiOkS_congr (fetchG_congr (g := treeGet d t T0 TS FS) (base := BitVec.ofNat 64 base)
        (pc := pc) (h := pairGet T0 TS FS (8 * q) (leafAt d t q) nxt) (fun k hk => by
          rw [hj]; exact (hagree k hk).symm))]
      exact hh
    · rename_i hn
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hn
      obtain ⟨⟨⟨⟨hn1, hn2⟩, hn3⟩, hn4⟩, hn5⟩ := hn
      refine cfiOkS_fall hn2 hn3 hn4 hn5 fun a' b' ha' hb' => ?_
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


/-! ## Reached states avoid the exceptions, and H-cfi -/

section
variable (E : SysEnv) (imgL : Image) (P : Dom) (s0 : RV64Mixed.State)

/-- A step of a running state whose instruction has no static successors: a dynamic jump
    (`jalr`), or `ecall`, answered by the environment. -/
def Dynamic (l : RV64Mixed.State) : Prop :=
  ∀ raw op, imgL.fetch l.integer.pc = some raw → decodeFetched raw = some op →
    staticSuccs l.integer.pc raw.1 op = none

/-- **H-dynx** (input contract): a dynamic step of a reached running state (an indirect jump,
    or a system call's return) does not land at a pc of `X`. **The original program never jumps
    indirectly, or returns from a system call, into the middle of one of its instructions.** -/
def DynXHyp (X : List Word) : Prop :=
  ∀ l l', ReachedM E imgL P s0 l → inP P l → stepM E imgL l l' → Dynamic imgL l →
    live l' → l'.integer.pc ∉ X

variable {E imgL P s0}

/-- A step that is not dynamic goes to a static successor of the fetched instruction. -/
theorem static_step {l l' : RV64Mixed.State} (st : stepM E imgL l l') (hn : ¬ Dynamic imgL l) :
    ∃ raw op L, imgL.fetch l.integer.pc = some raw ∧ decodeFetched raw = some op ∧
      staticSuccs l.integer.pc raw.1 op = some L ∧ l'.integer.pc ∈ L := by
  have hex : ∃ raw op, imgL.fetch l.integer.pc = some raw ∧ decodeFetched raw = some op ∧
      staticSuccs l.integer.pc raw.1 op ≠ none := by
    apply Classical.byContradiction; intro h; apply hn; intro raw op hf hd
    apply Classical.byContradiction; intro hne; exact h ⟨raw, op, hf, hd, hne⟩
  obtain ⟨raw, op, hf, hd, hL⟩ := hex
  obtain ⟨L, hL⟩ := Option.ne_none_iff_exists'.mp hL
  rcases st with sm | ⟨f, _, _⟩
  · exact ⟨raw, op, L, hf, hd, hL, step_succ sm hf hd hL⟩
  · rw [f] at hf; cases hf
    rw [decode_ecall] at hd; cases hd
    simp [staticSuccs, succI] at hL

/-- **Reached running states avoid the exceptions.** -/
theorem notX_reached {D : Dom} {e : Word} {X S : List Word}
    (hscan : ∀ pc, cfiOkS imgL.fetch D e X S pc = true)
    (h0 : live s0 → s0.integer.pc ∉ X) (hdx : DynXHyp E imgL P s0 X)
    {l : RV64Mixed.State} (reach : ReachedM E imgL P s0 l) : live l → l.integer.pc ∉ X := by
  refine steps_inv (Q := fun l => live l → l.integer.pc ∉ X) reach h0 fun l l' rl hl st J => ?_
  intro hl'
  by_cases hdy : Dynamic imgL l
  · exact hdx l l' rl hl st hdy hl'
  · obtain ⟨raw, op, L, hf, hd, hL, hmem⟩ := static_step st hdy
    have hc := hscan l.integer.pc
    simp only [cfiOkS, J hl.2, decide_false, Bool.false_or, hf, hd, hL, Bool.and_eq_true,
      List.all_eq_true] at hc
    have := hc.1 _ hmem
    simpa using this

/-- **H-cfi from the scan with exceptions**, H-dyn and H-dynx. -/
theorem cfiHyp_of_scanS {D : Dom} {e : Word} {X S : List Word}
    (hscan : ∀ pc, cfiOkS imgL.fetch D e X S pc = true)
    (h0 : AtEntry D e s0) (hx0 : live s0 → s0.integer.pc ∉ X)
    (hdyn : DynHyp E imgL P s0 D e) (hdx : DynXHyp E imgL P s0 X) : CfiHyp E imgL P s0 D e := by
  refine ⟨h0, fun l l' reach hl hD st => ?_⟩
  by_cases hdy : Dynamic imgL l
  · exact hdyn l l' reach hl hD st hdy
  · obtain ⟨raw, op, L, hf, hd, hL, hmem⟩ := static_step st hdy
    have hX := notX_reached hscan hx0 hdx reach hl.2
    have hc := hscan l.integer.pc
    simp only [cfiOkS, hX, decide_false, Bool.false_or, hf, hd, hL, Bool.and_eq_true,
      List.all_eq_true, hD] at hc
    intro _ hD'
    have := hc.2 _ hmem
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, Bool.and_eq_true,
      beq_iff_eq, decide_eq_true_eq] at this
    rcases this with h | h
    · exact absurd hD' h
    · exact h.1

end

end NoCompiler.Rel.ReplaceMixed
