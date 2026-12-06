import NoCompiler.Rel.ReplaceMixedElf

/-!
Discharging hypotheses of the table-free mixed replacement (docs/rel/replacement.md §13, §15) by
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
open NoCompiler.Rel.ReplaceMixedElf (fetchG)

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

/-- The cheap check: decode fully (`cfiOk`) only where the halfword may be a static jump, or where
    the fall-through (`pc + 2`, `pc + 4`) meets `D`; elsewhere the only static successor is the
    fall-through, outside `D`. -/
def cheapOk (get : Nat → Option Byte) (base : Word) (D : Dom) (e pc : Word) : Bool :=
  match get (pc - base).toNat, get ((pc - base).toNat + 1) with
  | some a, some b =>
    if jumpLike (a.toNat + 256 * b.toNat) || decide (D.mem (pc + 2)) || decide (D.mem (pc + 4)) then
      cfiOk (fetchG get base) D e pc
    else true
  | _, _ => true

/-- The cheap check in natural numbers, at image offset `j` (pc `base + j`), for the region
    `[lo, lo + n)`: `cheapOk` without word arithmetic outside the jump-like halfwords. -/
def cheapN (get : Nat → Option Byte) (base lo n : Nat) (e : Word) (j : Nat) : Bool :=
  match get j, get (j + 1) with
  | some a, some b =>
    if jumpLike (a.toNat + 256 * b.toNat) ||
        (lo ≤ base + j + 2 && base + j + 2 < lo + n) || (lo ≤ base + j + 4 && base + j + 4 < lo + n) then
      cfiOk (fetchG get (BitVec.ofNat 64 base)) [(BitVec.ofNat 64 lo, n)] e (BitVec.ofNat 64 (base + j))
    else true
  | _, _ => true

/-- `f` at the offsets `j, j + 2, …` (`k` of them). -/
def scanN (f : Nat → Bool) (j : Nat) : Nat → Bool
  | 0 => true
  | k + 1 => f j && scanN f (j + 2) k

/-- `f` at the `n` pcs `pc, pc + 2, …`. -/
def scanB (f : Word → Bool) (pc : Word) : Nat → Bool
  | 0 => true
  | k + 1 => f pc && scanB f (pc + 2) k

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

section
variable (E : SysEnv) (imgL : Image) (P : Dom) (s0 : RV64Mixed.State)

/-- **H-dyn**: a step of a reached running state outside the region `D` whose instruction has
    no static successors (a dynamic jump `jalr`, or `ecall`, answered by the environment) does
    not land strictly inside `D`. -/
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
