import NoCompiler.Replacement.Mixed.DeadStack

/-!
# Dead stack after the region: the scan

`DeadStack.simW` takes one fact per step after the region, `DeadWStepHyp`: a state agreeing with
the original's as the dead map `K` and the stack map `S` allow steps to one agreeing as they allow
at the successor. Here it comes from a scan of the original's image, a kernel `decide`
(`stackOk`), with exceptions left to obligations of the original program.

At a pc of `S` the scan follows `sp` (`spStep`: unchanged, or `addi sp, sp, imm`) and the
`sp`-relative accesses:
- a load at `sp + off` must miss the window (`rdOk`);
- a store at `sp + off` of a register that agrees makes its bytes agree: they leave the window
  (`cut`);
- the window after the instruction, moved to the new `sp`, must lie in each static successor's
  (`winLe`).

Exceptions, reported as **H-deadstack** (obligations of the original program):
- `Xr`: an instruction that reads memory through another register: its reads miss the window
  (`DeadStackReadHyp`);
- `Xj`: a dynamic jump (`ret`, an indirect call): where it lands, the window covers the one before
  it (`DeadStackJumpHyp`; with `DeadX.DeadJumpHyp` for the registers).
-/

namespace NoCompiler.Rel.ReplaceMixed
open NoCompiler NoCompiler.Shared NoCompiler.Rel NoCompiler.Rel.Replace
open NoCompiler.Rel.RV64Mixed (Image Width Operation decodeFetched)

/-! ## What a step does to `sp` -/

/-- The integer register an instruction writes (none for a branch, a store, `ecall`). -/
def instrDst : Instr → Option NoCompiler.Reg
  | .lui rd _ | .auipc rd _ | .jal rd _ | .jalr rd _ _ | .load _ rd _ _ | .iop _ rd _ _
  | .addiw rd _ _ | .shift _ rd _ _ | .shiftw _ rd _ _ | .rop _ rd _ _ | .rwop _ rd _ _
  | .uop _ rd _ => some rd
  | .branch .. | .store .. | .ecall | .unimp => none

/-- How an operation moves `sp`: by `imm` for `addi sp, sp, imm`, not at all when it writes no
    `sp`; `none` otherwise. -/
def spStep : Operation → Option Word
  | .integer (.iop .addi rd rs1 imm) =>
    if rd = Reg.sp then (if rs1 = Reg.sp then some (imm.signExtend 64) else none) else some 0
  | .integer i => if instrDst i = some Reg.sp then none else some 0
  | .flw .. | .fld .. | .fsw .. | .fsd .. | .fmvToFp .. => some 0
  | .fmvFromFp _ rd _ | .lr _ rd _ | .sc _ rd _ _ | .amo _ _ rd _ _ =>
    if rd = Reg.sp then none else some 0
  | .unmodeled _ => none

theorem reg_setReg_ne {s : NoCompiler.State} {d r : NoCompiler.Reg} {v : Word} (h : d ≠ r) :
    (s.setReg d v).reg r = s.reg r := by
  unfold NoCompiler.State.setReg
  split
  · rfl
  · simp only [NoCompiler.State.reg, NoCompiler.State.upd]; simp [Ne.symm h]

theorem reg_setReg_self {s : NoCompiler.State} {r : NoCompiler.Reg} {v : Word} (h : r ≠ 0) :
    (s.setReg r v).reg r = v := by
  unfold NoCompiler.State.setReg
  simp only [h, ite_false, NoCompiler.State.reg, NoCompiler.State.upd, ite_true]

@[simp] theorem reg_setPc' (s : NoCompiler.State) (p : Word) (r : NoCompiler.Reg) :
    (s.setPc p).reg r = s.reg r := rfl

@[simp] theorem reg_setMem' (s : NoCompiler.State) (m : Word → Byte) (r : NoCompiler.Reg) :
    (s.setMem m).reg r = s.reg r := rfl

theorem sp_ne_zero : (Reg.sp : NoCompiler.Reg) ≠ 0 := by decide

/-- A base step leaves every register it does not write. -/
theorem exec_reg_other {i : Instr} {s s' : NoCompiler.State} {r : NoCompiler.Reg}
    (h : NoCompiler.exec i s = some s') (hd : instrDst i ≠ some r) : s'.reg r = s.reg r := by
  have ne : ∀ {d : NoCompiler.Reg}, instrDst i = some d → d ≠ r := fun e e' => hd (e' ▸ e)
  cases i with
  | branch op rs1 rs2 off =>
    simp only [NoCompiler.exec, NoCompiler.jumpTo] at h
    split at h
    · split at h
      · cases h; rfl
      · cases h
    · cases h; rfl
  | load op rd rs1 off =>
    simp only [NoCompiler.exec] at h
    split at h
    · cases h; simp only [reg_setPc']; exact reg_setReg_ne (ne rfl)
    · cases h
  | store op rs1 rs2 off =>
    simp only [NoCompiler.exec] at h
    split at h
    · cases h; rfl
    · cases h
  | jal rd off =>
    simp only [NoCompiler.exec, NoCompiler.jumpTo] at h
    split at h
    · cases h; simp only [reg_setPc']; exact reg_setReg_ne (ne rfl)
    · cases h
  | jalr rd rs1 off =>
    simp only [NoCompiler.exec, NoCompiler.jumpTo] at h
    split at h
    · cases h; simp only [reg_setPc']; exact reg_setReg_ne (ne rfl)
    · cases h
  | ecall => simp [NoCompiler.exec] at h
  | unimp => simp [NoCompiler.exec] at h
  | lui rd _ | auipc rd _ | iop _ rd _ _ | addiw rd _ _ | shift _ rd _ _ | shiftw _ rd _ _
  | rop _ rd _ _ | rwop _ rd _ _ | uop _ rd _ =>
    simp only [NoCompiler.exec, Option.some.injEq] at h
    subst h; simp only [reg_setPc']; exact reg_setReg_ne (ne rfl)

/-- The mixed step of an integer instruction leaves every register it does not write. -/
theorem execInteger_reg_other {w : Width} {i : Instr} {s s' : NoCompiler.State} {r : NoCompiler.Reg}
    (h : RV64Mixed.execInteger w i s = some s') (hd : instrDst i ≠ some r) : s'.reg r = s.reg r := by
  have ne : ∀ {d : NoCompiler.Reg}, instrDst i = some d → d ≠ r := fun e e' => hd (e' ▸ e)
  cases i with
  | jal rd off =>
    simp only [RV64Mixed.execInteger] at h
    split at h
    · cases h; simp only [reg_setPc']; exact reg_setReg_ne (ne rfl)
    · cases h
  | jalr rd rs1 off =>
    simp only [RV64Mixed.execInteger] at h
    split at h
    · cases h; simp only [reg_setPc']; exact reg_setReg_ne (ne rfl)
    · cases h
  | branch op rs1 rs2 off =>
    simp only [RV64Mixed.execInteger] at h
    split at h
    · split at h
      · cases h; rfl
      · cases h
    · cases h; rfl
  | _ =>
    simp only [RV64Mixed.execInteger, Option.map_eq_some_iff] at h
    obtain ⟨u, hu, rfl⟩ := h
    simp only [reg_setPc']
    exact exec_reg_other hu hd

/-- **`spStep` is what the step does to `sp`.** -/
theorem spStep_sound {w : Width} {op : Operation} {s s' : RV64Mixed.State} {d : Word}
    (h : RV64Mixed.exec w op s = some s') (hd : spStep op = some d) :
    s'.integer.reg Reg.sp = s.integer.reg Reg.sp + d := by
  cases op with
  | integer i =>
    simp only [RV64Mixed.exec, Option.map_eq_some_iff] at h
    obtain ⟨t, ht, rfl⟩ := h
    show t.reg Reg.sp = _
    by_cases ha : ∃ rd rs1 imm, i = .iop .addi rd rs1 imm
    · obtain ⟨rd, rs1, imm, rfl⟩ := ha
      simp only [RV64Mixed.execInteger, Option.map_eq_some_iff] at ht
      obtain ⟨u, hu, rfl⟩ := ht
      simp only [NoCompiler.exec, Option.some.injEq] at hu
      subst hu
      simp only [reg_setPc']
      simp only [spStep] at hd
      by_cases hr : rd = Reg.sp
      · subst hr
        by_cases h1 : rs1 = Reg.sp
        · subst h1
          simp only [ite_true, Option.some.injEq] at hd
          subst hd
          rw [reg_setReg_self sp_ne_zero]; rfl
        · simp [h1] at hd
      · simp only [hr, ite_false, Option.some.injEq] at hd
        subst hd
        rw [reg_setReg_ne hr]; simp
    · have hd' : instrDst i ≠ some Reg.sp ∧ d = 0 := by
        cases i <;> simp_all [spStep]
      rw [hd'.2, execInteger_reg_other ht hd'.1]; simp
  | flw | fld | fmvToFp =>
    simp only [RV64Mixed.exec] at h
    first | (split at h; (· cases h; simp [spStep] at hd; subst hd; simp); · cases h) |
      (cases h; simp [spStep] at hd; subst hd; simp)
  | fsw | fsd =>
    simp only [RV64Mixed.exec] at h
    split at h
    · cases h; simp [spStep] at hd; subst hd; simp
    · cases h
  | fmvFromFp dd rd fs =>
    simp only [RV64Mixed.exec, Option.some.injEq] at h
    subst h
    simp only [spStep] at hd
    by_cases hr : rd = Reg.sp
    · simp [hr] at hd
    · simp only [hr, ite_false, Option.some.injEq] at hd
      subst hd; simp only [reg_setPc']; rw [reg_setReg_ne hr]; simp
  | lr dd rd rs1 =>
    simp only [RV64Mixed.exec] at h
    simp only [spStep] at hd
    by_cases hr : rd = Reg.sp
    · simp [hr] at hd
    · simp only [hr, ite_false, Option.some.injEq] at hd
      subst hd
      split at h
      · cases h; simp only [reg_setPc']; rw [reg_setReg_ne hr]; simp
      · cases h
  | sc dd rd rs1 rs2 =>
    simp only [RV64Mixed.exec] at h
    simp only [spStep] at hd
    by_cases hr : rd = Reg.sp
    · simp [hr] at hd
    · simp only [hr, ite_false, Option.some.injEq] at hd
      subst hd
      split at h
      · split at h
        · cases h; simp only [reg_setPc']; rw [reg_setReg_ne hr]; simp
        · cases h; simp only [reg_setPc']; rw [reg_setReg_ne hr]; simp
      · cases h
  | amo aop dd rd rs1 rs2 =>
    simp only [RV64Mixed.exec] at h
    simp only [spStep] at hd
    by_cases hr : rd = Reg.sp
    · simp [hr] at hd
    · simp only [hr, ite_false, Option.some.injEq] at hd
      subst hd
      split at h
      · cases h; simp only [reg_setPc']; rw [reg_setReg_ne hr]; simp
      · cases h
  | unmodeled => simp [spStep] at hd

/-! ## Window arithmetic -/

/-- The range `a` lies in the range `b` (both `sp`-relative). -/
def ivLe (a b : Word × Nat) : Bool := decide ((a.1 - b.1).toNat + a.2 ≤ b.2)

theorem ivLe_sound {a b : Word × Nat} (h : ivLe a b = true) {sp x : Word}
    (hx : (x - (sp + a.1)).toNat < a.2) : (x - (sp + b.1)).toNat < b.2 := by
  simp only [ivLe, decide_eq_true_eq] at h
  have e : x - (sp + b.1) = (x - (sp + a.1)) + (a.1 - b.1) := by grind
  rw [e, BitVec.toNat_add]
  have := Nat.mod_le ((x - (sp + a.1)).toNat + (a.1 - b.1).toNat) (2 ^ 64)
  omega

/-- The window `W1` lies in `W2`: each range of `W1` in one of `W2`. -/
def winLe (W1 W2 : Win) : Bool := W1.all fun a => W2.any fun b => ivLe a b

theorem winLe_sound {W1 W2 : Win} (h : winLe W1 W2 = true) {sp x : Word} (hx : inWin W1 sp x) :
    inWin W2 sp x := by
  obtain ⟨a, ha, hxa⟩ := hx
  obtain ⟨b, hb, hab⟩ := List.any_eq_true.mp (List.all_eq_true.mp h a ha)
  exact ⟨b, hb, ivLe_sound hab hxa⟩

/-- The window at `sp`, relative to `sp + d`. -/
def shiftW (d : Word) (W : Win) : Win := W.map fun p => (p.1 - d, p.2)

theorem inWin_shift {W : Win} {sp x : Word} (d : Word) (h : inWin W sp x) :
    inWin (shiftW d W) (sp + d) x := by
  obtain ⟨p, hp, hx⟩ := h
  refine ⟨(p.1 - d, p.2), List.mem_map.mpr ⟨p, hp, rfl⟩, ?_⟩
  have e : sp + d + (p.1 - d) = sp + p.1 := by grind
  simpa only [e] using hx

/-- The range `p` without the `m` bytes at `c`, when they lie in it (else `p`). -/
def cut1 (c : Word) (m : Nat) (p : Word × Nat) : Win :=
  if (c - p.1).toNat + m ≤ p.2 then
    [(p.1, (c - p.1).toNat), (p.1 + BitVec.ofNat 64 ((c - p.1).toNat + m), p.2 - ((c - p.1).toNat + m))]
  else [p]

/-- The window without the `m` bytes at `c`, where they lie in one range. -/
def cut (c : Word) (m : Nat) (W : Win) : Win := W.flatMap (cut1 c m)

/-- `(2^64 - a + u) % 2^64 = u - a` for `a ≤ u < 2^64`. -/
theorem sub_mod_of_le {a u : Nat} (hau : a ≤ u) (hu : u < 2 ^ 64) :
    (2 ^ 64 - a + u) % 2 ^ 64 = u - a := by
  have : 2 ^ 64 - a + u = (u - a) + 2 ^ 64 := by omega
  rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem cut_sound {W : Win} {c : Word} {m : Nat} {sp x : Word} (h : inWin W sp x)
    (hx : ¬ (x - (sp + c)).toNat < m) : inWin (cut c m W) sp x := by
  obtain ⟨p, hp, hu⟩ := h
  have mem : ∀ q ∈ cut1 c m p, q ∈ cut c m W := fun q hq =>
    List.mem_flatMap.mpr ⟨p, hp, hq⟩
  by_cases hc : (c - p.1).toNat + m ≤ p.2
  · have e1 : x - (sp + c) = (x - (sp + p.1)) - (c - p.1) := by grind
    rw [e1, BitVec.toNat_sub] at hx
    have hlt : (c - p.1).toNat < 2 ^ 64 := (c - p.1).isLt
    have hult : (x - (sp + p.1)).toNat < 2 ^ 64 := (x - (sp + p.1)).isLt
    by_cases hua : (x - (sp + p.1)).toNat < (c - p.1).toNat
    · exact ⟨_, mem _ (by unfold cut1; simp only [hc, ↓reduceIte]; exact List.mem_cons_self), hua⟩
    · refine ⟨_, mem _ (by unfold cut1; simp only [hc, ↓reduceIte]; exact List.mem_cons_of_mem _ List.mem_cons_self), ?_⟩
      have e2 : x - (sp + (p.1 + BitVec.ofNat 64 ((c - p.1).toNat + m))) =
          (x - (sp + p.1)) - BitVec.ofNat 64 ((c - p.1).toNat + m) := by grind
      show (x - (sp + (p.1 + BitVec.ofNat 64 ((c - p.1).toNat + m)))).toNat < p.2 - ((c - p.1).toNat + m)
      rw [e2, BitVec.toNat_sub, BitVec.toNat_ofNat]
      generalize (x - (sp + p.1)).toNat = u at hx hu hult hua ⊢
      generalize (c - p.1).toNat = a at hx hc hlt hua ⊢
      rw [sub_mod_of_le (by omega) hult] at hx
      have ham : a + m ≤ u := by omega
      rw [Nat.mod_eq_of_lt (show a + m < 2 ^ 64 by omega), sub_mod_of_le ham hult]
      omega
  · exact ⟨p, mem p (by unfold cut1; simp only [hc, ↓reduceIte]; exact List.mem_cons_self), hu⟩

/-- The `m` bytes at `sp + o` miss the range `p`. -/
def rdOk1 (o : Word) (m : Nat) (p : Word × Nat) : Bool :=
  decide (p.2 ≤ (o - p.1).toNat ∧ (o - p.1).toNat + m ≤ 2 ^ 64)

/-- The `m` bytes at `sp + o` miss the window. -/
def rdOk (W : Win) (o : Word) (m : Nat) : Bool := W.all (rdOk1 o m)

theorem rdOk_sound {W : Win} {o : Word} {m : Nat} (h : rdOk W o m = true) {sp : Word} {j : Nat}
    (hj : j < m) : ¬ inWin W sp (sp + o + BitVec.ofNat 64 j) := by
  rintro ⟨p, hp, hx⟩
  have h1 := List.all_eq_true.mp h p hp
  simp only [rdOk1, decide_eq_true_eq] at h1
  have e : sp + o + BitVec.ofNat 64 j - (sp + p.1) = (o - p.1) + BitVec.ofNat 64 j := by grind
  rw [e, BitVec.toNat_add, BitVec.toNat_ofNat] at hx
  have hj' : j % 2 ^ 64 = j := Nat.mod_eq_of_lt (by omega)
  rw [hj'] at hx
  have hlt : (o - p.1).toNat + j < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt hlt] at hx
  omega

/-! ## `sp`-relative accesses -/

/-- The reads of an operation as `sp`-relative ranges, when every read is through `sp` (none for
    a read through another register). -/
def rdSp : Operation → Option (List (Word × Nat))
  | .integer (.load op _ rs1 off) =>
    if rs1 = Reg.sp then some [(off.signExtend 64, op.width)] else none
  | .integer _ => some []
  | .flw _ rs1 off => if rs1 = Reg.sp then some [(off.signExtend 64, 4)] else none
  | .fld _ rs1 off => if rs1 = Reg.sp then some [(off.signExtend 64, 8)] else none
  | .lr d _ rs1 | .amo _ d _ rs1 _ =>
    if rs1 = Reg.sp then some [(0, RV64Mixed.amoBytes d)] else none
  | _ => some []

theorem rdSp_miss {w : Width} {op : Operation} {L : List (Word × Nat)} {Z : Word → Prop}
    {s : RV64Mixed.State} (h : rdSp op = some L)
    (hm : ∀ p ∈ L, ∀ i < p.2, ¬ Z (s.integer.reg Reg.sp + p.1 + BitVec.ofNat 64 i)) :
    ∀ e ∈ RV64MixedLower.evs (w, op) s, MissesRd Z e := by
  intro e he
  cases op with
  | integer i =>
    cases i with
    | load op rd rs1 off =>
      simp only [rdSp] at h
      split at h
      · next hr =>
        cases h; subst hr
        simp only [RV64MixedLower.evs, RV64.Lower.evs, List.mem_singleton] at he
        subst he
        exact fun i hi => hm _ List.mem_cons_self i hi
      · cases h
    | store => simp only [RV64MixedLower.evs, RV64.Lower.evs, List.mem_singleton] at he; subst he; trivial
    | _ => simp [RV64MixedLower.evs, RV64.Lower.evs] at he
  | flw _ rs1 off | fld _ rs1 off =>
    simp only [rdSp] at h
    split at h
    · next hr =>
      cases h; subst hr
      simp only [RV64MixedLower.evs, List.mem_singleton] at he
      subst he
      exact fun i hi => hm _ List.mem_cons_self i hi
    · cases h
  | lr d _ rs1 =>
    simp only [rdSp] at h
    split at h
    · next hr =>
      cases h; subst hr
      simp only [RV64MixedLower.evs, List.mem_singleton] at he
      subst he
      intro i hi
      have := hm _ List.mem_cons_self i hi
      simpa using this
    · cases h
  | amo _ d _ rs1 _ =>
    simp only [rdSp] at h
    split at h
    · next hr =>
      cases h; subst hr
      simp only [RV64MixedLower.evs] at he
      split at he
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        · intro i hi; simpa using hm _ List.mem_cons_self i hi
        · trivial
      · simp only [List.mem_singleton] at he; subst he
        intro i hi; simpa using hm _ List.mem_cons_self i hi
    · cases h
  | fsw | fsd =>
    simp only [RV64MixedLower.evs, List.mem_singleton] at he; subst he; trivial
  | sc =>
    simp only [RV64MixedLower.evs] at he
    split at he
    · simp only [List.mem_singleton] at he; subst he; trivial
    · cases he
  | fmvToFp | fmvFromFp | unmodeled => simp [RV64MixedLower.evs] at he

/-- An integer store through `sp`: its offset, width and value register. -/
def wrSp : Operation → Option (Word × Nat × NoCompiler.Reg)
  | .integer (.store op rs1 rs2 off) =>
    if rs1 = Reg.sp then some (off.signExtend 64, op.width, rs2) else none
  | _ => none

theorem stOp_width_lt (op : StOp) : op.width < 2 ^ 64 := by cases op <;> decide

/-- **A store through `sp` of a register two states agree on, and `sp`, makes its bytes agree.** -/
theorem wrSp_agree {w : Width} {op : Operation} {s s' t t' : RV64Mixed.State}
    {c : Word} {m : Nat} {r : NoCompiler.Reg}
    (hs : RV64Mixed.exec w op s = some s') (ht : RV64Mixed.exec w op t = some t')
    (h : wrSp op = some (c, m, r)) (hsp : s.integer.reg Reg.sp = t.integer.reg Reg.sp)
    (hr : s.integer.reg r = t.integer.reg r) {x : Word}
    (hx : (x - (s.integer.reg Reg.sp + c)).toNat < m) : s'.integer.mem x = t'.integer.mem x := by
  cases op with
  | integer i =>
    cases i with
    | store sop rs1 rs2 off =>
      simp only [wrSp] at h
      split at h
      · next h1 =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        subst h1
        simp only [RV64Mixed.exec, RV64Mixed.execInteger, Option.map_eq_some_iff] at hs ht
        obtain ⟨u, hu, rfl⟩ := hs
        obtain ⟨v, hv, rfl⟩ := ht
        obtain ⟨u1, hu1, rfl⟩ := hu
        obtain ⟨v1, hv1, rfl⟩ := hv
        simp only [NoCompiler.exec] at hu1 hv1
        split at hu1
        · split at hv1
          · cases hu1; cases hv1
            show NoCompiler.writeLE _ _ _ _ x = NoCompiler.writeLE _ _ _ _ x
            rw [NoCompiler.Typed.Bytes.writeLE_apply _ _ _ (stOp_width_lt sop),
              NoCompiler.Typed.Bytes.writeLE_apply _ _ _ (stOp_width_lt sop)]
            simp only [NoCompiler.ea] at hx ⊢
            have hx' : (x - (t.integer.reg Reg.sp + BitVec.signExtend 64 off)).toNat < sop.width :=
              hsp ▸ hx
            simp only [hx', ↓reduceIte, hr, hsp]
          · cases hv1
        · cases hu1
      · cases h
    | _ => simp [wrSp] at h
  | _ => simp [wrSp] at h

end NoCompiler.Rel.ReplaceMixed
