import NoCompiler.Rel.Replacement.Mixed.DeadStack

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
open NoCompiler.Rel.ReplaceCtxRV64 (SysEnv)
open NoCompiler.Rel.Replace.Safe (FaultFreeS TermS)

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

/-- The window `W1` lies in `W2`: each nonempty range of `W1` in one of `W2`. -/
def winLe (W1 W2 : Win) : Bool := W1.all fun a => a.2 == 0 || W2.any fun b => ivLe a b

theorem winLe_sound {W1 W2 : Win} (h : winLe W1 W2 = true) {sp x : Word} (hx : inWin W1 sp x) :
    inWin W2 sp x := by
  obtain ⟨a, ha, hxa⟩ := hx
  rcases Bool.or_eq_true _ _ ▸ List.all_eq_true.mp h a ha with h0 | hany
  · simp only [beq_iff_eq] at h0; omega
  · obtain ⟨b, hb, hab⟩ := List.any_eq_true.mp hany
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

/-! ## The scan -/

/-- The window after the instruction at `pc`, relative to the old `sp`: the bytes a store through
    `sp` writes leave it when the stored register and `sp` agree there. -/
def cutW (K : DeadMap) (pc : Word) (op : Operation) (W : Win) : Win :=
  match wrSp op with
  | some (c, m, r) => if vAt K pc (some r) && vAt K pc (some Reg.sp) then cut c m W else W
  | none => W

/-- The stack-map entry at `pc` (not an `ecall`): `sp` followed (`spStep`), the reads through `sp`
    missing the window (else `pc` is in `Xr`), and the window after it, moved to the new `sp`,
    within each static successor's (else `pc` is in `Xj`). A pc that fetches or decodes nothing
    has no step. -/
def stackStepOk (fetch : Word → Option (Width × BitVec 32)) (K : DeadMap) (S : StackMap)
    (Xr Xj : List Word) (pc : Word) : Bool :=
  match fetch pc with
  | some raw =>
    match decodeFetched raw with
    | some op =>
      match spStep op with
      | none => false
      | some d =>
        (Xr.contains pc ||
          match rdSp op with
          | some L => L.all fun p => rdOk (wAt S pc) p.1 p.2
          | none => false) &&
        (Xj.contains pc ||
          match staticSuccs pc raw.1 op with
          | some L => L.all fun q => winLe (shiftW d (cutW K pc op (wAt S pc))) (wAt S q)
          | none => false)
    | none => true
  | none => true

/-- **The stack map's check**: no pc of the region, and each entry not an `ecall` checked
    (`stackStepOk`); an `ecall` is H-sys's (`SysHypW`). -/
def stackOk (fetch : Word → Option (Width × BitVec 32)) (D : Dom) (K : DeadMap) (S : StackMap)
    (Xr Xj : List Word) : Bool :=
  S.all fun p => !decide (D.mem p.1) &&
    (decide (fetch p.1 = some (.ordinary, 0x00000073)) || stackStepOk fetch K S Xr Xj p.1)

theorem lookup_memS : ∀ {S : StackMap} {pc : Word} {W : Win}, S.lookup pc = some W → (pc, W) ∈ S
  | [], _, _, h => by simp at h
  | (a, b) :: t, pc, W, h => by
    by_cases e : pc = a
    · subst e; simp at h; subst h; exact List.mem_cons_self
    · have hb : (pc == a) = false := by simp [e]
      have : List.lookup pc ((a, b) :: t) = List.lookup pc t := by
        simp only [List.lookup, hb]
      rw [this] at h
      exact List.mem_cons_of_mem _ (lookup_memS h)

theorem stackOk_mem {fetch : Word → Option (Width × BitVec 32)} {D : Dom} {K : DeadMap}
    {S : StackMap} {Xr Xj : List Word} (h : stackOk fetch D K S Xr Xj = true) {pc : Word}
    {W : Win} (hk : S.lookup pc = some W) :
    ¬ D.mem pc ∧ (fetch pc ≠ some (.ordinary, 0x00000073) → stackStepOk fetch K S Xr Xj pc = true) := by
  have := List.all_eq_true.mp h _ (lookup_memS hk)
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, Bool.or_eq_true,
    decide_eq_true_eq] at this
  exact ⟨this.1, fun hne => this.2.resolve_left hne⟩

/-- A read misses two sets: it misses their union. -/
theorem missesRd_or {Z1 Z2 : Word → Prop} {e : Ev 64} (h1 : MissesRd Z1 e) (h2 : MissesRd Z2 e) :
    MissesRd (fun x => Z1 x ∨ Z2 x) e := by
  cases e with
  | rd a n => exact fun i hi h => h.elim (h1 i hi) (h2 i hi)
  | wr => trivial

section
variable (E : SysEnv) (imgL : Image) (P : Dom) (s0 : RV64Mixed.State)

/-- **H-deadstack (reads)**: at a reached state at a pc of `Xr`, the instruction's reads miss the
    window there. An obligation of the original program: it reads no stack byte the region left
    different before writing it. -/
def DeadStackReadHyp (S : StackMap) (Xr : List Word) : Prop :=
  ∀ l, ReachedM E imgL P s0 l → inP P l → Xr.contains l.integer.pc = true → ∀ raw op,
    imgL.fetch l.integer.pc = some raw → decodeFetched raw = some op →
    ∀ e ∈ RV64MixedLower.evs (raw.1, op) l,
      MissesRd (fun x => inWin (wAt S l.integer.pc) (l.integer.reg Reg.sp) x) e

/-- **H-deadstack (jumps)**: a reached step from a pc of `Xj` (a dynamic jump) lands where the
    window covers the one before it. An obligation of the original program: a `ret` of a function
    the continuation calls returns to a return site the stack map lists. -/
def DeadStackJumpHyp (S : StackMap) (Xj : List Word) : Prop :=
  ∀ l l', ReachedM E imgL P s0 l → inP P l → Xj.contains l.integer.pc = true →
    RV64Mixed.Step imgL Perm.top l l' →
    ∀ x, inWin (wAt S l.integer.pc) (l.integer.reg Reg.sp) x →
      inWin (wAt S l'.integer.pc) (l'.integer.reg Reg.sp) x

end

theorem view_reg (s : RV64Mixed.State) (r : NoCompiler.Reg) :
    (RV64MixedLower.view s).reg (some r) = s.integer.reg r := rfl

theorem view_mem (s : RV64Mixed.State) (x : Word) :
    (RV64MixedLower.view s).mem x = s.integer.mem x := rfl

/-- The register part of a step at a pc of the dead map, for one state (as
    `deadStepHyp_of_scanX`, with the reads' miss set of that state). -/
theorem deadRegStep {E : SysEnv} {imgL : Image} {P : Dom} {s0 : RV64Mixed.State} {D : Dom}
    {Z1 : Word → Prop} {K : DeadMap} {Xd : List Word} {l t l' : RV64Mixed.State}
    (hdead : deadOkX imgL.fetch D K Xd = true) (hjump : DeadJumpHyp E imgL P s0 K Xd)
    (reach : ReachedM E imgL P s0 l) (hl : inP P l) (hs : imgL.fetch l.integer.pc ≠ some (.ordinary, 0x00000073))
    (miss : ∀ raw op, imgL.fetch l.integer.pc = some raw → decodeFetched raw = some op →
      ∀ e ∈ RV64MixedLower.evs (raw.1, op) l, MissesRd Z1 e)
    (ag : AgV (vAt K l.integer.pc) Z1 l t) (st : RV64Mixed.Step imgL Perm.top l l') :
    ∃ t', RV64Mixed.Step imgL Perm.top t t' ∧ AgV (vAt K l'.integer.pc) Z1 l' t' := by
  cases hks : K.lookup l.integer.pc with
  | none =>
    rw [vAt_none hks] at ag
    obtain ⟨t', st', ag'⟩ := step_congrM (imgR := imgL) st rfl miss ag
    exact ⟨t', st', agV_mono (fun _ _ => rfl) ag'⟩
  | some ks =>
    have ⟨_, _, hj, hstep⟩ := deadOkX_mem hdead hks
    cases hx : Xd.contains l.integer.pc with
    | false => exact step_congrV (imgR := imgL) st (hstep hs hx) rfl miss ag
    | true =>
      have hjo := hj hs hx
      unfold deadJumpOk at hjo
      cases hp : postAt imgL.fetch K l.integer.pc with
      | none => rw [hp] at hjo; cases hjo
      | some a =>
        rw [hp] at hjo
        have hcov := hjump l l' reach hl hx st
        unfold postV at hcov; rw [hp] at hcov
        exact step_congr_post st hp (flagBit_all _ hjo) (fun r hr => vLe_sound hcov r hr) miss ag

/-- **The scans (dead registers with exceptions, stack map with exceptions) and their
    obligations give the step fact with a dead stack.** -/
theorem deadWStepHyp_of_scan {E : SysEnv} {imgL : Image} {P : Dom} {s0 : RV64Mixed.State}
    {D : Dom} {Z : Word → Prop} {K : DeadMap} {S : StackMap} {Xd Xr Xj : List Word}
    (hdead : deadOkX imgL.fetch D K Xd = true) (hjump : DeadJumpHyp E imgL P s0 K Xd)
    (hstack : stackOk imgL.fetch D K S Xr Xj = true) (hmiss : MissHypM E imgL P s0 D Z)
    (hrd : DeadStackReadHyp E imgL P s0 S Xr) (hjs : DeadStackJumpHyp E imgL P s0 S Xj) :
    DeadWStepHyp E imgL P s0 Z K S := by
  intro l t l' reach hl hm hs ag st
  have hD : ¬ D.mem l.integer.pc := by
    cases hk : K.lookup l.integer.pc with
    | some ks => exact (deadOkX_mem hdead hk).1
    | none =>
      cases hw : S.lookup l.integer.pc with
      | some W => exact (stackOk_mem hstack hw).1
      | none => simp [hk, hw] at hm
  -- the window part of the step's reads
  have missW : ∀ raw op, imgL.fetch l.integer.pc = some raw → decodeFetched raw = some op →
      ∀ e ∈ RV64MixedLower.evs (raw.1, op) l,
        MissesRd (fun x => inWin (wAt S l.integer.pc) (l.integer.reg Reg.sp) x) e := by
    intro raw op hf hd e he
    cases hw : S.lookup l.integer.pc with
    | none =>
      cases e with
      | rd a n => intro i _ h; rw [wAt_none hw] at h; exact inWin_nil h
      | wr => trivial
    | some W =>
      have hk := (stackOk_mem hstack hw).2 hs
      unfold stackStepOk at hk
      rw [hf] at hk; simp only at hk; rw [hd] at hk; simp only at hk
      cases hsp : spStep op with
      | none => rw [hsp] at hk; cases hk
      | some dd =>
        rw [hsp] at hk
        simp only [Bool.and_eq_true, Bool.or_eq_true] at hk
        rcases hk.1 with hx | hr
        · exact hrd l reach hl hx raw op hf hd e he
        · cases hL : rdSp op with
          | none => rw [hL] at hr; cases hr
          | some L =>
            rw [hL] at hr
            exact rdSp_miss hL (fun p hp i hi => rdOk_sound (List.all_eq_true.mp hr p hp) hi) e he
  have miss1 : ∀ raw op, imgL.fetch l.integer.pc = some raw → decodeFetched raw = some op →
      ∀ e ∈ RV64MixedLower.evs (raw.1, op) l, MissesRd (zW Z S l) e :=
    fun raw op hf hd e he => missesRd_or (hmiss l reach hl hD raw op hf hd e he) (missW raw op hf hd e he)
  obtain ⟨t', st', ag1⟩ := deadRegStep hdead hjump reach hl hs miss1 ag st
  refine ⟨t', st', ⟨ag1.reg, ag1.flag, fun x hx => ?_, ag1.pc, ag1.aux⟩⟩
  simp only [zW, not_or] at hx
  by_cases h1 : zW Z S l x
  · rcases h1 with hz | hwin
    · exact absurd hz hx.1
    · cases hw : S.lookup l.integer.pc with
      | none => rw [wAt_none hw] at hwin; exact absurd hwin inWin_nil
      | some W =>
        have hk := (stackOk_mem hstack hw).2 hs
        have st0 := st
        cases st0 with
        | @exec raw op f d live allowed run =>
          by_cases hcase : ∃ c m r, wrSp op = some (c, m, r) ∧
              (vAt K l.integer.pc (some r) && vAt K l.integer.pc (some Reg.sp)) = true ∧
              (x - (l.integer.reg Reg.sp + c)).toNat < m
          · -- a byte the store writes: both write the same
            obtain ⟨c, m, r, hwr, hv, hin⟩ := hcase
            simp only [Bool.and_eq_true] at hv
            have st1 := st'
            cases st1 with
            | @exec raw' op' f' d' live' allowed' run' =>
              have hpc : t.integer.pc = l.integer.pc := (agV_pc ag).symm
              rw [hpc, f] at f'; cases f'
              rw [d] at d'; cases d'
              exact wrSp_agree run run' hwr (ag.reg (some Reg.sp) hv.2) (ag.reg (some r) hv.1) hin
          · exfalso
            apply hx.2
            unfold stackStepOk at hk
            rw [f] at hk; simp only at hk; rw [d] at hk; simp only at hk
            cases hsp : spStep op with
            | none => rw [hsp] at hk; cases hk
            | some dd =>
              rw [hsp] at hk
              simp only [Bool.and_eq_true, Bool.or_eq_true] at hk
              rcases hk.2 with hxj | hsucc
              · exact hjs l l' reach hl hxj st x hwin
              · cases hL : staticSuccs l.integer.pc raw.1 op with
                | none => rw [hL] at hsucc; cases hsucc
                | some L =>
                  rw [hL] at hsucc
                  have hq := step_succ st f d hL
                  have hle := List.all_eq_true.mp hsucc _ hq
                  rw [spStep_sound run hsp]
                  apply winLe_sound hle
                  apply inWin_shift
                  unfold cutW
                  cases hwr : wrSp op with
                  | none => exact hwin
                  | some cmr =>
                    obtain ⟨c, m, r⟩ := cmr
                    simp only
                    split
                    · next hv => exact cut_sound hwin (fun hin => hcase ⟨c, m, r, hwr, hv, hin⟩)
                    · exact hwin
  · exact ag1.mem x h1


/-! ## H-sys with a dead stack -/

section
variable (E : SysEnv) (imgL : Image) (P : Dom) (s0 : RV64Mixed.State)

/-- **H-deadstack (system calls)**: at a reached running `ecall`, the call's memory footprint
    misses the window there, and the window after the call covers it. An obligation of the
    original program (no system call reads a stack byte the region left different; the kernel
    keeps `sp`, and the stack map lists the return pc with that window). -/
def SysStackHyp (foot : NoCompiler.State → Word → Prop) (S : StackMap) : Prop :=
  ∀ l, ReachedM E imgL P s0 l → live l → imgL.fetch l.integer.pc = some (.ordinary, 0x00000073) →
    (∀ x, foot l.integer x → ¬ inWin (wAt S l.integer.pc) (l.integer.reg Reg.sp) x) ∧
    ∀ x, inWin (wAt S l.integer.pc) (l.integer.reg Reg.sp) x →
      inWin (wAt S (E.next l.integer).pc) ((E.next l.integer).reg Reg.sp) x

end

/-- **H-sys with dead registers and a dead stack** from register locality (environment
    assumption), H-sysmiss, H-sysdead and H-deadstack (system calls), the dead map checked, no
    `ecall` in the region and the images fetching the same outside it. -/
theorem sysHypW_of_regs {E : SysEnv} {imgL imgR : Image} {P : Dom} {s0 : RV64Mixed.State}
    {foot : NoCompiler.State → Word → Prop} {regs : NoCompiler.State → List NoCompiler.Reg}
    {Z : Word → Prop} {D : Dom} {K : DeadMap} {S : StackMap} {Xd : List Word}
    (hloc : EnvRegs E foot regs) (hmiss : SysMissHyp E imgL P s0 foot Z)
    (hsd : SysDeadHyp E imgL P s0 regs K) (hss : SysStackHyp E imgL P s0 foot S)
    (hdead : deadOkX imgL.fetch D K Xd = true)
    (hno : ∀ pc, D.mem pc → noEcall imgL.fetch pc = true)
    (hfetch : ∀ pc, ¬ D.mem pc → imgL.fetch pc = imgR.fetch pc) :
    SysHypW E imgL imgR P s0 Z K S := by
  intro l r l' reach _ hf ag st
  rcases st with sm | ⟨_, hl, rfl⟩
  · exact absurd hf sm.notSyscall
  · have hD : ¬ D.mem l.integer.pc := fun hD => by
      have := hno _ hD
      simp [noEcall, hf] at this
    have hfp := (agV_parts ag).2.2.2
    obtain ⟨hfw, hcov⟩ := hss l reach hl hf
    refine ⟨{r with integer := E.next r.integer}, .inr ⟨?_, ?_, rfl⟩, ?_⟩
    · rw [← agV_pc ag, ← hfetch _ hD]; exact hf
    · rw [← (agV_parts ag).2.2.1]; exact hl
    · have h1 := hloc.1 (zW Z S l) _ _ _ (agV_int ag)
        (fun x hx h => h.elim (hmiss l reach hf hl x hx) (hfw x hx)) (hsd l reach hl hf)
      refine agV_mono ?_ (agV_monoZ ?_ (agV_of h1 hfp))
      · intro x hx
        unfold vSt at hx
        split at hx
        · next hlv =>
          have hpc : (E.next l.integer).pc = l.integer.pc + 4 := hloc.2 _ hlv
          change vAt K (E.next l.integer).pc x = true at hx
          rw [hpc] at hx
          cases hk : K.lookup l.integer.pc with
          | none => rw [vAt_none hk]
          | some ks => exact vLe_sound ((deadOkX_mem hdead hk).2.1 hf) x hx
        · cases hx
      · intro x hx
        rcases hx with hz | hw
        · exact Or.inl hz
        · exact Or.inr (hcov x hw)


/-! ## H-exit for the stack -/

/-- The window `[-N, 0)` below `sp`: the region's stack zone. -/
def zoneW (N : Nat) : Win := [(0 - BitVec.ofNat 64 N, N)]

theorem inWin_zone {N : Nat} {sp x : Word}
    (h : (x - (sp - BitVec.ofNat 64 N)).toNat < N) : inWin (zoneW N) sp x :=
  ⟨_, List.mem_singleton_self _, by
    have e : sp + (0 - BitVec.ofNat 64 N) = sp - BitVec.ofNat 64 N := by grind
    rw [e]; exact h⟩

/-- **The return sites' windows hold the region's stack zone** (checked): at each return site,
    the window covers `[-N, 0)`. -/
def retWinOk (S : StackMap) (rets : List Word) (N : Nat) : Bool :=
  rets.all fun q => winLe (zoneW N) (wAt S q)

section
variable (E : SysEnv) (imgL : Image) (P : Dom) (s0 : RV64Mixed.State)

/-- **H-retsp**: a run of the region from a reached entry ends at a return site (`rets`) with
    `sp` as on entry. An obligation of the original program: the replaced function returns to
    its caller with the stack pointer restored (the calling convention). -/
def RetSpHyp (D : Dom) (e : Word) (rets : List Word) : Prop :=
  ∀ l0 l', ReachedM E imgL P s0 l0 → inP P l0 → l0.integer.pc = e →
    Core.Run (stepM E imgL) (fun u => inDom D u.integer) l0 l' →
    l'.integer.pc ∈ rets ∧ l'.integer.reg Reg.sp = l0.integer.reg Reg.sp

end

/-- **H-exit for the stack** from H-retsp and the return sites' windows (checked). -/
theorem exitStackHyp_of_ret {E : SysEnv} {imgL : Image} {P : Dom} {s0 : RV64Mixed.State}
    {D : Dom} {e : Word} {N : Nat} {S : StackMap} {rets : List Word}
    (hret : RetSpHyp E imgL P s0 D e rets) (hw : retWinOk S rets N = true) :
    ExitStackHyp E imgL P s0 D e N S := by
  intro l0 l' reach hl hpc run x hx
  obtain ⟨hq, hsp⟩ := hret l0 l' reach hl hpc run
  apply winLe_sound (List.all_eq_true.mp hw _ hq)
  rw [hsp]
  exact inWin_zone hx


/-! ## Whole-program refinement with a dead stack, from the scans -/

/-- **Whole-program refinement in place with dead registers and a dead stack, from the scans**:
    `refineW` with the step fact from the dead-register and stack-map scans
    (`deadWStepHyp_of_scan`), H-sys from register locality (`sysHypW_of_regs`) and the stack's
    H-exit from H-retsp (`exitStackHyp_of_ret`). The H-deadstack obligations (`DeadStackReadHyp`,
    `DeadStackJumpHyp`, `SysStackHyp`) and H-retsp are the original program's. -/
theorem refineWS {E : SysEnv} {imgL imgR : Image} {P : Dom} {s0 : RV64Mixed.State}
    {cL cR : Code} {D : Dom} {e : Word} {Pr : (Word → Prop) → NoCompiler.State → Prop}
    {V : RV64MixedLower.Reg → Bool} {N : Nat} {Z : Word → Prop} {K : DeadMap} {S : StackMap}
    {Xd Xr Xj rets : List Word}
    {foot : NoCompiler.State → Word → Prop} {regs : NoCompiler.State → List NoCompiler.Reg}
    (h : RegionEqVZ cL cR D e Pr V N) (hbL : bindB imgL cL = true) (hbR : bindB imgR cR = true)
    (hfetch : ∀ pc, ¬ D.mem pc → imgL.fetch pc = imgR.fetch pc)
    (hsub : ∀ pc, D.mem pc → P.mem pc)
    (hno : ∀ pc, D.mem pc → noEcall imgL.fetch pc = true)
    (hdead : deadOkX imgL.fetch D K Xd = true) (hstack : stackOk imgL.fetch D K S Xr Xj = true)
    (hw : retWinOk S rets N = true)
    {r0 : RV64Mixed.State} (ag0 : AgM Z s0 r0)
    (hsafe : FaultFreeS (stepM E imgL) (inP P) s0) (hterm : TermS (stepM E imgL) (inP P) s0)
    (hcfi : CfiHyp E imgL P s0 D e) (hentry : EntryHypE E imgL P s0 D e Pr Z)
    (hmiss : MissHypM E imgL P s0 D Z) (hjump : DeadJumpHyp E imgL P s0 K Xd)
    (hrd : DeadStackReadHyp E imgL P s0 S Xr) (hjs : DeadStackJumpHyp E imgL P s0 S Xj)
    (hexit : ExitHyp E imgL P s0 D K V) (hret : RetSpHyp E imgL P s0 D e rets)
    (hloc : EnvRegs E foot regs) (hsm : SysMissHyp E imgL P s0 foot Z)
    (hsd : SysDeadHyp E imgL P s0 regs K) (hss : SysStackHyp E imgL P s0 foot S) :
    Core.TotalRefine (stepM E imgL) (stepM E imgR) (inP P) (inP P)
      (InvW E imgL P s0 D e Z K S) s0 r0 := by
  have hKD : ∀ pc, D.mem pc → K.lookup pc = none := fun pc hD => by
    cases hk : K.lookup pc with
    | none => rfl
    | some _ => exact absurd hD (deadOkX_mem hdead hk).1
  have hSD : ∀ pc, D.mem pc → S.lookup pc = none := fun pc hD => by
    cases hk : S.lookup pc with
    | none => rfl
    | some _ => exact absurd hD (stackOk_mem hstack hk).1
  exact refineW h hbL hbR hfetch hsub hKD hSD ag0 hsafe hterm hcfi hentry hmiss
    (deadWStepHyp_of_scan hdead hjump hstack hmiss hrd hjs) hexit
    (exitStackHyp_of_ret hret hw) (sysHypW_of_regs hloc hsm hsd hss hdead hno hfetch)


/-! ## Empty exception lists -/

theorem deadJumpHyp_nil {E : SysEnv} {imgL : Image} {P : Dom} {s0 : RV64Mixed.State}
    {K : DeadMap} : DeadJumpHyp E imgL P s0 K [] := by
  intro _ _ _ _ hx; simp at hx

theorem deadStackReadHyp_nil {E : SysEnv} {imgL : Image} {P : Dom} {s0 : RV64Mixed.State}
    {S : StackMap} : DeadStackReadHyp E imgL P s0 S [] := by
  intro _ _ _ hx; simp at hx

theorem deadStackJumpHyp_nil {E : SysEnv} {imgL : Image} {P : Dom} {s0 : RV64Mixed.State}
    {S : StackMap} : DeadStackJumpHyp E imgL P s0 S [] := by
  intro _ _ _ _ hx; simp at hx


end NoCompiler.Rel.ReplaceMixed
