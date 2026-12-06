import NoCompiler.Typed.Link

/-!
Soundness of the link domain (`Typed/Link.lean`): its transfers (`Link.sound`), then the step
of a checked call, tail call or return (`Link.flow_sound`), whose execution, permissions and
successor come from `Generic.Transfer.checkInstruction_sound` and the RV64 lowering's
correspondence. No RV64 instruction semantics is used here.
-/
namespace NoCompiler.Typed.Link

open NoCompiler.Shared

/-- `v` is a value of the target `t`. -/
def TgtHas (s0 : State) : Tgt → Word → Prop
  | .words ws, v => v ∈ ws
  | .entryRa, v => v = s0.reg 1 ∧ aligned v 4

/-- `v` is a value of the optional target, `d` when there is none. -/
def OptHas (s0 : State) (d : Word) : Option Tgt → Word → Prop
  | none, v => v = d
  | some t, v => TgtHas s0 t v

/-- The state after the instruction's writes so far: `ra` if linked, then the pc. -/
def after (s : State) (linked : Bool) (t : Word) : State :=
  (if linked then s.setReg 1 (s.pc + 4) else s).setPc t

/-- The abstract state `q` describes the micro-operation state `m` of a run from `s`. -/
def Holds (s0 s : State) (q : LQ) (m : MState 64 LReg RV64.Lower.Aux) : Prop :=
  q.pc = s.pc ∧ ∃ v t, OptHas s0 0 q.tmp v ∧ OptHas s0 s.pc q.jump t ∧
    m = (RV64.Lower.view (after s q.linked t)).setReg none v

theorem TgtHas.aligned {s0 : State} {t : Tgt} {v : Word} (h : TgtHas s0 t v)
    (ha : t.aligned = true) : NoCompiler.aligned v 4 := by
  cases t with
  | words ws =>
    simp only [Tgt.aligned, List.all_eq_true, decide_eq_true_eq] at ha
    exact ha v h
  | entryRa => exact h.2

theorem regJump_eq {e : VExp 64 LReg} {rs : Reg} {off : BitVec 12} (h : regJump e = some (rs, off)) :
    e = .bin .and (.bin .add (.reg (some rs)) (.lit (off.signExtend 64))) (.lit (~~~1)) := by
  unfold regJump at h
  split at h
  · split at h
    · rename_i hc
      obtain ⟨hm, hc⟩ := hc
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [hm, hc]
    · cases h
  · cases h

/-! ### Micro-operation states -/

theorem setReg_tmp_tmp (m : MState 64 LReg RV64.Lower.Aux) (v w : Word) :
    (m.setReg none v).setReg none w = m.setReg none w := by
  simp only [MState.setReg]
  congr 1
  funext r
  by_cases h : r = none <;> simp [h]

theorem view_setReg_tmp_zero (s : State) : (RV64.Lower.view s).setReg none 0 = RV64.Lower.view s := by
  simp only [MState.setReg, RV64.Lower.view]
  congr 1
  funext r
  cases r <;> simp

theorem setReg_ra_tmp (s : State) (v w : Word) :
    ((RV64.Lower.view s).setReg none v).setReg (some 1) w =
      (RV64.Lower.view (s.setReg 1 w)).setReg none v := by
  rw [← RV64.Lower.view_setReg s 1 w (by decide)]
  simp only [MState.setReg]
  congr 1
  funext r
  by_cases h1 : r = some 1
  · subst h1; simp
  · by_cases h0 : r = none
    · subst h0; simp
    · simp [h1, h0]

theorem setPc_self (s : State) : s.setPc s.pc = s := rfl

theorem after_pc {s : State} {b : Bool} {t : Word} : (after s b t).pc = t := rfl

theorem after_still (s : State) (b : Bool) : after s b s.pc = if b then s.setReg 1 (s.pc + 4) else s := by
  cases b
  · rfl
  · simp only [after, ite_true]
    rw [← RV64.Lower.State.setReg_pc s 1 (s.pc + 4)]
    rfl

theorem view_setReg_tmp_reg (s : State) (v : Word) (r : Reg) :
    ((RV64.Lower.view s).setReg none v).reg (some r) = s.reg r := by
  simp [MState.setReg]

theorem view_setReg_tmp_pc (s : State) (v : Word) :
    ((RV64.Lower.view s).setReg none v).pc = s.pc := rfl

/-! ### The transfers -/

variable {s0 s : State} {tgt : Reg → BitVec 12 → Option Tgt}

theorem sound {P : Perm}
    (htgt : ∀ rs off t, tgt rs off = some t → TgtHas s0 t ((s.reg rs + off.signExtend 64) &&& ~~~1)) :
    Generic.Transfer.Sound (transfer tgt) RV64.Lower.sem P (Holds s0 s) where
  step := by
    intro q q' op m hs hq
    obtain ⟨hpc, v, t, hv, ht, rfl⟩ := hq
    cases op <;> simp only [transfer, step, reduceCtorEq] at hs
    case setReg d e =>
      cases d with
      | none =>
        change tmpStep tgt q e = some q' at hs
        unfold tmpStep at hs
        by_cases hj : q.jump.isNone = true
        · rw [if_pos hj] at hs
          have hjn : q.jump = none := Option.isNone_iff_eq_none.mp hj
          by_cases hc : (q.tmp.isNone && !q.linked) = true
          · rw [if_pos hc] at hs
            have htmp : q.tmp = none := Option.isNone_iff_eq_none.mp (Bool.and_eq_true_iff.mp hc).1
            have hlk : q.linked = false := by
              have := (Bool.and_eq_true_iff.mp hc).2
              simpa using this
            cases hr : regJump e with
            | none => simp [hr] at hs
            | some p =>
            obtain ⟨rs, off⟩ := p
            simp only [hr, Option.bind_some, Option.map_eq_some_iff] at hs
            obtain ⟨tg, htg, rfl⟩ := hs
            have hv0 : v = 0 := by rw [htmp] at hv; exact hv
            have ht0 : t = s.pc := by rw [hjn] at ht; exact ht
            subst hv0; subst ht0
            refine ⟨_, [], rfl, ⟨hpc, _, s.pc, htgt rs off tg htg, by simp [OptHas, hjn], ?_⟩, by simp⟩
            simp only [hlk, after_still, Bool.false_eq_true, ite_false, setReg_tmp_tmp]
            congr 2
            rw [regJump_eq hr]
            simp [VExp.eval, BinOp.eval, view_setReg_tmp_reg]
          · rw [if_neg hc] at hs; cases hs
        · rw [if_neg hj] at hs
          by_cases he : e = .lit 0
          · rw [if_pos he] at hs
            subst he
            cases hs
            refine ⟨_, [], rfl, ⟨hpc, 0, t, by simp [OptHas], ht, ?_⟩, by simp⟩
            simp only [VExp.eval, setReg_tmp_tmp]
          · rw [if_neg he] at hs; cases hs
      | some r =>
        change linkStep q r e = some q' at hs
        unfold linkStep at hs
        by_cases hc : r = 1 ∧ q.linked = false ∧ q.jump.isNone = true ∧ known q e = some (q.pc + 4)
        · rw [if_pos hc] at hs
          obtain ⟨rfl, hlk, hj, hk⟩ := hc
          cases hs
          have hjn : q.jump = none := Option.isNone_iff_eq_none.mp hj
          have ht0 : t = s.pc := by rw [hjn] at ht; exact ht
          subst ht0
          have hval : e.eval ((RV64.Lower.view (after s q.linked s.pc)).setReg none v) = s.pc + 4 := by
            have := Generic.Known.eval_sound (s := (RV64.Lower.view (after s q.linked s.pc)).setReg none v)
              (reg := fun _ => none) (pc := q.pc) (flag := fun _ => none) (fun _ _ h => by cases h)
              (by rw [hpc]; rfl) (fun _ _ h => by cases h) hk
            rw [this, hpc]
          refine ⟨_, [], rfl, ⟨hpc, v, s.pc, hv, by simp [OptHas, hjn], ?_⟩, by simp⟩
          rw [hval, hlk, after_still, after_still]
          simp only [Bool.false_eq_true, ite_false, ite_true]
          exact setReg_ra_tmp s v (s.pc + 4)
        · rw [if_neg hc] at hs; cases hs
    case guard c =>
      unfold guardStep at hs
      by_cases hc : c = RV64.Lower.aligned4 (.reg none)
      · rw [if_pos hc] at hs
        subst hc
        by_cases ha : q.tmp.any Tgt.aligned = true
        · rw [if_pos ha] at hs
          cases hs
          cases htm : q.tmp with
          | none => rw [htm] at ha; cases ha
          | some tg =>
          rw [htm] at ha
          simp only [Option.any_some] at ha
          have hv' : TgtHas s0 tg v := by rw [htm] at hv; exact hv
          have hal := hv'.aligned ha
          have hc : (RV64.Lower.aligned4 (.reg none)).eval
              ((RV64.Lower.view (after s q.linked t)).setReg none v) = true := by
            simp only [RV64.Lower.aligned4, CExp.eval, VExp.eval, BinOp.eval, MState.setReg, ite_true,
              beq_iff_eq]
            exact (RV64.Lower.and3_eq_zero v).mpr hal
          refine ⟨_, [], by simp [MOp.step, hc], ⟨hpc, v, t, hv, ht, rfl⟩, by simp⟩
        · rw [if_neg ha] at hs; cases hs
      · rw [if_neg hc] at hs
        by_cases hk : (q.jump.isNone && decide (Generic.Known.cond (fun _ => none) q.pc (fun _ => none) c = some true)) = true
        · rw [if_pos hk] at hs
          cases hs
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
          obtain ⟨hj, hk⟩ := hk
          have hjn : q.jump = none := Option.isNone_iff_eq_none.mp hj
          have ht0 : t = s.pc := by rw [hjn] at ht; exact ht
          subst ht0
          have hc := Generic.Known.cond_sound (s := (RV64.Lower.view (after s q.linked s.pc)).setReg none v)
            (reg := fun _ => none) (pc := q.pc) (flag := fun _ => none) (fun _ _ h => by cases h)
            (by rw [hpc]; rfl) (fun _ _ h => by cases h) hk
          refine ⟨_, [], by simp [MOp.step, hc], ⟨hpc, v, s.pc, hv, by simp [OptHas, hjn], rfl⟩, by simp⟩
        · rw [if_neg hk] at hs; cases hs
    case setPc e =>
      unfold pcStep at hs
      by_cases hj : q.jump.isNone = true
      · rw [if_pos hj] at hs
        have hjn : q.jump = none := Option.isNone_iff_eq_none.mp hj
        have ht0 : t = s.pc := by rw [hjn] at ht; exact ht
        subst ht0
        by_cases he : e = .reg none
        · rw [if_pos he] at hs
          subst he
          cases htm : q.tmp with
          | none => rw [htm] at hs; cases hs
          | some tg =>
          rw [htm] at hs
          have hv' : TgtHas s0 tg v := by rw [htm] at hv; exact hv
          simp only [Option.map_some, Option.some.injEq] at hs
          subst hs
          refine ⟨_, [], rfl, ⟨hpc, v, v, by simpa [OptHas, htm] using hv, hv', ?_⟩, by simp⟩
          simp only [VExp.eval, MState.setReg, ite_true]
          rfl
        · rw [if_neg he] at hs
          cases hk : known q e with
          | none => rw [hk] at hs; cases hs
          | some w =>
          rw [hk] at hs
          simp only [Option.map_some, Option.some.injEq] at hs
          subst hs
          have hval : e.eval ((RV64.Lower.view (after s q.linked s.pc)).setReg none v) = w :=
            Generic.Known.eval_sound (reg := fun _ => none) (pc := q.pc) (flag := fun _ => none)
              (fun _ _ h => by cases h) (by rw [hpc]; rfl) (fun _ _ h => by cases h) hk
          refine ⟨_, [], ?_, ⟨hpc, v, w, hv, by simp [OptHas, TgtHas], rfl⟩, by simp⟩
          simp only [MOp.step, hval]
          rfl
      · rw [if_neg hj] at hs; cases hs
  assume := by
    intro q c m hq
    exact ⟨q, rfl, hq⟩

/-- A call, tail call or return the checker accepted: the instruction is allowed, and it
    writes `ra` (when linked) and jumps to a value of the checked target. -/
theorem flow_sound {P : Perm} {i : Instr} {post : LQ → Bool}
    (htgt : ∀ rs off t, tgt rs off = some t → TgtHas s0 t ((s.reg rs + off.signExtend 64) &&& ~~~1))
    (h : flow tgt i s.pc post = true) :
    ∃ q t, post q = true ∧ OptHas s0 s.pc q.jump t ∧ InstrOk P i s ∧
      exec i s = some (after s q.linked t) := by
  have hq0 : Holds s0 s { pc := s.pc } (RV64.Lower.view s) :=
    ⟨rfl, 0, s.pc, rfl, rfl, by
      show _ = (RV64.Lower.view (s.setPc s.pc)).setReg none 0
      rw [setPc_self, view_setReg_tmp_zero]⟩
  obtain ⟨s', q', hok, hx, ⟨_, v, t, hv, ht, hm⟩, hpost⟩ :=
    Generic.Transfer.checkInstruction_sound RV64.Lower.isa (transfer tgt) (sound (P := P) htgt) hq0 h
  simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hpost
  obtain ⟨htmp, hpost⟩ := hpost
  rw [htmp] at hv
  simp only [OptHas] at hv
  subst hv
  rw [view_setReg_tmp_zero] at hm
  have hm' : RV64.Lower.view s' = RV64.Lower.view (after s q'.linked t) := hm
  have hs' : s' = after s q'.linked t := by
    rw [← RV64.Lower.unview_view s', hm', RV64.Lower.unview_view]
  exact ⟨q', t, hpost, ht, hok, hs' ▸ hx⟩

end NoCompiler.Typed.Link
