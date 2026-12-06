import NoCompiler.Rel.Replacement.Mixed.Multi

/-!
Helpers for **hand-written region equivalences** (`ReplaceMixedMulti.RegionEq`) of straight-line
regions (docs/implementation/multi-region.md, "Hand-proved regions"). `straight c D n s` runs at most `n`
instructions of `c` from `s` while the state is in `D`, refusing loads, stores and `ecall`; when it
returns `some t`, `t` is the end of the region's run from `s` (`straight_run`, `straight_det`), the
run exists under any permission (`straight_exec`), and a state equal to `s` but for memory in `Z`
runs to a state equal to `t` but for memory in `Z` (`straight_congr`). `regionEq_straight` gives
`RegionEq` when both sides compute the same end state: a hand proof then only shows that the two
symbolic runs agree.
-/
namespace NoCompiler.Rel.RegionHand
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Replace NoCompiler.Rel.ReplaceMixedMulti
open NoCompiler.Rel.ReplaceCtxRV64 (stepOf)

/-- Instructions that touch neither memory nor the environment. -/
def plain : Instr → Bool
  | .load .. | .store .. | .ecall => false
  | _ => true

instance (D : Dom) (s : State) : Decidable (inDom D s) := by unfold inDom; infer_instance

/-- At most `n` plain steps of `c` from `s` inside `D`; the first state outside `D`. -/
def straight (c : Code) (D : Dom) : Nat → State → Option State
  | 0, s => if inDom D s then none else some s
  | n + 1, s =>
    if inDom D s then
      match c.instr s.pc with
      | some i => if plain i then (exec i s).bind (straight c D n) else none
      | none => none
    else some s

theorem instrOk_plain {P : Perm} {i : Instr} {s : State} (h : plain i = true) : InstrOk P i s := by
  cases i <;> simp_all [plain, InstrOk]

/-- The step from a state whose instruction is plain is its `exec`. -/
theorem step_eq {c : Code} {P : Perm} {s s₁ : State} {i : Instr} (hi : c.instr s.pc = some i)
    (hp : plain i = true) (st : Step c P s s₁) : exec i s = some s₁ := by
  cases st with
  | exec _ hi' _ he => rw [hi] at hi'; cases hi'; exact he
  | sys _ hi' _ _ => rw [hi] at hi'; cases hi'; simp [plain] at hp

/-- One step of `straight`: the instruction and its result. -/
theorem straight_succ {c : Code} {D : Dom} {n : Nat} {s t : State} (hin : inDom D s)
    (h : straight c D (n + 1) s = some t) :
    ∃ i s₁, c.instr s.pc = some i ∧ plain i = true ∧ exec i s = some s₁ ∧
      straight c D n s₁ = some t := by
  simp only [straight, hin, ite_true] at h
  split at h
  · rename_i i hi
    split at h
    · rename_i hp
      cases he : exec i s with
      | none => simp [he] at h
      | some s₁ => simp only [he, Option.bind_some] at h; exact ⟨i, s₁, hi, hp, he, h⟩
    · cases h
  · cases h

/-- Rewriting `straight` one plain step at a time (for hand proofs). -/
theorem straight_step {c : Code} {D : Dom} {n : Nat} {s t : State} {i : Instr} (hin : inDom D s)
    (hi : c.instr s.pc = some i) (hp : plain i = true) (he : exec i s = some t) :
    straight c D (n + 1) s = straight c D n t := by
  simp [straight, hin, hi, hp, he]

theorem straight_bind {c : Code} {D : Dom} {n : Nat} {s : State} {i : Instr} (hin : inDom D s)
    (hi : c.instr s.pc = some i) (hp : plain i = true) :
    straight c D (n + 1) s = (exec i s).bind (straight c D n) := by
  simp [straight, hin, hi, hp]

theorem straight_stop {c : Code} {D : Dom} {n : Nat} {s : State} (hn : ¬ inDom D s) :
    straight c D n s = some s := by
  cases n <;> simp [straight, hn]

@[simp] theorem setReg_exit (s : State) (r : Reg) (v : Word) : (s.setReg r v).exit = s.exit := by
  unfold State.setReg; split <;> rfl

@[simp] theorem setReg_pc (s : State) (r : Reg) (v : Word) : (s.setReg r v).pc = s.pc := by
  unfold State.setReg; split <;> rfl

@[simp] theorem setPc_exit (s : State) (p : Word) : (s.setPc p).exit = s.exit := rfl
@[simp] theorem setPc_pc (s : State) (p : Word) : (s.setPc p).pc = p := rfl
@[simp] theorem setPc_reg (s : State) (p : Word) (r : Reg) : (s.setPc p).reg r = s.reg r := rfl
@[simp] theorem setPc_setPc (s : State) (p q : Word) : (s.setPc p).setPc q = s.setPc q := rfl
@[simp] theorem setReg_zero (s : State) (v : Word) : s.setReg 0 v = s := by simp [State.setReg]
theorem setReg_setPc (s : State) (p : Word) (r : Reg) (v : Word) :
    (s.setPc p).setReg r v = (s.setReg r v).setPc p := by
  unfold State.setReg; split <;> rfl
@[simp] theorem setReg_setReg (s : State) (r : Reg) (a b : Word) :
    (s.setReg r a).setReg r b = s.setReg r b := by
  unfold State.setReg; split
  · rfl
  · simp only [State.mk.injEq, and_true]
    funext x; simp only [State.upd]; split <;> rfl
@[simp] theorem setReg_reg_self (s : State) (r : Reg) (v : Word) (h : r ≠ 0) :
    (s.setReg r v).reg r = v := by simp [State.setReg, State.reg, State.upd, h]
@[simp] theorem setReg_reg_ne (s : State) (r q : Reg) (v : Word) (h : q ≠ r) :
    (s.setReg r v).reg q = s.reg q := by
  unfold State.setReg; split
  · rfl
  · simp [State.reg, State.upd, h]

theorem straight_out {c : Code} {D : Dom} {n : Nat} {s t : State} (hn : ¬ inDom D s)
    (h : straight c D n s = some t) : t = s := by
  cases n <;> simp [straight, hn] at h <;> exact h.symm

theorem straight_run {c : Code} {D : Dom} :
    ∀ {n : Nat} {s t : State}, straight c D n s = some t → Core.Run (stepOf c) (inDom D) s t
  | n, s, t, h => by
    by_cases hin : inDom D s
    · cases n with
      | zero => simp [straight, hin] at h
      | succ n =>
        obtain ⟨i, s₁, hi, hp, he, h'⟩ := straight_succ hin h
        exact .step hin (.exec hin.2 hi (instrOk_plain hp) he) (straight_run h')
    · rw [straight_out hin h]; exact .done hin

theorem straight_det {c : Code} {D : Dom} :
    ∀ {n : Nat} {s t s' : State}, straight c D n s = some t →
      Core.Run (stepOf c) (inDom D) s s' → s' = t
  | n, s, t, s', h, run => by
    by_cases hin : inDom D s
    · cases n with
      | zero => simp [straight, hin] at h
      | succ n =>
        obtain ⟨i, s₁, hi, hp, he, h'⟩ := straight_succ hin h
        cases run with
        | done hn => exact absurd hin hn
        | step _ st run' =>
          have := step_eq hi hp st
          rw [he] at this; cases this
          exact straight_det h' run'
    · rw [straight_out hin h]
      cases run with
      | done _ => rfl
      | step hin' _ _ => exact absurd hin' hin

theorem straight_exec {c : Code} {D : Dom} {P : Perm} :
    ∀ {n : Nat} {s t : State}, straight c D n s = some t →
      Core.Exec (Step c P) (inDom D) (fun _ => True) s
  | n, s, t, h => by
    by_cases hin : inDom D s
    · cases n with
      | zero => simp [straight, hin] at h
      | succ n =>
        obtain ⟨i, s₁, hi, hp, he, h'⟩ := straight_succ hin h
        refine .step hin ⟨s₁, .exec hin.2 hi (instrOk_plain hp) he⟩ (fun s₂ st => ?_)
        have := step_eq hi hp st
        rw [he] at this; cases this
        exact straight_exec h'
    · exact .done ⟨hin, trivial⟩

/-- The permission that allows no access. -/
def noPerm : Perm := ⟨[], []⟩

theorem noPerm_readable (x : Word) : ¬ noPerm.readable x := by
  simp [noPerm, Shared.Perm.readable]

/-- **Straight-line congruence modulo `Z`.** -/
theorem straight_congr {c : Code} {D : Dom} {Z : Word → Prop} :
    ∀ {n : Nat} {s t r : State}, straight c D n s = some t → ReplaceCongrRV64.AgZ Z s r →
      ∃ r', Core.Run (stepOf c) (inDom D) r r' ∧ ReplaceCongrRV64.AgZ Z t r'
  | n, s, t, r, h, ag => by
    by_cases hin : inDom D s
    · cases n with
      | zero => simp [straight, hin] at h
      | succ n =>
        obtain ⟨i, s₁, hi, hp, he, h'⟩ := straight_succ hin h
        have st : Step c noPerm s s₁ := .exec hin.2 hi (instrOk_plain hp) he
        have hne : c.instr s.pc ≠ some .ecall := by rw [hi]; intro e; cases e; simp [plain] at hp
        obtain ⟨r₁, st₁, ag₁⟩ :=
          ReplaceCongrRV64.step_congrZ (fun x hx => absurd hx (noPerm_readable x)) st hne ag
        obtain ⟨r', run', ag'⟩ := straight_congr h' ag₁
        exact ⟨r', .step ((ReplaceCongrRV64.agz_inDom ag).mp hin)
          (st₁.mono (Shared.Perm.le_top noPerm)) run', ag'⟩
    · rw [straight_out hin h]
      exact ⟨r, .done fun hr => hin ((ReplaceCongrRV64.agz_inDom ag).mpr hr), ag⟩

/-- **A region equivalence from two straight-line runs with the same end state.** -/
theorem regionEq_straight {cL cR : Code} {D : Dom} {e : Word}
    {P : (Word → Prop) → State → Prop} (n m : Nat)
    (h : ∀ Z l, Entry D e l → P Z l → ∃ t, straight cL D n l = some t ∧ straight cR D m l = some t) :
    RegionEq cL cR D e P := by
  intro Z l r he hp ag
  obtain ⟨t, hL, hR⟩ := h Z l he hp
  refine ⟨straight_exec (P := Perm.top) hL, fun l' run => ?_⟩
  rw [straight_det hL run]
  exact straight_congr hR ag

end NoCompiler.Rel.RegionHand
