import NoCompiler.Lemmas
import NoCompiler.Rel.RegionSlice
import NoCompiler.Rel.Spec
import NoCompiler.Step

/-!
The interim RV64 congruence for the replacement context check (docs/rel/replacement.md §11),
ported from the archived walker (person-rv64-proof:Rel/Agree.lean); it gives way to the
ISA-generic `Rel.ReplaceCongr` once RV64 has an `IsaLowering`.

Running the same instruction on two states that agree on everything except some registers.

`Rel.step_iff_of_same_decode` and `Core.CommonReach.shared` continue two images in lockstep only
from the *same* state. After a replaced function returns, the two states agree on what its
contract and the relational certificate guarantee (pc, memory outside the frame zone, events,
exit, result and callee-saved registers) but not on the other registers. `exec_agree`: an
instruction that reads only agreeing registers takes agreeing states to agreeing states, and
its destination register joins the agreeing set. It is one lemma about the machine (`exec`),
proved once; no lemma of this form existed (no congruence of `exec` in the tree).
-/
namespace NoCompiler.Rel.AgreeRV64

/-- Two states agree on control, memory, events and the registers marked by `V`. -/
structure Agree (V : Reg → Bool) (s t : State) : Prop where
  pc : s.pc = t.pc
  mem : s.mem = t.mem
  trace : s.trace = t.trace
  exit : s.exit = t.exit
  reg : ∀ r, V r = true → s.reg r = t.reg r

/-- Registers an instruction reads (ECALL's arguments are not here: `exec .ecall = none`). -/
def reads : Instr → List Reg
  | .jalr _ rs1 _ | .load _ _ rs1 _ | .iop _ _ rs1 _ | .addiw _ rs1 _ | .shift _ _ rs1 _
  | .shiftw _ _ rs1 _ | .uop _ _ rs1 => [rs1]
  | .branch _ rs1 rs2 _ | .store _ rs1 rs2 _ | .rop _ _ rs1 rs2 | .rwop _ _ rs1 rs2 => [rs1, rs2]
  | _ => []

/-- The register an instruction writes. -/
def dest : Instr → Option Reg
  | .lui rd _ | .auipc rd _ | .jal rd _ | .jalr rd _ _ | .load _ rd _ _ | .iop _ rd _ _
  | .addiw rd _ _ | .shift _ rd _ _ | .shiftw _ rd _ _ | .rop _ rd _ _ | .rwop _ rd _ _
  | .uop _ rd _ => some rd
  | _ => none

def add (V : Reg → Bool) (rd : Reg) : Reg → Bool := fun r => r == rd || V r

/-- The agreeing set after `i`. -/
def after (V : Reg → Bool) (i : Instr) : Reg → Bool :=
  match dest i with
  | some rd => add V rd
  | none => V

/-- The Bool check: `i` reads only agreeing registers. -/
def readsOk (V : Reg → Bool) (i : Instr) : Bool := (reads i).all V

namespace Agree
variable {V : Reg → Bool} {s t : State}

theorem setPc (h : Agree V s t) (p : Word) : Agree V (s.setPc p) (t.setPc p) :=
  ⟨rfl, h.mem, h.trace, h.exit, fun r hr => by simpa using h.reg r hr⟩

theorem setMem (h : Agree V s t) (m : Word → Byte) : Agree V (s.setMem m) (t.setMem m) :=
  ⟨by simpa using h.pc, rfl, h.trace, h.exit, fun r hr => by simpa using h.reg r hr⟩

theorem setReg (h : Agree V s t) (rd : Reg) (v : Word) :
    Agree (add V rd) (s.setReg rd v) (t.setReg rd v) := by
  refine ⟨by simpa using h.pc, by simpa using h.mem, by simpa using h.trace,
    by simpa using h.exit, fun r hr => ?_⟩
  by_cases e : r = rd
  · subst e
    unfold State.setReg State.reg
    split <;> simp_all [State.upd]
  · have hv : V r = true := by simpa [add, e] using hr
    have := h.reg r hv
    unfold State.setReg
    split
    · exact this
    · simp only [State.reg, State.upd, e, ite_false] at this ⊢
      exact this

theorem mono {W : Reg → Bool} (h : Agree V s t) (sub : ∀ r, W r = true → V r = true) :
    Agree W s t :=
  ⟨h.pc, h.mem, h.trace, h.exit, fun r hr => h.reg r (sub r hr)⟩

end Agree

theorem readsOk_reg {V : Reg → Bool} {i : Instr} {s t : State} (h : Agree V s t)
    (ok : readsOk V i = true) : ∀ r ∈ reads i, s.reg r = t.reg r := fun r hr =>
  h.reg r (List.all_eq_true.1 ok r hr)

/-- One instruction on agreeing states. -/
theorem exec_agree {V : Reg → Bool} {i : Instr} {s t s' : State} (h : Agree V s t)
    (ok : readsOk V i = true) (hx : exec i s = some s') :
    ∃ t', exec i t = some t' ∧ Agree (after V i) s' t' := by
  have hr := readsOk_reg h ok
  have hpc := h.pc
  cases i with
  | lui rd imm =>
    simp only [exec] at hx; cases hx
    exact ⟨_, by simp only [exec]; rfl, by rw [hpc]; exact (h.setReg rd _).setPc _⟩
  | auipc rd imm =>
    simp only [exec] at hx; cases hx
    exact ⟨_, by simp only [exec]; rfl, by rw [hpc]; exact (h.setReg rd _).setPc _⟩
  | jal rd off =>
    simp only [exec, jumpTo] at hx ⊢
    by_cases ha : aligned (s.pc + off.signExtend 64) 4
    · rw [if_pos ha] at hx; cases hx
      rw [← hpc, if_pos ha]
      exact ⟨_, rfl, (h.setReg rd _).setPc _⟩
    · rw [if_neg ha] at hx; cases hx
  | jalr rd rs1 off =>
    have e : s.reg rs1 = t.reg rs1 := hr rs1 (by simp [reads])
    simp only [exec, jumpTo] at hx ⊢
    by_cases ha : aligned ((s.reg rs1 + off.signExtend 64) &&& ~~~1) 4
    · rw [if_pos ha] at hx; cases hx
      rw [← e, ← hpc, if_pos ha]
      exact ⟨_, rfl, (h.setReg rd _).setPc _⟩
    · rw [if_neg ha] at hx; cases hx
  | branch op rs1 rs2 off =>
    have e1 : s.reg rs1 = t.reg rs1 := hr rs1 (by simp [reads])
    have e2 : s.reg rs2 = t.reg rs2 := hr rs2 (by simp [reads])
    simp only [exec, jumpTo] at hx ⊢
    rw [← e1, ← e2, ← hpc]
    by_cases hb : evalBr op (s.reg rs1) (s.reg rs2) = true
    · rw [if_pos hb] at hx ⊢
      by_cases ha : aligned (s.pc + off.signExtend 64) 4
      · rw [if_pos ha] at hx ⊢; cases hx; exact ⟨_, rfl, h.setPc _⟩
      · rw [if_neg ha] at hx; cases hx
    · rw [if_neg hb] at hx ⊢; cases hx; exact ⟨_, rfl, h.setPc _⟩
  | load op rd rs1 off =>
    have e : s.reg rs1 = t.reg rs1 := hr rs1 (by simp [reads])
    have ea' : ea t rs1 off = ea s rs1 off := by simp [ea, e]
    simp only [exec] at hx ⊢
    by_cases ha : aligned (ea s rs1 off) op.width
    · rw [if_pos ha] at hx; cases hx
      rw [if_pos (ea' ▸ ha), ea', ← h.mem, ← hpc]
      exact ⟨_, rfl, (h.setReg rd _).setPc _⟩
    · rw [if_neg ha] at hx; cases hx
  | store op rs1 rs2 off =>
    have e1 : s.reg rs1 = t.reg rs1 := hr rs1 (by simp [reads])
    have e2 : s.reg rs2 = t.reg rs2 := hr rs2 (by simp [reads])
    have ea' : ea t rs1 off = ea s rs1 off := by simp [ea, e1]
    simp only [exec] at hx ⊢
    by_cases ha : aligned (ea s rs1 off) op.width
    · rw [if_pos ha] at hx; cases hx
      rw [if_pos (ea' ▸ ha), ea', ← e2, ← h.mem, ← hpc]
      exact ⟨_, rfl, (h.setMem _).setPc _⟩
    · rw [if_neg ha] at hx; cases hx
  | iop op rd rs1 imm =>
    have e : s.reg rs1 = t.reg rs1 := hr rs1 (by simp [reads])
    simp only [exec] at hx; cases hx
    exact ⟨_, by simp only [exec]; rfl, by rw [e, hpc]; exact (h.setReg rd _).setPc _⟩
  | addiw rd rs1 imm =>
    have e : s.reg rs1 = t.reg rs1 := hr rs1 (by simp [reads])
    simp only [exec] at hx; cases hx
    exact ⟨_, by simp only [exec]; rfl, by rw [e, hpc]; exact (h.setReg rd _).setPc _⟩
  | shift op rd rs1 sh =>
    have e : s.reg rs1 = t.reg rs1 := hr rs1 (by simp [reads])
    simp only [exec] at hx; cases hx
    exact ⟨_, by simp only [exec]; rfl, by rw [e, hpc]; exact (h.setReg rd _).setPc _⟩
  | shiftw op rd rs1 sh =>
    have e : s.reg rs1 = t.reg rs1 := hr rs1 (by simp [reads])
    simp only [exec] at hx; cases hx
    exact ⟨_, by simp only [exec]; rfl, by rw [e, hpc]; exact (h.setReg rd _).setPc _⟩
  | rop op rd rs1 rs2 =>
    have e1 : s.reg rs1 = t.reg rs1 := hr rs1 (by simp [reads])
    have e2 : s.reg rs2 = t.reg rs2 := hr rs2 (by simp [reads])
    simp only [exec] at hx; cases hx
    exact ⟨_, by simp only [exec]; rfl, by rw [e1, e2, hpc]; exact (h.setReg rd _).setPc _⟩
  | rwop op rd rs1 rs2 =>
    have e1 : s.reg rs1 = t.reg rs1 := hr rs1 (by simp [reads])
    have e2 : s.reg rs2 = t.reg rs2 := hr rs2 (by simp [reads])
    simp only [exec] at hx; cases hx
    exact ⟨_, by simp only [exec]; rfl, by rw [e1, e2, hpc]; exact (h.setReg rd _).setPc _⟩
  | uop op rd rs1 =>
    have e : s.reg rs1 = t.reg rs1 := hr rs1 (by simp [reads])
    simp only [exec] at hx; cases hx
    exact ⟨_, by simp only [exec]; rfl, by rw [e, hpc]; exact (h.setReg rd _).setPc _⟩
  | ecall => simp [exec] at hx
  | unimp => simp [exec] at hx

/-- The permission check of a non-ECALL instruction only looks at its address registers. -/
theorem instrOk_agree {V : Reg → Bool} {P : Perm} {i : Instr} {s t : State} (h : Agree V s t)
    (ok : readsOk V i = true) (ne : i ≠ .ecall) (hi : InstrOk P i s) : InstrOk P i t := by
  have hr := readsOk_reg h ok
  cases i with
  | load op rd rs1 off =>
    have e : s.reg rs1 = t.reg rs1 := hr rs1 (by simp [reads])
    simpa [InstrOk, ea, e] using hi
  | store op rs1 rs2 off =>
    have e : s.reg rs1 = t.reg rs1 := hr rs1 (by simp [reads])
    simpa [InstrOk, ea, e] using hi
  | ecall => exact absurd rfl ne
  | _ => trivial

end NoCompiler.Rel.AgreeRV64

namespace NoCompiler.Rel.AgreeRV64

/-- A step of a shared non-ECALL instruction on agreeing states (same decoded instruction in
    the two images, as `step_iff_of_same_decode` requires, but not the same state). -/
theorem step_agree {L R : Code} {P : Perm} {V : Reg → Bool} {s t s' : State} {i : Instr}
    (h : Agree V s t) (hiL : L.instr s.pc = some i) (hiR : R.instr t.pc = some i)
    (ok : readsOk V i = true) (ne : i ≠ .ecall) (st : Step L P s s') :
    ∃ t', Step R P t t' ∧ Agree (after V i) s' t' ∧
      ∀ t'', Step R P t t'' → t'' = t' := by
  cases st with
  | exec live hi okI hx =>
    rw [hiL] at hi; cases hi
    obtain ⟨t', ht, ha⟩ := exec_agree h ok hx
    refine ⟨t', .exec (h.exit ▸ live) hiR (instrOk_agree h ok ne okI) ht, ha, fun t'' st'' => ?_⟩
    cases st'' with
    | exec _ hi'' _ hx'' => rw [hiR] at hi''; cases hi''; rw [ht] at hx''; exact (Option.some.inj hx'').symm
    | sys _ hi'' _ _ => rw [hiR] at hi''; cases hi''; exact absurd rfl ne
  | sys _ hi _ _ => rw [hiL] at hi; cases hi; exact absurd rfl ne

end NoCompiler.Rel.AgreeRV64

namespace NoCompiler.Rel.AgreeRV64

/-- Successor pcs of `i` at `pc`; `none`: an indirect jump (any target). -/
def succs (pc : Word) : Instr → Option (List Word)
  | .jal _ off => some [pc + off.signExtend 64]
  | .jalr .. => none
  | .branch _ _ _ off => some [pc + 4, pc + off.signExtend 64]
  | _ => some [pc + 4]

theorem ite_some {c : Prop} [Decidable c] {x y : State} (h : (if c then some x else none) = some y) :
    x = y := by
  by_cases hc : c
  · rw [if_pos hc] at h; exact Option.some.inj h
  · rw [if_neg hc] at h; cases h

theorem exec_succ {i : Instr} {s s' : State} (hx : exec i s = some s') :
    ∀ qs, succs s.pc i = some qs → s'.pc ∈ qs := by
  intro qs hq
  cases i <;> simp only [succs] at hq <;> cases hq <;> simp only [exec, jumpTo, ea] at hx
  all_goals
    first
    | (cases hx; simp)
    | (split at hx <;> cases hx <;> simp)
    | (split at hx
       · split at hx <;> cases hx <;> simp
       · cases hx; simp)
    | (cases ite_some hx; simp)
    | (simp at hx)

/-- `W ⊆ V` as registers. -/
def sub (W V : Reg → Bool) : Bool := (List.finRange 32).all fun r => !W r || V r

theorem sub_sound {W V : Reg → Bool} (h : sub W V = true) : ∀ r, W r = true → V r = true := by
  intro r hr
  have := List.all_eq_true.1 h r (List.mem_finRange r)
  simp_all

theorem reg_setReg_ne {u : State} {rd r : Reg} {v : Word} (h : rd ≠ r) :
    (u.setReg rd v).reg r = u.reg r := by
  unfold State.setReg
  split
  · rfl
  · simp only [State.reg, State.upd, Ne.symm h, if_false]

/-- An instruction leaves every register but its destination unchanged. -/
theorem exec_reg {i : Instr} {u u₁ : State} (hx : exec i u = some u₁) {r : Reg}
    (hd : dest i ≠ some r) : u₁.reg r = u.reg r := by
  cases i <;> simp only [dest, ne_eq, Option.some.injEq] at hd <;>
    simp only [exec, jumpTo, ea] at hx
  all_goals
    first
    | (cases hx; simp [reg_setReg_ne hd])
    | (cases ite_some hx; simp [reg_setReg_ne hd])
    | (cases ite_some hx; simp)
    | (revert hx; split
       · intro hx; cases ite_some hx; simp
       · intro hx; cases hx; simp)
    | (simp at hx)

/-- The agreement certificate of a code slice `c`: `V pc` registers are known equal at `pc`;
    at addresses outside `c` (where the run leaves), `V` is the exit set. Checked at every
    instruction of `c`: no ECALL, no write to `ra`, it reads only `V pc`, every direct
    successor's set is covered, and the only indirect jump is `ret` (`jalr x0, ra, 0`), whose
    successor is outside `c` and gets `Vexit`. -/
def certOk (c : Code) (V : Word → Reg → Bool) (Vexit : Reg → Bool) : Bool :=
  c.entries.all fun e => match decode e.2 with
    | none => true
    | some i => (i != .ecall) && (dest i != some 1) && readsOk (V e.1) i &&
        match succs e.1 i with
        | some qs => qs.all fun q => sub (V q) (after (V e.1) i)
        | none => (i == .jalr 0 1 0) && sub Vexit (after (V e.1) i)

/-- Transport a finished run of a slice between agreeing entry states. `V` gives `Vexit`
    outside the slice's instruction addresses, and the entry return address is outside. -/
theorem run_transport {c : Code} {D : Dom} {V : Word → Reg → Bool} {Vexit : Reg → Bool}
    (ok : certOk c V Vexit = true)
    (outside : ∀ q, (∀ w, (q, w) ∉ c.entries) → V q = Vexit)
    {s s' t : State} (run : NoCompiler.Rel.Run c D s s') (h : Agree (V s.pc) s t)
    (ra : ∀ w, ((s.reg 1 + (0 : BitVec 12).signExtend 64) &&& ~~~1, w) ∉ c.entries) :
    ∃ t', NoCompiler.Rel.Run c D t t' ∧ Agree (V s'.pc) s' t' := by
  induction run generalizing t with
  | done fin =>
    refine ⟨t, .done ?_, h⟩
    rcases fin with hd | he
    · exact Or.inl (h.pc ▸ hd)
    · exact Or.inr (h.exit ▸ he)
  | @step u u₁ _ inD st _ ih =>
    obtain ⟨i, hi, _, _⟩ := st.instrOk
    have hf : ∃ w, c.fetch u.pc = some w ∧ decode w = some i := by
      unfold Code.instr at hi
      cases hw : c.fetch u.pc with
      | none => rw [hw] at hi; cases hi
      | some w => rw [hw] at hi; exact ⟨w, rfl, hi⟩
    obtain ⟨w, hw, hd⟩ := hf
    have mem := Code.mem_entries_of_fetch hw
    have row := List.all_eq_true.1 ok _ mem
    simp only [hd, Bool.and_eq_true, bne_iff_ne, ne_eq] at row
    obtain ⟨⟨⟨ne, nra⟩, rd⟩, succ⟩ := row
    have hx : exec i u = some u₁ := by
      cases st with
      | exec _ hi' _ hx => rw [hi] at hi'; cases hi'; exact hx
      | sys _ hi' _ _ => rw [hi] at hi'; cases hi'; exact absurd rfl ne
    obtain ⟨t₁, stR, ha, -⟩ := step_agree (L := c) (R := c) h hi (h.pc ▸ hi) rd ne st
    have ra₁ : u₁.reg 1 = u.reg 1 := exec_reg hx nra
    have cover : ∀ r, V u₁.pc r = true → after (V u.pc) i r = true := by
      cases hs : succs u.pc i with
      | some qs =>
        rw [hs] at succ
        exact sub_sound (List.all_eq_true.1 succ _ (exec_succ hx qs hs))
      | none =>
        rw [hs] at succ
        simp only [Bool.and_eq_true, beq_iff_eq] at succ
        obtain ⟨rfl, cov⟩ := succ
        have pc₁ : u₁.pc = (u.reg 1 + (0 : BitVec 12).signExtend 64) &&& ~~~1 := by
          simp only [exec, jumpTo] at hx
          cases ite_some hx; simp
        rw [outside _ (pc₁ ▸ ra), ]
        exact sub_sound cov
    obtain ⟨t', run', ha'⟩ := ih (ha.mono cover) (ra₁ ▸ ra)
    exact ⟨t', .step (h.pc ▸ inD) stR run', ha'⟩

end NoCompiler.Rel.AgreeRV64

namespace NoCompiler.Rel.AgreeRV64

theorem Agree.emit {V : Reg → Bool} {s t : State} (h : Agree V s t) (e : Event) :
    Agree V (s.emit e) (t.emit e) :=
  ⟨by simpa using h.pc, by simpa using h.mem, by simp [h.trace], by simpa using h.exit,
    fun r hr => by simpa using h.reg r hr⟩

theorem Agree.halt {V : Reg → Bool} {s t : State} (h : Agree V s t) (c : Word) :
    Agree V (s.halt c) (t.halt c) :=
  ⟨by simpa using h.pc, by simpa using h.mem, by simpa using h.trace, by simp,
    fun r hr => by simpa using h.reg r hr⟩

theorem Agree.symm {V : Reg → Bool} {s t : State} (h : Agree V s t) : Agree V t s :=
  ⟨h.pc.symm, h.mem.symm, h.trace.symm, h.exit.symm, fun r hr => (h.reg r hr).symm⟩

theorem Agree.refl (V : Reg → Bool) (s : State) : Agree V s s :=
  ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl⟩

end NoCompiler.Rel.AgreeRV64
