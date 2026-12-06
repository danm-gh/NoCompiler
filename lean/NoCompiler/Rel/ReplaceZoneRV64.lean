import NoCompiler.Rel.ReplaceAgreeRV64

/-!
Agreement outside a zone (docs/rel/replacement.md §5, stack zones): two RV64 states agreeing on
pc, trace, exit, the registers `V`, and memory outside `W` (a dead stack area where a replaced
region may leave different bytes). The congruence of `Rel.AgreeRV64.exec_agree`, for instructions
whose loads miss `W`.
-/
namespace NoCompiler.Rel.AgreeRV64
open NoCompiler

structure AgreeZ (W : Word → Prop) (V : Reg → Bool) (s t : State) : Prop where
  pc : s.pc = t.pc
  mem : ∀ x, ¬ W x → s.mem x = t.mem x
  trace : s.trace = t.trace
  exit : s.exit = t.exit
  reg : ∀ r, V r = true → s.reg r = t.reg r

namespace AgreeZ
variable {W : Word → Prop} {V : Reg → Bool} {s t : State}

theorem of_agree (h : Agree V s t) : AgreeZ W V s t :=
  ⟨h.pc, fun x _ => by rw [h.mem], h.trace, h.exit, h.reg⟩

/-- With an empty zone, plain agreement. -/
theorem toAgree (h : AgreeZ W V s t) (hW : ∀ x, ¬ W x) : Agree V s t :=
  ⟨h.pc, funext fun x => h.mem x (hW x), h.trace, h.exit, h.reg⟩

/-- The pieces of `Agree` the setters need. -/
theorem agreeMem (h : AgreeZ W V s t) : Agree V s (t.setMem s.mem) :=
  ⟨by simpa using h.pc, by simp, by simpa using h.trace, by simpa using h.exit,
    fun r hr => by simpa using h.reg r hr⟩

theorem mono {V' : Reg → Bool} (h : AgreeZ W V s t) (sub : ∀ r, V' r = true → V r = true) :
    AgreeZ W V' s t :=
  ⟨h.pc, h.mem, h.trace, h.exit, fun r hr => h.reg r (sub r hr)⟩

theorem monoW {W' : Word → Prop} (h : AgreeZ W V s t) (sub : ∀ x, W x → W' x) :
    AgreeZ W' V s t :=
  ⟨h.pc, fun x hx => h.mem x fun hw => hx (sub x hw), h.trace, h.exit, h.reg⟩

theorem setPc (h : AgreeZ W V s t) (p : Word) : AgreeZ W V (s.setPc p) (t.setPc p) :=
  ⟨rfl, fun x hx => by simpa using h.mem x hx, by simpa using h.trace, by simpa using h.exit,
    fun r hr => by simpa using h.reg r hr⟩

theorem setReg (h : AgreeZ W V s t) (rd : Reg) (v : Word) :
    AgreeZ W (add V rd) (s.setReg rd v) (t.setReg rd v) := by
  have a := (Agree.setReg (h.agreeMem) rd v)
  refine ⟨by simpa using h.pc, fun x hx => by simpa using h.mem x hx, by simpa using h.trace,
    by simpa using h.exit, fun r hr => ?_⟩
  have := a.reg r hr
  have e : ((t.setMem s.mem).setReg rd v).reg r = (t.setReg rd v).reg r := by
    unfold State.setReg; split <;> simp [State.reg, State.setMem, State.upd]
  rw [← e]; exact this

theorem setMem (h : AgreeZ W V s t) {m m' : Word → Byte} (hm : ∀ x, ¬ W x → m x = m' x) :
    AgreeZ W V (s.setMem m) (t.setMem m') :=
  ⟨by simpa using h.pc, fun x hx => by simpa using hm x hx, by simpa using h.trace,
    by simpa using h.exit, fun r hr => by simpa using h.reg r hr⟩

end AgreeZ

theorem writeLE_congr {m m' : Word → Byte} {x : Word} (hx : m x = m' x) :
    ∀ (n : Nat) (a : Word) (v : Nat), Shared.writeLE m a v n x = Shared.writeLE m' a v n x
  | 0, _, _ => hx
  | n + 1, a, v => by
    simp only [Shared.writeLE]
    split
    · rfl
    · exact writeLE_congr hx n _ _

theorem loadVal_congr {m m' : Word → Byte} {op : LdOp} {a : Word}
    (h : ∀ j < op.width, m (a + BitVec.ofNat 64 j) = m' (a + BitVec.ofNat 64 j)) :
    loadVal op m a = loadVal op m' a := by
  cases op <;> simp only [loadVal, read8, read16, read32, read64] <;>
    rw [Shared.readLE_congr (fun i hi => h i (by simp [LdOp.width]; omega))]

/-- The loads of `i` at `s` miss `W`. -/
def LoadsMiss (W : Word → Prop) (i : Instr) (s : State) : Prop :=
  ∀ op rd rs1 off, i = .load op rd rs1 off → ∀ j < op.width, ¬ W (ea s rs1 off + BitVec.ofNat 64 j)

theorem exec_agreeZ {W : Word → Prop} {V : Reg → Bool} {i : Instr} {s t s' : State}
    (h : AgreeZ W V s t) (ok : readsOk V i = true) (hl : LoadsMiss W i s)
    (hx : exec i s = some s') : ∃ t', exec i t = some t' ∧ AgreeZ W (after V i) s' t' := by
  have hr := readsOk_reg h.agreeMem ok
  have hr' : ∀ r ∈ reads i, s.reg r = t.reg r := fun r hm => by simpa using hr r hm
  have hpc := h.pc
  cases i with
  | load op rd rs1 off =>
    have e : s.reg rs1 = t.reg rs1 := hr' rs1 (by simp [reads])
    have ea' : ea t rs1 off = ea s rs1 off := by simp [ea, e]
    simp only [exec] at hx ⊢
    by_cases ha : aligned (ea s rs1 off) op.width
    · rw [if_pos ha] at hx; cases hx
      rw [if_pos (ea' ▸ ha), ea', ← hpc]
      have hv : loadVal op s.mem (ea s rs1 off) = loadVal op t.mem (ea s rs1 off) :=
        loadVal_congr fun j hj => h.mem _ (hl op rd rs1 off rfl j hj)
      rw [hv]
      exact ⟨_, rfl, (h.setReg rd _).setPc _⟩
    · rw [if_neg ha] at hx; cases hx
  | store op rs1 rs2 off =>
    have e1 : s.reg rs1 = t.reg rs1 := hr' rs1 (by simp [reads])
    have e2 : s.reg rs2 = t.reg rs2 := hr' rs2 (by simp [reads])
    have ea' : ea t rs1 off = ea s rs1 off := by simp [ea, e1]
    simp only [exec] at hx ⊢
    by_cases ha : aligned (ea s rs1 off) op.width
    · rw [if_pos ha] at hx; cases hx
      rw [if_pos (ea' ▸ ha), ea', ← e2, ← hpc]
      exact ⟨_, rfl, (h.setMem fun x hx => writeLE_congr (h.mem x hx) _ _ _).setPc _⟩
    · rw [if_neg ha] at hx; cases hx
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
    have e : s.reg rs1 = t.reg rs1 := hr' rs1 (by simp [reads])
    simp only [exec, jumpTo] at hx ⊢
    by_cases ha : aligned ((s.reg rs1 + off.signExtend 64) &&& ~~~1) 4
    · rw [if_pos ha] at hx; cases hx
      rw [← e, ← hpc, if_pos ha]
      exact ⟨_, rfl, (h.setReg rd _).setPc _⟩
    · rw [if_neg ha] at hx; cases hx
  | branch op rs1 rs2 off =>
    have e1 : s.reg rs1 = t.reg rs1 := hr' rs1 (by simp [reads])
    have e2 : s.reg rs2 = t.reg rs2 := hr' rs2 (by simp [reads])
    simp only [exec, jumpTo] at hx ⊢
    rw [← e1, ← e2, ← hpc]
    by_cases hb : evalBr op (s.reg rs1) (s.reg rs2) = true
    · rw [if_pos hb] at hx ⊢
      by_cases ha : aligned (s.pc + off.signExtend 64) 4
      · rw [if_pos ha] at hx ⊢; cases hx; exact ⟨_, rfl, h.setPc _⟩
      · rw [if_neg ha] at hx; cases hx
    · rw [if_neg hb] at hx ⊢; cases hx; exact ⟨_, rfl, h.setPc _⟩
  | iop op rd rs1 imm =>
    have e : s.reg rs1 = t.reg rs1 := hr' rs1 (by simp [reads])
    simp only [exec] at hx; cases hx
    exact ⟨_, by simp only [exec]; rfl, by rw [e, hpc]; exact (h.setReg rd _).setPc _⟩
  | addiw rd rs1 imm =>
    have e : s.reg rs1 = t.reg rs1 := hr' rs1 (by simp [reads])
    simp only [exec] at hx; cases hx
    exact ⟨_, by simp only [exec]; rfl, by rw [e, hpc]; exact (h.setReg rd _).setPc _⟩
  | shift op rd rs1 sh =>
    have e : s.reg rs1 = t.reg rs1 := hr' rs1 (by simp [reads])
    simp only [exec] at hx; cases hx
    exact ⟨_, by simp only [exec]; rfl, by rw [e, hpc]; exact (h.setReg rd _).setPc _⟩
  | shiftw op rd rs1 sh =>
    have e : s.reg rs1 = t.reg rs1 := hr' rs1 (by simp [reads])
    simp only [exec] at hx; cases hx
    exact ⟨_, by simp only [exec]; rfl, by rw [e, hpc]; exact (h.setReg rd _).setPc _⟩
  | rop op rd rs1 rs2 =>
    have e1 : s.reg rs1 = t.reg rs1 := hr' rs1 (by simp [reads])
    have e2 : s.reg rs2 = t.reg rs2 := hr' rs2 (by simp [reads])
    simp only [exec] at hx; cases hx
    exact ⟨_, by simp only [exec]; rfl, by rw [e1, e2, hpc]; exact (h.setReg rd _).setPc _⟩
  | rwop op rd rs1 rs2 =>
    have e1 : s.reg rs1 = t.reg rs1 := hr' rs1 (by simp [reads])
    have e2 : s.reg rs2 = t.reg rs2 := hr' rs2 (by simp [reads])
    simp only [exec] at hx; cases hx
    exact ⟨_, by simp only [exec]; rfl, by rw [e1, e2, hpc]; exact (h.setReg rd _).setPc _⟩
  | uop op rd rs1 =>
    have e : s.reg rs1 = t.reg rs1 := hr' rs1 (by simp [reads])
    simp only [exec] at hx; cases hx
    exact ⟨_, by simp only [exec]; rfl, by rw [e, hpc]; exact (h.setReg rd _).setPc _⟩
  | ecall => simp [exec] at hx
  | unimp => simp [exec] at hx

theorem instrOk_top' (i : Instr) (s : State) : InstrOk Perm.top i s := by
  cases i <;> simp [InstrOk, SysOk, Shared.Perm.top_canRead, Shared.Perm.top_canWrite]

/-- `step_agree` outside a zone (the top permission). -/
theorem step_agreeZ {L R : Code} {W : Word → Prop} {V : Reg → Bool} {s t s' : State} {i : Instr}
    (h : AgreeZ W V s t) (hiL : L.instr s.pc = some i) (hiR : R.instr t.pc = some i)
    (ok : readsOk V i = true) (ne : i ≠ .ecall) (hl : LoadsMiss W i s)
    (st : Step L Perm.top s s') :
    ∃ t', Step R Perm.top t t' ∧ AgreeZ W (after V i) s' t' ∧
      ∀ t'', Step R Perm.top t t'' → t'' = t' := by
  cases st with
  | exec live hi _ hx =>
    rw [hiL] at hi; cases hi
    obtain ⟨t', ht, ha⟩ := exec_agreeZ h ok hl hx
    refine ⟨t', .exec (h.exit ▸ live) hiR (instrOk_top' _ _) ht, ha, fun t'' st'' => ?_⟩
    cases st'' with
    | exec _ hi'' _ hx'' => rw [hiR] at hi''; cases hi''; rw [ht] at hx''; exact (Option.some.inj hx'').symm
    | sys _ hi'' _ _ => rw [hiR] at hi''; cases hi''; exact absurd rfl ne
  | sys _ hi _ _ => rw [hiL] at hi; cases hi; exact absurd rfl ne

end NoCompiler.Rel.AgreeRV64
