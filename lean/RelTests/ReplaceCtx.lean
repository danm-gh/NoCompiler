import NoCompiler.Rel.Replacement.Context

/-!
Tests of the context checker `Rel.ReplaceCtx` on a toy 8-bit ISA with four registers, lowered to
`Shared.MOp`.

Positive: two programs sharing pcs 0–2 and differing in dead code at pc 5; a table where only
`r0` agrees at entry (`r1`–`r3` may differ) is checked by `decide` and gives `match_run`: the
final states agree on `r2`.
Negative: a table that does not make the load address agree, a table that leaves a reachable pc
uncovered, a table that claims more than the code gives, and two programs differing at a
covered pc are all rejected.
-/
namespace RelTests.ReplaceCtx
open NoCompiler.Shared NoCompiler.Core NoCompiler.Rel.Replace

abbrev R := Fin 4
abbrev St := MState 8 R Unit
def I : OpSem 8 R Empty Unit := { opSem := fun x => x.elim }

inductive TI
  | addi (rd rs : R) (k : BitVec 8)
  | ld (rd rs : R)
  | jmp (k : BitVec 8)
  deriving DecidableEq

def nextPc : MOp 8 R Empty := .setPc (.bin .add .pc (.lit 1))

def lowerT : TI → List (MOp 8 R Empty)
  | .addi rd rs k => [.setReg rd (.bin .add (.reg rs) (.lit k)), nextPc]
  | .ld rd rs => [.load rd { bytes := 1 } (.reg rs), nextPc]
  | .jmp k => [.setPc (.lit k)]

def toy : IsaLowering 8 where
  State := St
  Instr := TI
  R := R
  X := Empty
  A := Unit
  I := I
  view := id
  unview := id
  unview_view := fun _ => rfl
  exec i s := (MOp.run I (lowerT i) s).1.toOption
  InstrOk P i s := ∀ e ∈ (MOp.run I (lowerT i) s).2, e.allowedBy P
  handoff _ _ := none
  lower i := some (lowerT i)
  lower_exact i ops s h := by cases h; simp
  lower_access i ops s P h _ := by cases h; simp
  lower_sys i ops s h := by
    cases h
    cases i <;> simp only [lowerT, nextPc, MOp.run_cons, MOp.run_nil, MOp.exec1, MOp.step, I, seqR, Nat.mod_one, decide_true, Bool.true_and, ↓reduceIte] <;>
      (try split) <;> simp [Out.handoff]

instance : DecidableEq toy.Instr := inferInstanceAs (DecidableEq TI)

/-- `r3 := r0 + 1; r2 := load8 [r3]; jmp 9` -/
def shared : BitVec 8 → Option TI
  | 0 => some (.addi 3 0 1)
  | 1 => some (.ld 2 3)
  | 2 => some (.jmp 9)
  | _ => none

def codeL : BitVec 8 → Option TI := fun p => if p = 5 then some (.addi 1 1 7) else shared p
def codeR : BitVec 8 → Option TI := fun p => if p = 5 then some (.jmp 0) else shared p

def dom : BitVec 8 → Bool := fun p => p.toNat < 8

def regsOf (l : List Nat) : R → Bool := fun r => l.contains r.val
def noFlags : FlagBit → Bool := fun _ => false

def agr : BitVec 8 → Ab R := fun p =>
  if p = 0 then (regsOf [0], noFlags)
  else if p = 1 then (regsOf [0, 3], noFlags)
  else if p = 2 then (regsOf [0, 2, 3], noFlags)
  else (regsOf [2], noFlags)

def C : Ctx.Cert toy := { cov := fun q => [0, 1, 2].contains q, agr := agr, entry := fun _ => false, domL := dom, domR := dom }

def regs : List R := List.finRange 4

theorem ctx_ok : Ctx.ctxOk C [0, 1, 2] codeL codeR regs = true := by decide

theorem run_not_in {σ : Type} {step : σ → σ → Prop} {inD : σ → Prop} {s f : σ}
    (h : Run step inD s f) : ¬ inD f := by
  induction h with
  | done hn => exact hn
  | step _ _ _ ih => exact ih

/-- The positive instance: no zone (`Z = ∅`), no left invariant, no regions. -/
theorem toy_match {P : Perm 8} {l r f : St} (h0 : (l.pc = 0) ∧ l.reg 0 = r.reg 0 ∧ l.mem = r.mem ∧ r.pc = 0 ∧
      l.aux = r.aux)
    (run : Run (Ctx.step toy codeL P) (Ctx.inX (L := toy) dom (fun _ => true)) l f) :
    ∃ g, Run (Ctx.step toy codeR P) (Ctx.inX (L := toy) dom (fun _ => true)) r g ∧
      f.reg 2 = g.reg 2 := by
  obtain ⟨hl, h0r, hm, hr, ha⟩ := h0
  have ag0 : MAgree (agr l.pc).1 (agr l.pc).2 (fun _ : BitVec 8 => False) l r := by
    rw [hl]
    refine ⟨fun x hx => ?_, fun f hf => ?_, fun a _ => by rw [hm], hl.trans hr.symm, ha⟩
    · have : x = 0 := by revert hx; revert x; decide
      subst this; exact h0r
    · cases f <;> simp [agr, noFlags] at hf
  have inv : Ctx.Inv C (fun _ => true) (fun _ => True) (fun _ => False) l r :=
    ⟨trivial, ag0, Ctx.pt_of C (by show Ctx.okPt C l.pc = true; rw [hl]; decide) rfl rfl⟩
  obtain ⟨g, hg, _, ag, _⟩ := Ctx.match_run (live := fun _ => true) C (Ctx.rowsOk_of_ctxOk C ctx_ok fun q h => by simpa [C] using h)
    (fun r => List.mem_finRange r)
    (fun _ _ _ _ _ _ _ e _ => by cases e <;> simp [MissesRd])
    (fun _ _ _ _ _ => trivial)
    (fun _ _ _ _ h _ => by simp [C] at h) (fun _ _ _ _ h _ => by simp [C] at h)
    (fun _ _ ⟨_, _, ok⟩ hp hent _ => by simp [C] at hent)
    inv run
  refine ⟨g, hg, ?_⟩
  -- `f` is finished: outside the domain, so not a covered pc, and `r2` agrees there
  have hf : dom f.pc = false := by
    have := run_not_in run
    cases e : dom f.pc
    · rfl
    · exact absurd (⟨e, rfl⟩ : Ctx.inX (L := toy) dom (fun _ => true) f) this
  have h2 : (agr f.pc).1 2 = true := by
    have : f.pc.toNat ≥ 8 := by simpa [dom] using hf
    have h0 : f.pc ≠ 0 := by intro e; rw [e] at this; simp at this
    have h1 : f.pc ≠ 1 := by intro e; rw [e] at this; simp at this
    have h2 : f.pc ≠ 2 := by intro e; rw [e] at this; simp at this
    simp only [agr, h0, h1, h2, ite_false]
    decide
  exact ag.reg (2 : Fin 4) h2

/-! ### Negatives: each rejected table -/

/-- `r0` not agreeing at entry: `r3 = r0 + 1` may differ, but the table claims it agrees at 1. -/
def agrNoR0 : BitVec 8 → Ab R := fun p => if p = 0 then (regsOf [], noFlags) else agr p
theorem noR0_rejected :
    Ctx.ctxOk ({ C with agr := agrNoR0 } : Ctx.Cert toy) [0, 1, 2] codeL codeR regs = false := by decide

/-- `r3` (the load address) not agreeing at 1: the load is rejected (`postList = none`). -/
def agrAddr : BitVec 8 → Ab R := fun p => if p = 1 then (regsOf [0], noFlags) else agr p
theorem addr_rejected : Ctx.ctxOk ({ C with agr := agrAddr } : Ctx.Cert toy) [0, 1, 2] codeL codeR regs = false := by
  decide

/-- Pc 2 (reached from 1) not covered. -/
theorem uncovered_rejected : Ctx.ctxOk ({ C with cov := fun q => [0, 1].contains q } : Ctx.Cert toy) [0, 1] codeL codeR regs = false := by
  decide

/-- Claiming `r1` agrees at the exit: never established. -/
def agrR1 : BitVec 8 → Ab R := fun p => if p = 9 then (regsOf [1, 2], noFlags) else agr p
theorem overclaim_rejected : Ctx.ctxOk ({ C with agr := agrR1 } : Ctx.Cert toy) [0, 1, 2] codeL codeR regs = false := by
  decide

/-- The programs differ at a covered pc. -/
def codeR' : BitVec 8 → Option TI := fun p => if p = 1 then some (.ld 2 0) else codeR p
theorem differ_rejected : Ctx.ctxOk C [0, 1, 2] codeL codeR' regs = false := by decide

end RelTests.ReplaceCtx
