import RelTests.ReplaceCtx

/-!
Test of `Ctx.hreg_of_regionRefines` on the toy ISA of `RelTests.ReplaceCtx`: a shared context
with a replaced region whose segments come from `RegionRefines`.

    shared:  0: r3 := r0 + 1   1: jmp 4            2: jmp 9 (leaves the program)
    left:    4: r2 := r3 + 1   5: jmp 2
    right:   4: r2 := r3 + 0   5: r2 := r2 + 1   6: jmp 2

The region (pcs 4–6) differs in instructions and step count. The context table (`C`, checked by
`decide`) covers pcs 0–2 with region entry 4. The region contract is: `r3`, memory and `aux` agree
at entry 4, and `r2`, memory and `aux` agree on return at 2. `RegionRefines` for it is proved
from the toy step function (`region_refines`). `hreg_of_regionRefines` turns it into the
context's region hypothesis, and `match_run` gives: from related entries (only `r0` agreeing), the
final `r2` agree (`ctx_region_match`).
-/
namespace RelTests.ReplaceCtxRegion
open NoCompiler.Shared NoCompiler.Core NoCompiler.Rel.Replace RelTests.ReplaceCtx

def codeL : BitVec 8 → Option TI
  | 0 => some (.addi 3 0 1)
  | 1 => some (.jmp 4)
  | 2 => some (.jmp 9)
  | 4 => some (.addi 2 3 1)
  | 5 => some (.jmp 2)
  | _ => none

def codeR : BitVec 8 → Option TI
  | 0 => some (.addi 3 0 1)
  | 1 => some (.jmp 4)
  | 2 => some (.jmp 9)
  | 4 => some (.addi 2 3 0)
  | 5 => some (.addi 2 2 1)
  | 6 => some (.jmp 2)
  | _ => none

def agr : BitVec 8 → Ab R := fun p =>
  if p = 0 then (regsOf [0], noFlags)
  else if p = 1 then (regsOf [3], noFlags)
  else if p = 4 then (regsOf [3], noFlags)
  else (regsOf [2], noFlags)

def C : Ctx.Cert toy :=
  { cov := fun q => [0, 1, 2].contains q, agr := agr, entry := fun p => p == 4, domL := dom, domR := dom }

theorem ctx_ok : Ctx.ctxOk C [0, 1, 2] codeL codeR regs = true := by decide

/-! ## The toy step, computed -/

abbrev live : Unit → Bool := fun _ => true
abbrev stepL (P : Perm 8) := Ctx.step toy codeL P
abbrev stepR (P : Perm 8) := Ctx.step toy codeR P
abbrev inD : St → Prop := Ctx.inX (L := toy) dom live

def nextA (rd rs : R) (k : BitVec 8) (s : St) : St :=
  { s.setReg rd (s.reg rs + k) with pc := s.pc + 1 }

theorem run_addi (rd rs : R) (k : BitVec 8) (s : St) :
    MOp.run I (lowerT (.addi rd rs k)) s = (.ok (nextA rd rs k s), []) := by
  simp [lowerT, nextPc, MOp.run_cons, MOp.exec1, MOp.step, seqR, VExp.eval, nextA, MState.setReg,
    BinOp.eval]

theorem run_jmp (k : BitVec 8) (s : St) :
    MOp.run I (lowerT (.jmp k)) s = (.ok { s with pc := k }, []) := by
  simp [lowerT, MOp.run_cons, MOp.exec1, MOp.step, seqR, VExp.eval]

theorem step_addi {code : BitVec 8 → Option TI} {P : Perm 8} {s : St} {rd rs : R} {k : BitVec 8}
    (hc : code s.pc = some (.addi rd rs k)) : Ctx.step toy code P s (nextA rd rs k s) :=
  ⟨.addi rd rs k, hc, fun e he => by simp [run_addi] at he,
    by simp [toy, run_addi, Out.toOption]⟩

theorem step_jmp {code : BitVec 8 → Option TI} {P : Perm 8} {s : St} {k : BitVec 8}
    (hc : code s.pc = some (.jmp k)) : Ctx.step toy code P s { s with pc := k } :=
  ⟨.jmp k, hc, fun e he => by simp [run_jmp] at he,
    by simp [toy, run_jmp, Out.toOption]⟩

theorem det {code : BitVec 8 → Option TI} {P : Perm 8} {D : St → Prop} :
    Det (Ctx.step toy code P) D :=
  fun _ _ _ _ ha hb => Ctx.step_det ha hb

/-- Run inversion for a deterministic step. -/
theorem Run.next {code : BitVec 8 → Option TI} {P : Perm 8} {D : St → Prop} {s t f : St}
    (hD : D s) (hs : Ctx.step toy code P s t) (h : Run (Ctx.step toy code P) D s f) :
    Run (Ctx.step toy code P) D t f := by
  cases h with
  | done hf => exact absurd hD hf
  | step _ hs' hr => rw [Ctx.step_det hs hs']; exact hr

theorem Run.stop {step : St → St → Prop} {D : St → Prop} {s f : St} (hD : ¬ D s)
    (h : Run step D s f) : f = s := by
  cases h with
  | done _ => rfl
  | step hin _ _ => exact absurd hin hD

/-! ## The region and its contract -/

def DL : BitVec 8 → St → Prop := fun _ u => inD u ∧ (u.pc = 4 ∨ u.pc = 5)
def DR : BitVec 8 → St → Prop := fun _ u => inD u ∧ (u.pc = 4 ∨ u.pc = 5 ∨ u.pc = 6)

def contract : RegionContract St where
  Rin l r := l.pc = 4 ∧ r.pc = 4 ∧ l.reg 3 = r.reg 3 ∧ l.mem = r.mem ∧ l.aux = r.aux
  Rout _ _ l' r' := l'.pc = 2 ∧ r'.pc = 2 ∧ l'.reg 2 = r'.reg 2 ∧ l'.mem = r'.mem ∧ l'.aux = r'.aux

theorem inPc {s : St} {p : BitVec 8} (h : s.pc = p) (hp : p.toNat < 8 := by decide) : inD s :=
  ⟨by show dom s.pc = true; rw [h]; simpa [dom] using hp, rfl⟩

theorem in4 (s : St) (h : s.pc = 4) : inD s := inPc h

theorem notDL {u : St} (h : u.pc = 2) : ¬ DL 4 u := fun ⟨_, h'⟩ => by rw [h] at h'; revert h'; decide
theorem notDR {u : St} (h : u.pc = 2) : ¬ DR 4 u := fun ⟨_, h'⟩ => by rw [h] at h'; revert h'; decide

/-- The left region's only finished run from pc 4. -/
theorem left_run {P : Perm 8} {s f : St} (hp : s.pc = 4) (h : Run (stepL P) (DL 4) s f) :
    f = { nextA 2 3 1 s with pc := 2 } := by
  have h4 : codeL s.pc = some (.addi 2 3 1) := by rw [hp]; rfl
  have h1 := Run.next ⟨in4 s hp, .inl hp⟩ (step_addi h4) h
  have p1 : (nextA 2 3 1 s).pc = 5 := by simp [nextA, MState.setReg, hp]
  have h5 : codeL (nextA 2 3 1 s).pc = some (.jmp 2) := by rw [p1]; rfl
  have h2 := Run.next ⟨inPc p1, .inr p1⟩ (step_jmp h5) h1
  exact Run.stop (notDL rfl) h2

theorem left_runs {P : Perm 8} {s : St} (hp : s.pc = 4) :
    Run (stepL P) (DL 4) s { nextA 2 3 1 s with pc := 2 } := by
  have h4 : codeL s.pc = some (.addi 2 3 1) := by rw [hp]; rfl
  have p1 : (nextA 2 3 1 s).pc = 5 := by simp [nextA, MState.setReg, hp]
  have h5 : codeL (nextA 2 3 1 s).pc = some (.jmp 2) := by rw [p1]; rfl
  exact .step ⟨in4 s hp, .inl hp⟩ (step_addi h4)
    (.step ⟨inPc p1, .inr p1⟩ (step_jmp h5) (.done (notDL rfl)))

/-- The right region's only finished run from pc 4. -/
def rightEnd (t : St) : St := { nextA 2 2 1 (nextA 2 3 0 t) with pc := 2 }

theorem right_run {P : Perm 8} {t g : St} (hp : t.pc = 4) (h : Run (stepR P) (DR 4) t g) :
    g = rightEnd t := by
  have h4 : codeR t.pc = some (.addi 2 3 0) := by rw [hp]; rfl
  have h1 := Run.next ⟨in4 t hp, .inl hp⟩ (step_addi h4) h
  have p1 : (nextA 2 3 0 t).pc = 5 := by simp [nextA, MState.setReg, hp]
  have h5 : codeR (nextA 2 3 0 t).pc = some (.addi 2 2 1) := by rw [p1]; rfl
  have h2 := Run.next ⟨inPc p1, .inr (.inl p1)⟩ (step_addi h5) h1
  have p2 : (nextA 2 2 1 (nextA 2 3 0 t)).pc = 6 := by simp [nextA, MState.setReg, hp]
  have h6 : codeR (nextA 2 2 1 (nextA 2 3 0 t)).pc = some (.jmp 2) := by rw [p2]; rfl
  have h3 := Run.next ⟨inPc p2, .inr (.inr p2)⟩ (step_jmp h6) h2
  exact Run.stop (notDR rfl) h3

theorem right_runs {P : Perm 8} {t : St} (hp : t.pc = 4) : Run (stepR P) (DR 4) t (rightEnd t) := by
  have h4 : codeR t.pc = some (.addi 2 3 0) := by rw [hp]; rfl
  have p1 : (nextA 2 3 0 t).pc = 5 := by simp [nextA, MState.setReg, hp]
  have h5 : codeR (nextA 2 3 0 t).pc = some (.addi 2 2 1) := by rw [p1]; rfl
  have p2 : (nextA 2 2 1 (nextA 2 3 0 t)).pc = 6 := by simp [nextA, MState.setReg, hp]
  have h6 : codeR (nextA 2 2 1 (nextA 2 3 0 t)).pc = some (.jmp 2) := by rw [p2]; rfl
  exact .step ⟨in4 t hp, .inl hp⟩ (step_addi h4)
    (.step ⟨inPc p1, .inr (.inl p1)⟩ (step_addi h5)
      (.step ⟨inPc p2, .inr (.inr p2)⟩ (step_jmp h6)
        (.done (notDR rfl))))

/-- **The region meets its contract** (fixed entries: `PartialEquiv` and `TermPres`). -/
theorem region_refines (P : Perm 8) : RegionRefines (stepL P) (stepR P) (DL 4) (DR 4) contract := by
  rintro s t ⟨hs, ht, h3, hm, ha⟩
  refine ⟨fun _ l r _ hl hr => ?_, fun _ => Run.exec det (right_runs ht) trivial⟩
  rw [left_run hs hl, right_run ht hr]
  refine ⟨rfl, rfl, ?_, by simp [nextA, rightEnd, MState.setReg, hm], by simp [nextA, rightEnd, MState.setReg, ha]⟩
  simp [nextA, rightEnd, MState.setReg, h3]

/-! ## Through `hreg_of_regionRefines` to the whole program -/

abbrev Z : BitVec 8 → Prop := fun _ => False
abbrev G : St → Prop := fun _ => True

theorem pc4 {l : St} (h : C.entry (Ctx.pcOf toy l) = true) : l.pc = 4 := by
  simpa [C, Ctx.pcOf, toy] using h

def hreg (P : Perm 8) :=
  Ctx.hreg_of_regionRefines (L := toy) (live := live)
    (G := G) (Z := Z) C (fun _ => DL 4) (fun _ => DR 4) (fun _ => contract)
    (fun _ _ => region_refines P)
    (fun l h hin => ⟨hin, .inl (pc4 h)⟩)
    (fun _ _ _ h => h.1) (fun _ _ _ h => h.1)
    (fun l r ⟨_, ag, _⟩ h => by
      have hl := pc4 h
      have hr : r.pc = 4 := ag.pc.symm.trans hl
      refine ⟨hl, hr, ?_, funext fun a => ag.mem a id, ag.aux⟩
      apply ag.reg (3 : R)
      show (agr l.pc).1 (3 : R) = true
      rw [hl]; decide)
    (fun l r l' r' _ _ ⟨hl, hr, h2, hm, ha⟩ => by
      refine ⟨trivial, ⟨fun x hx => ?_, fun f hf => ?_, fun a _ => by show l'.mem a = r'.mem a; rw [hm],
        hl.trans hr.symm, ha⟩,
        Ctx.pt_of C (by show Ctx.okPt C l'.pc = true; rw [hl]; decide) rfl rfl⟩
      · have key : ∀ y : Fin 4, (agr 2).1 y = true → y = 2 := by decide
        have hx' : (agr 2).1 x = true := by rw [← hl]; exact hx
        have : x = (2 : R) := key x hx'
        subst this; exact h2
      · have hf' : (agr 2).2 f = true := by rw [← hl]; exact hf
        cases f <;> simp [agr, noFlags] at hf')
    (fun l _ _ h => Run.exec det (left_runs (pc4 h)) trivial)

/-- **The context with a replaced region.** From related entries at pc 0 (only `r0` agrees),
    every finished left run is matched by a finished right run with the same `r2`. -/
theorem ctx_region_match {P : Perm 8} {l r f : St}
    (h0 : l.pc = 0 ∧ l.reg 0 = r.reg 0 ∧ l.mem = r.mem ∧ r.pc = 0 ∧ l.aux = r.aux)
    (run : Run (stepL P) inD l f) :
    ∃ g, Run (stepR P) inD r g ∧ f.reg 2 = g.reg 2 := by
  obtain ⟨hl, h0r, hm, hr, ha⟩ := h0
  have ag0 : MAgree (agr l.pc).1 (agr l.pc).2 Z l r := by
    rw [hl]
    refine ⟨fun x hx => ?_, fun f hf => ?_, fun a _ => by rw [hm], hl.trans hr.symm, ha⟩
    · have : x = 0 := by revert hx; revert x; decide
      subst this; exact h0r
    · cases f <;> simp [agr, noFlags] at hf
  have inv : Ctx.Inv C live G Z l r :=
    ⟨trivial, ag0, Ctx.pt_of C (by show Ctx.okPt C l.pc = true; rw [hl]; decide) rfl rfl⟩
  obtain ⟨g, hg, _, ag, _⟩ := Ctx.match_run (live := live) C (Ctx.rowsOk_of_ctxOk C ctx_ok fun q h => by simpa [C] using h)
    (fun r => List.mem_finRange r)
    (fun _ _ _ _ _ _ _ e _ => by cases e <;> simp [MissesRd])
    (fun _ _ _ _ _ => trivial) (fun _ _ _ _ h _ => by simp [C] at h) (fun _ _ _ _ h _ => by simp [C] at h) (hreg P) inv run
  refine ⟨g, hg, ?_⟩
  have hf : dom f.pc = false := by
    have := run_not_in run
    cases e : dom f.pc
    · rfl
    · exact absurd (⟨e, rfl⟩ : inD f) this
  have h2 : (agr f.pc).1 2 = true := by
    have : f.pc.toNat ≥ 8 := by simpa [dom] using hf
    have h0 : f.pc ≠ 0 := by intro e; rw [e] at this; simp at this
    have h1 : f.pc ≠ 1 := by intro e; rw [e] at this; simp at this
    have h4 : f.pc ≠ 4 := by intro e; rw [e] at this; simp at this
    simp only [agr, h0, h1, h4, ite_false]
    decide
  exact ag.reg (2 : Fin 4) h2

end RelTests.ReplaceCtxRegion
