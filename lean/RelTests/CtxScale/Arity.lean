import NoCompiler.Rel.Replacement.Context.Seg

/-!
Opaque destinations (`Ctx.Cert.ar`, `relSim`'s `har`): a 32-bit toy with one opaque operation
`mul` (one result). Shared code `r1 := r2 * r3` (opaque) at 0x1000, then a jump out. Only `r2`,
`r3` and the flags agree at entry; `r1` must agree at the exit.
- With `ar mul = 1` (`har`: `opSem mul` gives one result) the table is accepted and `relSim` gives
  the `RelSim`.
- Negative: with the default `ar = 0` the opaque destination is not added and the exit is
  rejected.
-/
namespace RelTests.CtxScale.Arity
open NoCompiler.Shared NoCompiler.Core NoCompiler.Rel.Replace

abbrev R := Fin 8
abbrev St := MState 32 R Unit

inductive Op | mul
  deriving DecidableEq

def I : OpSem 32 R Op Unit :=
  { opSem := fun | .mul, vs, f, u => ([vs.headD 0 * (vs.getD 1 0)], f, u) }

inductive TI
  | mul (rd rs1 rs2 : R)
  | jmp (k : BitVec 32)
  deriving DecidableEq

def nextPc : MOp 32 R Op := .setPc (.bin .add .pc (.lit 4))

def lowerT : TI → List (MOp 32 R Op)
  | .mul rd rs1 rs2 => [.opaque .mul [rd] [rs1, rs2], nextPc]
  | .jmp k => [.setPc (.lit k)]

def toy : IsaLowering 32 where
  State := St
  Instr := TI
  R := R
  X := Op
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
    cases i <;> simp only [lowerT, nextPc, MOp.run_cons, MOp.run_nil, MOp.exec1, MOp.step, seqR,
      ↓reduceIte] <;> (try split) <;> simp [Out.handoff]

instance : DecidableEq toy.Instr := inferInstanceAs (DecidableEq TI)

def regs : List R := List.finRange 8
def allF : FlagBit → Bool := fun _ => true

def code : BitVec 32 → Option TI := fun p =>
  if p = 0x1000 then some (.mul 1 2 3)
  else if p = 0x1004 then some (.jmp 0x2000)
  else none

def dom : BitVec 32 → Bool := fun p => decide (0x1000 ≤ p.toNat ∧ p.toNat < 0x1008)

def pcs : List (BitVec 32) := [0x1000, 0x1004]

/-- `ar` unset (0): the opaque destination is not added. -/
def C0 : Ctx.Cert toy where
  cov q := pcs.contains q
  agr q := if q = 0x1000 then (fun (r : R) => r == 2 || r == 3, allF) else (fun (r : R) => r == 1, allF)
  entry _ := false
  domL := dom
  domR := dom

/-- `ar mul = 1`. -/
def C : Ctx.Cert toy := { C0 with ar := fun | .mul => 1 }

theorem har : ∀ x vs f a, C.ar x ≤ (toy.I.opSem x vs f a).1.length := by
  intro x vs f a; cases x; simp [C, toy, I]

theorem ctx_ok : Ctx.ctxOk C pcs code code regs = true := by decide +kernel

theorem sim {P : Perm 32} {G : toy.State → Prop}
    (hG : ∀ l l', G l → C.cov (Ctx.pcOf toy l) = true → Ctx.step toy code P l l' → G l') :
    RelSim (Ctx.step toy code P) (Ctx.step toy code P) (Ctx.inX (L := toy) dom (fun _ => true))
      (Ctx.inX (L := toy) dom (fun _ => true)) (Ctx.Inv C (fun _ => true) G (fun _ => False))
      (Ctx.Inv C (fun _ => true) G (fun _ => False)) :=
  Ctx.relSim C (Ctx.rowsOk_of_ctxOk C ctx_ok fun q h => by simpa [C, C0] using h)
    (fun r => List.mem_finRange r)
    (fun _ _ _ _ _ _ _ e _ => by cases e <;> simp [MissesRd])
    hG (fun _ _ _ _ h _ => by simp [C, C0] at h) (fun _ _ _ _ h _ => by simp [C, C0] at h)
    (fun _ _ _ _ hent _ => by simp [C, C0] at hent) har

/-- Without the arity, `r1` is not known to agree after the opaque `mul`. -/
example : Ctx.ctxOk C0 pcs code code regs = false := by decide +kernel

end RelTests.CtxScale.Arity
