import RelTests.CtxScale.Toy

/-!
Declared target sets of a dynamic jump (`Ctx.Cert.jt`, `relSim`'s `hjt`) on the 32-bit toy:
`r1 := r1 + 1; jr r2` at 0x1000, where `r2` holds one of two continuations (0x1008: `r1 += 2`,
0x100c: `r1 += 3`), both jumping out. The table declares {0x1008, 0x100c} at 0x1004; a left
invariant supplies `hjt` (the actual target is one of them).
Negatives: no declared set; a declared target that is not a valid point.
-/
namespace RelTests.CtxScale.Jt
open NoCompiler.Shared NoCompiler.Core NoCompiler.Rel.Replace RelTests.CtxScale

def code : BitVec 32 → Option TI := fun p =>
  if p = 0x1000 then some (.addi 1 1 1)
  else if p = 0x1004 then some (.jr 2)
  else if p = 0x1008 then some (.addi 1 1 2)
  else if p = 0x100c then some (.addi 1 1 3)
  else if p = 0x1010 then some (.jmp 0)
  else none

def dom : BitVec 32 → Bool := fun p => decide (0x1000 ≤ p.toNat ∧ p.toNat < 0x1014)

def pcs : List (BitVec 32) := [0x1000, 0x1004, 0x1008, 0x100c, 0x1010]

def C : Ctx.Cert toy where
  cov q := pcs.contains q
  agr _ := allAb
  entry _ := false
  domL := dom
  domR := dom
  jt q := if q = 0x1004 then [0x1008, 0x100c] else []

theorem ctx_ok : Ctx.ctxOk C pcs code code regs = true := by decide +kernel

theorem sim {P : Perm 32} {G : toy.State → Prop}
    (hG : ∀ l l', G l → C.cov (Ctx.pcOf toy l) = true → Ctx.step toy code P l l' → G l')
    (hjt : ∀ l l', G l → C.cov (Ctx.pcOf toy l) = true → (C.jt (Ctx.pcOf toy l)).isEmpty = false →
      Ctx.step toy code P l l' → Ctx.pcOf toy l' ∈ C.jt (Ctx.pcOf toy l)) :
    RelSim (Ctx.step toy code P) (Ctx.step toy code P) (Ctx.inX (L := toy) dom (fun _ => true))
      (Ctx.inX (L := toy) dom (fun _ => true)) (Ctx.Inv C (fun _ => true) G (fun _ => False))
      (Ctx.Inv C (fun _ => true) G (fun _ => False)) :=
  Ctx.relSim C (Ctx.rowsOk_of_ctxOk C ctx_ok fun q h => by simpa [C] using h)
    (fun r => List.mem_finRange r)
    (fun _ _ _ _ _ _ _ e _ => by cases e <;> simp [MissesRd])
    hG (fun _ _ _ _ h _ => by simp [C] at h) hjt
    (fun _ _ _ _ hent _ => by simp [C] at hent)

/-- No declared set: the dynamic jump is rejected. -/
example : Ctx.ctxOk ({ C with jt := fun _ => [] } : Ctx.Cert toy) pcs code code regs = false := by
  decide +kernel

/-- A declared target inside the program that is not a covered point. -/
example : Ctx.ctxOk ({ C with jt := fun q => if q = 0x1004 then [0x1008, 0x1006] else [] } :
    Ctx.Cert toy) pcs code code regs = false := by decide +kernel

end RelTests.CtxScale.Jt
