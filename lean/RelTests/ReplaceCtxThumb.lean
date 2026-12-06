import NoCompiler.Rel.ReplaceCtx
import NoCompiler.Armv7em.Lower

/-!
The context checker (`Rel/ReplaceCtx`, shared `MOp` form) on a real ISA: Thumb-2 through
`Armv7em.Lower.isa`. Two programs share `r1 := r0 + 1; r2 := r1 + 2; b 0x2000` at 0x1000 and
differ in dead code at 0x1010. The table (`r0`–`r2` and the flags agreeing at entry, `r2` at the
exit) is checked by `decide`; `Ctx.relSim` gives the `RelSim` with no hand-written run proof.

Two Thumb-specific facts of the shared check, seen here:
- Every lowered Thumb instruction starts with the IT decision, which reads the flags and the
  ISA-local state and writes the scratch register: the flags and the scratch register (`none`,
  0 between instructions) must agree.
- The IT-skip path (`ite`, fall-through) leaves the destination unchanged, so a destination agrees
  after the instruction only if it agreed before (`meet` of the two paths). Outside IT blocks this
  is imprecise; using a known `itState = 0` would sharpen it (a later change of `postList`).
Negatives: the programs differ at a covered pc; the entry does not make `r0` agree; the exit
claims `r1`, which the shared code does not establish.
-/
namespace RelTests.ReplaceCtxThumb
open NoCompiler NoCompiler.Shared NoCompiler.Core NoCompiler.Rel.Replace NoCompiler.Armv7em

abbrev L : IsaLowering 32 := Lower.isa Profile.base

instance : DecidableEq L.Instr := inferInstanceAs (DecidableEq Instr)

def shared : BitVec 32 → Option Instr := fun p =>
  if p = 0x1000 then some (.addImm 1 0 1 false false 4)
  else if p = 0x1004 then some (.addImm 2 1 2 false false 4)
  else if p = 0x1008 then some (.b 0xff4 4)
  else none

def codeL : BitVec 32 → Option Instr := fun p =>
  if p = 0x1010 then some (.movImm 3 7 false false none 4) else shared p
def codeR : BitVec 32 → Option Instr := fun p =>
  if p = 0x1010 then some (.movImm 4 9 false false none 4) else shared p

/-- The shared code and the dead code; 0x100c (the fall-through of `b` when an IT block
    skips it) is outside. -/
def dom : BitVec 32 → Bool := fun p =>
  decide ((0x1000 ≤ p.toNat ∧ p.toNat < 0x100c) ∨ (0x1010 ≤ p.toNat ∧ p.toNat < 0x1014))

/-- The registers `l` and the lowering's scratch register (`none`, 0 between instructions: every
    lowered instruction clears it), which the IT decision writes and the next guard reads. -/
def regsOf (l : List Nat) : Lower.Reg → Bool
  | some r => l.contains r.val
  | none => true
def allFlags : FlagBit → Bool := fun _ => true

def agr : BitVec 32 → Ab Lower.Reg := fun p =>
  if p = 0x1000 then (regsOf [0, 1, 2], allFlags)
  else if p = 0x1004 then (regsOf [1, 2], allFlags)
  else if p = 0x1008 then (regsOf [2], allFlags)
  else (regsOf [2], allFlags)

def C : Ctx.Cert L :=
  { cov := fun q => [0x1000, 0x1004, 0x1008].contains q, agr := agr, entry := fun _ => false,
    domL := dom, domR := dom }

def regs : List Lower.Reg := none :: (List.finRange 16).map some

theorem regs_all : ∀ r, r ∈ regs := by
  intro r
  cases r with
  | none => exact List.mem_cons_self
  | some r => exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨r, List.mem_finRange r, rfl⟩)

theorem ctx_ok : Ctx.ctxOk C [0x1000, 0x1004, 0x1008] codeL codeR regs = true := by decide +kernel

/-- **The shared Thumb code as a `RelSim`** (no zone, no left invariant, no regions). -/
theorem sim {P : Perm 32} {live : Lower.Aux → Bool} :
    RelSim (Ctx.step L codeL P) (Ctx.step L codeR P) (Ctx.inX (L := L) dom live)
      (Ctx.inX (L := L) dom live) (Ctx.Inv C (fun _ => True) (fun _ => False))
      (Ctx.Inv C (fun _ => True) (fun _ => False)) :=
  Ctx.relSim C (Ctx.rowsOk_of_ctxOk C ctx_ok fun q h => by simpa [C] using h) regs_all
    (fun _ _ _ _ _ _ _ e _ => by cases e <;> simp [MissesRd])
    (fun _ _ _ _ _ => trivial)
    (fun _ _ _ _ hent _ => by simp [C] at hent)

/-! Negatives -/

def codeR' : BitVec 32 → Option Instr := fun p =>
  if p = 0x1004 then some (.addImm 2 1 3 false false 4) else codeR p
example : Ctx.ctxOk C [0x1000, 0x1004, 0x1008] codeL codeR' regs = false := by decide +kernel

example : Ctx.ctxOk ({ C with agr := fun p => if p = 0x1000 then (regsOf [1, 2], allFlags) else agr p } : Ctx.Cert L)
    [0x1000, 0x1004, 0x1008] codeL codeR regs = false := by decide +kernel

example : Ctx.ctxOk ({ C with agr := fun p => if p = 0x2000 then (regsOf [1, 2], allFlags) else agr p } : Ctx.Cert L)
    [0x1000, 0x1004, 0x1008] codeL codeR regs = false := by decide +kernel

end RelTests.ReplaceCtxThumb
