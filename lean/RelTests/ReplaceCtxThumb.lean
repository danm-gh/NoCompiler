import NoCompiler.Rel.Replacement.Context
import NoCompiler.ISA.Armv7EM.Lower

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

instance : DecidableEq L.Instr := inferInstanceAs (DecidableEq Armv7em.Instr)

def shared : BitVec 32 → Option Armv7em.Instr := fun p =>
  if p = 0x1000 then some (.addImm 1 0 1 false false 4)
  else if p = 0x1004 then some (.addImm 2 1 2 false false 4)
  else if p = 0x1008 then some (.b 0xff4 4)
  else none

def codeL : BitVec 32 → Option Armv7em.Instr := fun p =>
  if p = 0x1010 then some (.movImm 3 7 false false none 4) else shared p
def codeR : BitVec 32 → Option Armv7em.Instr := fun p =>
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
      (Ctx.inX (L := L) dom live) (Ctx.Inv C live (fun _ => True) (fun _ => False))
      (Ctx.Inv C live (fun _ => True) (fun _ => False)) :=
  Ctx.relSim C (Ctx.rowsOk_of_ctxOk C ctx_ok fun q h => by simpa [C] using h) regs_all
    (fun _ _ _ _ _ _ _ e _ => by cases e <;> simp [MissesRd])
    (fun _ _ _ _ _ => trivial)
    (fun _ _ _ _ h _ => by simp [C] at h) (fun _ _ _ _ h _ => by simp [C] at h)
    (fun _ _ _ _ hent _ => by simp [C] at hent)

/-! A declared return: the shared code ends with `bx lr` (dynamic target). -/

def sharedRet : BitVec 32 → Option Armv7em.Instr := fun p =>
  if p = 0x1008 then some (.bx 14) else shared p

/-- The agreeing sets with `lr` (read by `bx lr`). -/
def agrRet : BitVec 32 → Ab Lower.Reg := fun p =>
  if p = 0x1000 then (regsOf [0, 1, 2, 14], allFlags)
  else if p = 0x1004 then (regsOf [1, 2, 14], allFlags)
  else if p = 0x1008 then (regsOf [2, 14], allFlags)
  else (regsOf [2], allFlags)

/-- The table with `bx lr` at 0x1008 a declared return; `r2` must agree after it. -/
def CR : Ctx.Cert L :=
  { C with agr := agrRet, ret := fun q => q == 0x1008, out := (regsOf [2], allFlags) }

theorem ctx_ok_ret : Ctx.ctxOk CR [0x1000, 0x1004, 0x1008] sharedRet sharedRet regs = true := by
  decide +kernel

/-- **The `RelSim` with a declared return.** `hret` is what a left invariant supplies: the
    return target (the caller's `lr`) is outside both programs and needs at most `out`. -/
theorem sim_ret {P : Perm 32} {live : Lower.Aux → Bool} {G : L.State → Prop}
    (hG : ∀ l l', G l → CR.cov (Ctx.pcOf L l) = true → Ctx.step L sharedRet P l l' → G l')
    (hret : ∀ l l', G l → CR.cov (Ctx.pcOf L l) = true → CR.ret (Ctx.pcOf L l) = true →
      Ctx.step L sharedRet P l l' → CR.domL (Ctx.pcOf L l') = false ∧
        CR.domR (Ctx.pcOf L l') = false ∧
        (∀ r, (CR.agr (Ctx.pcOf L l')).1 r = true → CR.out.1 r = true) ∧
        (∀ f, (CR.agr (Ctx.pcOf L l')).2 f = true → CR.out.2 f = true)) :
    RelSim (Ctx.step L sharedRet P) (Ctx.step L sharedRet P) (Ctx.inX (L := L) dom live)
      (Ctx.inX (L := L) dom live) (Ctx.Inv CR live G (fun _ => False))
      (Ctx.Inv CR live G (fun _ => False)) :=
  Ctx.relSim CR (Ctx.rowsOk_of_ctxOk CR ctx_ok_ret fun q h => by simpa [CR, C] using h) regs_all
    (fun _ _ _ _ _ _ _ e _ => by cases e <;> simp [MissesRd])
    hG hret (fun _ _ _ _ h _ => by simp [CR, C] at h)
    (fun _ _ _ _ hent _ => by simp [CR, C] at hent)

/-- Not a declared return: the dynamic target is rejected. -/
example : Ctx.ctxOk C [0x1000, 0x1004, 0x1008] sharedRet sharedRet regs = false := by decide +kernel

/-- A declared return whose `out` asks for `r1`, which the code does not make agree. -/
example : Ctx.ctxOk ({ CR with out := (regsOf [1, 2], allFlags) } : Ctx.Cert L)
    [0x1000, 0x1004, 0x1008] sharedRet sharedRet regs = false := by decide +kernel

/-! Negatives -/

def codeR' : BitVec 32 → Option Armv7em.Instr := fun p =>
  if p = 0x1004 then some (.addImm 2 1 3 false false 4) else codeR p
example : Ctx.ctxOk C [0x1000, 0x1004, 0x1008] codeL codeR' regs = false := by decide +kernel

example : Ctx.ctxOk ({ C with agr := fun p => if p = 0x1000 then (regsOf [1, 2], allFlags) else agr p } : Ctx.Cert L)
    [0x1000, 0x1004, 0x1008] codeL codeR regs = false := by decide +kernel

example : Ctx.ctxOk ({ C with agr := fun p => if p = 0x2000 then (regsOf [1, 2], allFlags) else agr p } : Ctx.Cert L)
    [0x1000, 0x1004, 0x1008] codeL codeR regs = false := by decide +kernel

end RelTests.ReplaceCtxThumb
