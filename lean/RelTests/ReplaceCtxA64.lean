import NoCompiler.Rel.Replacement.Context
import NoCompiler.ISA.AArch64.Lower

/-!
The shared context checker (`Rel/ReplaceCtx`) on AArch64 through `A64.Lower.isa`, the same
check and soundness theorem as on Thumb-2 (`RelTests/ReplaceCtxThumb`) and RV64
(`Rel/ReplaceCtxRV64`); nothing here is AArch64-specific but the instructions.

1. Two programs share `add x1, x0, #1; add x2, x1, #2; b 0x2000` at 0x1000 and differ in dead code
   at 0x1010. The table (`x0`–`x2` agreeing at entry, `x2` at the exit) is checked by `decide`;
   `Ctx.relSim` gives the `RelSim` with no hand-written run proof. The ISA-local state of
   AArch64's view (vector registers, FPSR, memory permissions, environment) always agrees.
2. Known values (`Cert.kv`): a shared `bl` to a region entry; the table states the return address
   in `lr` at the entry, which the row of the `bl` proves (`kvList` over the lowered `bl`).

Negatives: the programs differ at a covered pc; the entry does not make `x0` agree; the exit claims
`x1`, which the shared code does not establish; a dynamic jump (`ret`) not declared; a known `lr`
the `bl` does not establish; a known value after an instruction that overwrites it.
-/
namespace RelTests.ReplaceCtxA64
open NoCompiler NoCompiler.Shared NoCompiler.Core NoCompiler.Rel.Replace
open NoCompiler.A64.Lower (Slot)

abbrev L : IsaLowering 64 := A64.Lower.isa

instance : DecidableEq L.Instr := inferInstanceAs (DecidableEq Arm64.Instr)

def x (i : Nat) : Arm64.Reg := .gpr (BitVec.ofNat 5 i)

def shared : BitVec 64 → Option Arm64.Instr := fun p =>
  if p = 0x1000 then some (.addSubImm .W64 .ADD (x 1) (x 0) 1 false)
  else if p = 0x1004 then some (.addSubImm .W64 .ADD (x 2) (x 1) 2 false)
  else if p = 0x1008 then some (.b 0xff8)
  else none

def codeL : BitVec 64 → Option Arm64.Instr := fun p =>
  if p = 0x1010 then some (.moveWide .W64 .MOVZ (x 3) 7 0) else shared p
def codeR : BitVec 64 → Option Arm64.Instr := fun p =>
  if p = 0x1010 then some (.moveWide .W64 .MOVZ (x 4) 9 0) else shared p

/-- The shared code and the dead code. -/
def dom : BitVec 64 → Bool := fun p =>
  decide ((0x1000 ≤ p.toNat ∧ p.toNat < 0x100c) ∨ (0x1010 ≤ p.toNat ∧ p.toNat < 0x1014))

/-- The general registers `l` and the lowering's other slots (`sp` and the temporaries, which are
    0 between instructions). -/
def regsOf (l : List Nat) : Slot → Bool
  | .gpr i => l.contains i.toNat
  | _ => true
def allFlags : FlagBit → Bool := fun _ => true

def agr : BitVec 64 → Ab Slot := fun p =>
  if p = 0x1000 then (regsOf [0, 1, 2], allFlags)
  else if p = 0x1004 then (regsOf [1, 2], allFlags)
  else if p = 0x1008 then (regsOf [2], allFlags)
  else (regsOf [2], allFlags)

def C : Ctx.Cert L :=
  { cov := fun q => [0x1000, 0x1004, 0x1008].contains q, agr := agr, entry := fun _ => false,
    domL := dom, domR := dom }

def regs : List Slot :=
  (List.range 32).map (fun i => Slot.gpr (BitVec.ofNat 5 i)) ++
    [.sp, .scratch, .pairSecond, .addressTemp]

theorem regs_all : ∀ r, r ∈ regs := by
  intro r
  cases r with
  | gpr i =>
    exact List.mem_append_left _ (List.mem_map.mpr ⟨i.toNat, List.mem_range.mpr i.isLt, by simp⟩)
  | _ => simp [regs]

theorem ctx_ok : Ctx.ctxOk C [0x1000, 0x1004, 0x1008] codeL codeR regs = true := by decide +kernel

/-- **The shared AArch64 code as a `RelSim`** (no zone, no left invariant, no regions). -/
theorem sim {P : Perm 64} {live : Arm64.State → Bool} :
    RelSim (Ctx.step L codeL P) (Ctx.step L codeR P) (Ctx.inX (L := L) dom live)
      (Ctx.inX (L := L) dom live) (Ctx.Inv C live (fun _ => True) (fun _ => False))
      (Ctx.Inv C live (fun _ => True) (fun _ => False)) :=
  Ctx.relSim C (Ctx.rowsOk_of_ctxOk C ctx_ok fun q h => by simpa [C] using h) regs_all
    (fun _ _ _ _ _ _ _ e _ => by cases e <;> simp [MissesRd])
    (fun _ _ _ _ _ => trivial)
    (fun _ _ _ _ h _ => by simp [C] at h) (fun _ _ _ _ h _ => by simp [C] at h)
    (fun _ _ _ _ hent _ => by simp [C] at hent)

#print axioms sim

/-! Negatives of the first table -/

/-- The candidate's second instruction adds 3. -/
example : Ctx.ctxOk C [0x1000, 0x1004, 0x1008] codeL
    (fun p => if p = 0x1004 then some (.addSubImm .W64 .ADD (x 2) (x 1) 3 false) else codeR p)
    regs = false := by decide +kernel

/-- `x0` not agreeing at the entry (the first instruction reads it). -/
example : Ctx.ctxOk ({ C with agr := fun p => if p = 0x1000 then (regsOf [1, 2], allFlags) else agr p } :
    Ctx.Cert L) [0x1000, 0x1004, 0x1008] codeL codeR regs = false := by decide +kernel

/-- The exit claims `x1` agreeing, which `add x1, x0, #1` does not make agree after 0x1004 drops it. -/
example : Ctx.ctxOk ({ C with agr := fun p => if p = 0x2000 then (regsOf [1, 2], allFlags) else agr p } :
    Ctx.Cert L) [0x1000, 0x1004, 0x1008] codeL codeR regs = false := by decide +kernel

/-- A dynamic jump (`ret x30` in place of `b`) not declared as a return. -/
example : Ctx.ctxOk C [0x1000, 0x1004, 0x1008]
    (fun p => if p = 0x1008 then some (.ret (x 30)) else codeL p)
    (fun p => if p = 0x1008 then some (.ret (x 30)) else codeR p) regs = false := by decide +kernel

/-! ## Known values: the return address of a call -/

/-- `bl 0x2000` at 0x1000, then `add x2, x1, #2`, `b 0x3000` (out); the region at 0x2000
    differs (`add` vs `add` shifted). -/
def callL : BitVec 64 → Option Arm64.Instr := fun p =>
  if p = 0x1000 then some (.bl 0x1000)
  else if p = 0x1004 then some (.addSubImm .W64 .ADD (x 2) (x 1) 2 false)
  else if p = 0x1008 then some (.b 0x1ff8)
  else if p = 0x2000 then some (.addSubImm .W64 .ADD (x 1) (x 0) 1 false)
  else none
def callR : BitVec 64 → Option Arm64.Instr := fun p =>
  if p = 0x2000 then some (.addSubImm .W64 .ADD (x 1) (x 0) 1 true) else callL p

def domCall : BitVec 64 → Bool := fun p =>
  decide ((0x1000 ≤ p.toNat ∧ p.toNat < 0x100c) ∨ (0x2000 ≤ p.toNat ∧ p.toNat < 0x2004))

def allRegs : Ab Slot := (fun _ => true, allFlags)

/-- The table: every register agrees; at the region entry 0x2000 the left `lr` (`x30`) is the
    return point 0x1004. -/
def K : Ctx.Cert L :=
  { cov := fun q => [0x1000, 0x1004, 0x1008].contains q, agr := fun _ => allRegs,
    entry := fun q => q == 0x2000, domL := domCall, domR := domCall,
    kv := fun q => if q = 0x2000 then [(.gpr 30, 0x1004)] else [] }

theorem kv_ok : Ctx.ctxOk K [0x1000, 0x1004, 0x1008] callL callR regs = true := by decide +kernel

/-- A return address the `bl` does not establish. -/
example : Ctx.ctxOk ({ K with kv := fun q => if q = 0x2000 then [(.gpr 30, 0x1008)] else [] } :
    Ctx.Cert L) [0x1000, 0x1004, 0x1008] callL callR regs = false := by decide +kernel

/-- A known value the code does not establish: `x1 = 7` at 0x1004, after `add x1, x0, #1` (the
    write makes the old value of `x1` unknown). -/
example : Ctx.ctxOk ({ C with kv := fun q => if q = 0x1004 then [(.gpr 1, 7)] else [] } :
    Ctx.Cert L) [0x1000, 0x1004, 0x1008] codeL codeR regs = false := by decide +kernel

end RelTests.ReplaceCtxA64
