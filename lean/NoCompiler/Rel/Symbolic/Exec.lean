import NoCompiler.Rel.Symbolic.NormSound

/-
Symbolic execution of one side: an instruction transforms a symbolic state (`Side`), whose
registers and memory are terms; a conditional branch whose condition the path does not decide
forks. The RV64 step is `Rel/Lowered.lean`; `Rel.Gen.explore` runs one side from a segment start
until it returns or reaches a cut point, collecting every path.
-/
namespace NoCompiler.Rel

/-- One side's symbolic state. -/
structure Side where
  /-- `some p`: about to execute at `p`; `none`: returned to the entry `ra`. -/
  pc : Option Word
  regs : Nat → Tm
  mem : Tm

namespace Side
def get (σ : Side) (r : Reg) : Tm := if r.val = 0 then .lit 0 else σ.regs r.val
def set (σ : Side) (r : Reg) (t : Tm) : Side :=
  if r.val = 0 then σ else { σ with regs := fun x => if x = r.val then t else σ.regs x }
end Side

/-- Known conditions: an atom and its value. -/
abbrev Path := List (Tm × Bool)

/-- A condition as an atom and a polarity. -/
def litOf : Tm → Tm × Bool
  | .bnot c => let p := litOf c; (p.1, !p.2)
  | c => (c, true)

/-- What the path says about a (normalised) condition, syntactically. -/
def Path.lookup (P : Path) (c : Tm) : Option Bool :=
  match c with
  | .blit b => some b
  | c =>
    let p := litOf c
    match P.find? (fun q => q.1 == p.1) with
    | some q => some (q.2 == p.2)
    | none => none

/-- The outcome of one symbolic step. -/
inductive Res where
  | next (σ : Side)
  /-- A conditional branch: `t` when the condition holds, `f` otherwise. -/
  | fork (c : Tm) (t f : Side)
  /-- The machine has no step here. -/
  | dead
  /-- Not supported (indirect jumps, system calls). -/
  | stuck

def iopR : IOp → ROp
  | .addi => .add | .slti => .slt | .sltiu => .sltu | .xori => .xor | .ori => .or | .andi => .and

/-- A visit counter after visiting `p` for the `m`-th time (`Rel.Gen.explore`). -/
def bump (cnt : List (Word × Nat)) (p : Word) (m : Nat) : List (Word × Nat) := (p, m) :: cnt

/-! ## Memory comparison -/

/-- The stores of a memory term: address and width. -/
def stores : Tm → List (Tm × Nat)
  | .st w m a _ => (a, w) :: stores m
  | _ => []

/-- The memory below the stores. -/
def base : Tm → Tm
  | .st _ m _ _ => base m
  | t => t

/-- Byte `i` of a store's footprint. -/
def byteAt (M a : Tm) (i : Nat) : Tm := nf (.ld .lbu M (nf (.rop .add a (.lit (BitVec.ofNat 64 i)))))

/-- The `w` bytes at `a` lie in the `z` bytes below the entry `sp` (`var 2`). -/
def inZone (z : Nat) (a : Tm) (w : Nat) : Bool :=
  match ((lin a).sub (lin (.var 2))).const? with
  | some k => decide (w ≤ (-k).toNat ∧ (-k).toNat ≤ z ∧ z < 2 ^ 64)
  | none => false

/-- The two memories agree on every byte (outside the zone below the entry `sp`, if given):
    same memory below the stores, and every stored byte reads back the same on both sides. -/
def memEq (eq : Tm → Tm → Bool) (z : Option Nat) (ML MR : Tm) : Bool :=
  ML == MR ||
    (base ML == base MR &&
      (stores ML ++ stores MR).all fun p =>
        (match z with | some z => inZone z p.1 p.2 | none => false) ||
          (List.range p.2).all fun i => eq (byteAt ML p.1 i) (byteAt MR p.1 i))

end NoCompiler.Rel
