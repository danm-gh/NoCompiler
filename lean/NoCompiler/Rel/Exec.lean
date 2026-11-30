import NoCompiler.Rel.NormSound

/-
Symbolic execution of one side: an instruction transforms a symbolic state (`Side`), whose
registers and memory are terms; a conditional branch whose condition the path does not decide
forks. `explore` runs one side from a segment start until it returns or reaches a cut point,
collecting every path.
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

/-- `jalr` to the (normalised) target `T`: a constant, or the entry `ra` (a return). -/
def jalrRes (pc : Word) (rd : Reg) (σ : Side) (T : Tm) : Res :=
  match T with
  | .lit t =>
    if aligned (t &&& ~~~1) 4 then .next { σ.set rd (.lit (pc + 4)) with pc := some (t &&& ~~~1) }
    else .dead
  | .var i => if i = 1 then .next { σ.set rd (.lit (pc + 4)) with pc := none } else .stuck
  | _ => .stuck

/-- One instruction at `pc`. -/
def symStep (pc : Word) (i : Instr) (σ : Side) : Res :=
  let nx := pc + 4
  let go := fun (σ' : Side) => Res.next { σ' with pc := some nx }
  match i with
  | .lui rd imm => go (σ.set rd (.lit ((imm.setWidth 32 <<< 12).signExtend 64)))
  | .auipc rd imm => go (σ.set rd (.lit (pc + (imm.setWidth 32 <<< 12).signExtend 64)))
  | .jal rd off =>
    let t := pc + off.signExtend 64
    if aligned t 4 then .next { σ.set rd (.lit nx) with pc := some t } else .dead
  | .jalr rd rs1 off => jalrRes pc rd σ (nf (.rop .add (σ.get rs1) (.lit (off.signExtend 64))))
  | .branch op rs1 rs2 off =>
    let t := pc + off.signExtend 64
    if aligned t 4 then
      .fork (nf (.br op (σ.get rs1) (σ.get rs2))) { σ with pc := some t } { σ with pc := some nx }
    else .stuck
  | .load op rd rs1 off =>
    go (σ.set rd (nf (.ld op σ.mem (nf (.rop .add (σ.get rs1) (.lit (off.signExtend 64)))))))
  | .store op rs1 rs2 off =>
    go { σ with mem := .st op.width σ.mem (nf (.rop .add (σ.get rs1) (.lit (off.signExtend 64))))
                              (σ.get rs2) }
  | .iop op rd rs1 imm => go (σ.set rd (nf (.rop (iopR op) (σ.get rs1) (.lit (imm.signExtend 64)))))
  | .addiw rd rs1 imm => go (σ.set rd (nf (.rwop .addw (σ.get rs1) (.lit (imm.signExtend 64)))))
  | .shift op rd rs1 sh => go (σ.set rd (nf (.sh op (σ.get rs1) sh.toNat)))
  | .shiftw op rd rs1 sh => go (σ.set rd (nf (.shw op (σ.get rs1) sh.toNat)))
  | .rop op rd rs1 rs2 => go (σ.set rd (nf (.rop op (σ.get rs1) (σ.get rs2))))
  | .rwop op rd rs1 rs2 => go (σ.set rd (nf (.rwop op (σ.get rs1) (σ.get rs2))))
  | .uop op rd rs1 => go (σ.set rd (nf (.uop op (σ.get rs1))))
  | .ecall => .stuck
  | .unimp => .dead

/-- What one side explores: its image, its code region, its cut points (pc, the visit that
    stops the segment), and a decision procedure for conditions under a path. -/
structure Cfg where
  c : Code
  D : Dom
  cuts : List (Word × Nat)
  dec : Path → Tm → Option Bool
  /-- A loaded value, simplified under the path (e.g. read through the stores the path shows it
      misses); its value must be the load's (`LdSound`). -/
  ldf : Path → LdOp → Tm → Tm → Tm := fun _ op m a => nf (.ld op m a)

def bump (cnt : List (Word × Nat)) (p : Word) (m : Nat) : List (Word × Nat) := (p, m) :: cnt

/-- After a step: stop at a return or at the visit of a cut point that ends the segment;
    otherwise continue with `k`. -/
def arrive (K : Cfg) (k : List (Word × Nat) → Side → Path → Option (List (Side × Path)))
    (cnt : List (Word × Nat)) (σ : Side) (P : Path) : Option (List (Side × Path)) :=
  match σ.pc with
  | none => some [(σ, P)]
  | some p =>
    match K.cuts.lookup p with
    | some n =>
      let m := (cnt.lookup p).getD 0 + 1
      if n ≤ m then some [(σ, P)] else k (bump cnt p m) σ P
    | none => k cnt σ P

/-- After a load: the loaded register as `K.ldf` writes it (when it holds the step's term). -/
def refineLoad (K : Cfg) (P : Path) (i : Instr) (σ σ' : Side) : Side :=
  match i with
  | .load op rd rs1 off =>
    let a := nf (.rop .add (σ.get rs1) (.lit (off.signExtend 64)))
    if σ'.get rd == nf (.ld op σ.mem a) then σ'.set rd (K.ldf P op σ.mem a) else σ'
  | _ => σ'

/-- Every path from `σ` to a return or a cut point, with the conditions it took; `none` if a
    path leaves the code region elsewhere, needs an unsupported instruction or runs out of fuel. -/
def explore (K : Cfg) : Nat → List (Word × Nat) → Side → Path → Option (List (Side × Path))
  | 0, _, _, _ => none
  | fuel + 1, cnt, σ, P =>
    match σ.pc with
    | none => some [(σ, P)]
    | some pc =>
      if K.D.mem pc then
        match K.c.instr pc with
        | none => some []
        | some i =>
          match symStep pc i σ with
          | .stuck => none
          | .dead => some []
          | .next σ' => arrive K (explore K fuel) cnt (refineLoad K P i σ σ') P
          | .fork cnd t f =>
            match K.dec P cnd with
            | some true => arrive K (explore K fuel) cnt t P
            | some false => arrive K (explore K fuel) cnt f P
            | none =>
              let l := litOf cnd
              match arrive K (explore K fuel) cnt t ((l.1, l.2) :: P),
                    arrive K (explore K fuel) cnt f ((l.1, !l.2) :: P) with
              | some a, some b => some (a ++ b)
              | _, _ => none
      else none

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
