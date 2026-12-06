import NoCompiler.Rel.Lowered
import NoCompiler.Rel.Check

/-!
The RV64 symbolic step read off the lowering (`Rel.Lowered.stepL`) gives the same result as the
hand-written `symStep` (with `refineLoad`, default load simplifier) on every instruction class,
`x0` operands and destinations, constant and misaligned jump targets, returns and branches.
-/
open NoCompiler NoCompiler.Rel

namespace RelTests.RV64Lowered
def ldD : LdOp → Tm → Tm → Tm := fun op m a => nf (.ld op m a)
/-- The entry side, with `t0`/`t1` (x5, x6) constants in the second variant (constant folding). -/
def σ0 (p : Word) : Side := { pc := some p, regs := fun r => .var r, mem := .mvar 0 }
def σ1 (p : Word) : Side :=
  { pc := some p, regs := fun r => if r = 5 then .lit 0x1003 else if r = 6 then .lit 8 else .var r,
    mem := .mvar 0 }
def sideEq (a b : Side) : Bool :=
  a.pc == b.pc && a.mem == b.mem && (List.range 34).all fun r => a.regs r == b.regs r
def resEq : Res → Res → Bool
  | .next a, .next b => sideEq a b
  | .fork c a a', .fork d b b' => c == d && sideEq a b && sideEq a' b'
  | .dead, .dead => true
  | .stuck, .stuck => true
  | _, _ => false
/-- 0: next to a pc, 1: returned, 2: fork, 3: dead, 4: stuck. -/
def kind : Res → Nat
  | .next a => if a.pc.isSome then 0 else 1
  | .fork .. => 2
  | .dead => 3
  | .stuck => 4
def K0 : Cfg := { c := ⟨0, #[]⟩, D := [], cuts := [], dec := fun _ _ => none }
def old (σ : Side) (p : Word) (i : Instr) : Res :=
  match symStep p i σ with
  | .next σ' => .next (refineLoad K0 [] i σ σ')
  | r => r
def new (σ : Side) (p : Word) (i : Instr) : Res := Lowered.stepL ldD p i σ

def r (n : Nat) : Reg := BitVec.ofNat 5 n |>.toFin

def instrs : List Instr :=
  [.lui (r 5) 0x12345, .lui (r 0) 1, .auipc (r 6) 0xfffff, .auipc (r 6) 1,
   .jal (r 1) 16, .jal (r 0) 0x1ffffc, .jal (r 1) 2, .jalr (r 0) (r 1) 0, .jalr (r 1) (r 1) 0,
   .jalr (r 0) (r 0) 8, .jalr (r 1) (r 0) 9, .jalr (r 0) (r 0) 6, .jalr (r 0) (r 5) 0, .jalr (r 0) (r 1) 4,
   .ecall, .unimp] ++
  ([BrOp.beq, .bne, .blt, .bge, .bltu, .bgeu].flatMap fun op =>
    [.branch op (r 5) (r 6) 8, .branch op (r 0) (r 6) 8, .branch op (r 5) (r 0) (-8), .branch op (r 5) (r 6) 2]) ++
  ([LdOp.lb, .lh, .lw, .ld, .lbu, .lhu, .lwu].flatMap fun op =>
    [.load op (r 10) (r 2) 8, .load op (r 0) (r 2) 8, .load op (r 10) (r 0) 16]) ++
  ([StOp.sb, .sh, .sw, .sd].flatMap fun op => [.store op (r 2) (r 10) (-16), .store op (r 0) (r 0) 4]) ++
  ([IOp.addi, .slti, .sltiu, .xori, .ori, .andi].flatMap fun op =>
    [.iop op (r 10) (r 11) 5, .iop op (r 10) (r 0) (-1), .iop op (r 0) (r 1) 3]) ++
  [.addiw (r 10) (r 11) 7, .addiw (r 10) (r 0) 7] ++
  ([ShOp.slli, .srli, .srai, .rori, .slliuw].flatMap fun op =>
    [.shift op (r 10) (r 11) 3, .shift op (r 10) (r 0) 63, .shift op (r 10) (r 11) 0]) ++
  ([ShWOp.slliw, .srliw, .sraiw, .roriw].map fun op => .shiftw op (r 10) (r 11) 3) ++
  ([ROp.add, .sub, .sll, .slt, .sltu, .xor, .srl, .sra, .or, .and, .mul, .mulh, .mulhsu, .mulhu,
    .div, .divu, .rem, .remu, .sh1add, .sh2add, .sh3add, .andn, .orn, .xnor, .max, .maxu, .min,
    .minu, .rol, .ror].flatMap fun op =>
    [.rop op (r 10) (r 11) (r 12), .rop op (r 10) (r 0) (r 12), .rop op (r 10) (r 11) (r 0), .rop op (r 0) (r 1) (r 2)]) ++
  ([RWOp.addw, .subw, .sllw, .srlw, .sraw, .mulw, .divw, .divuw, .remw, .remuw, .adduw, .sh1adduw,
    .sh2adduw, .sh3adduw, .rolw, .rorw].map fun op => .rwop op (r 10) (r 11) (r 12)) ++
  ([UOp.clz, .ctz, .cpop, .clzw, .ctzw, .cpopw, .sextb, .sexth, .zexth, .rev8, .orcb].map fun op =>
    .uop op (r 10) (r 11))

theorem parity : (instrs.all fun i => resEq (old (σ0 0x10000) 0x10000 i) (new (σ0 0x10000) 0x10000 i)) = true := by
  decide +kernel

theorem parity_const :
    (instrs.all fun i => resEq (old (σ1 0x10000) 0x10000 i) (new (σ1 0x10000) 0x10000 i)) = true := by
  decide +kernel

/-- Instructions the two steps treat as unsupported or as having no successor. -/
theorem shapes :
    [kind (new (σ0 0) 0 .ecall), kind (new (σ0 0) 0 .unimp),
      kind (new (σ0 0) 0 (.jalr (r 0) (r 5) 0)), kind (new (σ0 0) 0 (.jalr (r 0) (r 1) 0)),
      kind (new (σ0 0) 0 (.branch .beq (r 5) (r 6) 8)), kind (new (σ0 0) 0 (.jal (r 0) 2))] =
      [4, 3, 4, 1, 2, 3] := by decide +kernel

end RelTests.RV64Lowered
