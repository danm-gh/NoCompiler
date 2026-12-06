import NoCompiler.Generic.Transfer
import NoCompiler.Shared.BV

namespace NoCompiler.Generic.Affine

open Shared Typed

/-- Translate affine micro-operation operands to the integer constraint language.
    A resulting expression denotes a word modulo the address width. -/
def eval {w : Nat} {R : Type} (literal : BitVec w → IExpr)
    (reg : R → Option IExpr) (pc : IExpr) : VExp w R → Option IExpr
  | .lit x => some (literal x)
  | .reg r => reg r
  | .pc => some pc
  | .not a => (eval literal reg pc a).map fun x => (.lit (-1) : IExpr).sub x
  | .bin .add a b => do
      let x ← eval literal reg pc a
      let y ← eval literal reg pc b
      some (x.add y)
  | .bin .sub a b => do
      let x ← eval literal reg pc a
      let y ← eval literal reg pc b
      some (x.sub y)
  | .bin .shl a (.lit shift) =>
    (eval literal reg pc a).map fun x => x.smul (Int.ofNat (2 ^ shift.toNat))
  | _ => none

theorem eval_sound {w : Nat} {R A : Type} {s : MState w R A} {ι : Val}
    {literal : BitVec w → IExpr} {reg : R → Option IExpr} {pc : IExpr}
    (hl : ∀ x, HasIntW w ι x (literal x))
    (hr : ∀ r x, reg r = some x → HasIntW w ι (s.reg r) x) (hp : HasIntW w ι s.pc pc)
    {e : VExp w R} {v : IExpr} (h : eval literal reg pc e = some v) : HasIntW w ι (e.eval s) v := by
  induction e generalizing v
  case lit x =>
    have hv : literal x = v := Option.some.inj h
    exact hv ▸ hl x
  case reg r => exact hr r v h
  case pc =>
    have hv : pc = v := Option.some.inj h
    exact hv ▸ hp
  case not a ih =>
    cases ha : eval literal reg pc a <;> simp [eval, ha] at h
    subst v
    exact (ih ha).bitnot
  case bin op a b ia ib =>
    cases op
    case add =>
      cases ha : eval literal reg pc a <;> cases hb : eval literal reg pc b <;> simp [eval, ha, hb] at h
      subst v
      exact (ia ha).add (ib hb)
    case sub =>
      cases ha : eval literal reg pc a <;> cases hb : eval literal reg pc b <;> simp [eval, ha, hb] at h
      subst v
      exact (ia ha).sub (ib hb)
    case shl =>
      cases b <;> simp [eval] at h
      case lit shift =>
        cases ha : eval literal reg pc a <;> simp [ha] at h
        subst v
        simpa [VExp.eval, BinOp.eval, Int.natCast_pow] using (ia ha).shl shift.toNat
    all_goals simp [eval] at h
  all_goals simp [eval] at h

/-- Interpret encoded displacements as signed integers before applying capability bounds. -/
theorem signedLiteral_sound {w : Nat} {ι : Val} (x : BitVec w) :
    HasIntW w ι x (.lit x.toInt) := by
  have h : HasIntW w ι (BitVec.ofInt w x.toInt) (.lit x.toInt) := HasIntW.ofInt x.toInt
  simpa only [BitVec.ofInt_toInt] using h

/-- Prefer a known concrete value, then preserve the symbolic affine expression. -/
def evalKnown {w : Nat} {R : Type} (literal : BitVec w → IExpr)
    (reg : R → Option IExpr) (known : R → Option (BitVec w)) (pc : BitVec w)
    (e : VExp w R) : Option IExpr :=
  (Known.eval known pc (fun _ => none) e).map (fun v => .lit v.toNat) <|>
    eval literal reg (.lit pc.toNat) e

theorem evalKnown_sound {w : Nat} {R A : Type} {s : MState w R A} {ι : Val}
    {literal : BitVec w → IExpr} {reg : R → Option IExpr} {known : R → Option (BitVec w)}
    {pc : BitVec w} (hl : ∀ v, HasIntW w ι v (literal v))
    (hr : ∀ r x, reg r = some x → HasIntW w ι (s.reg r) x)
    (hk : ∀ r v, known r = some v → s.reg r = v) (hp : s.pc = pc)
    {e : VExp w R} {v : IExpr} (h : evalKnown literal reg known pc e = some v) :
    HasIntW w ι (e.eval s) v := by
  have unsigned (v : BitVec w) : HasIntW w ι v (.lit v.toNat) := by
    simpa only [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq] using
      (HasIntW.ofInt (n := w) (ι := ι) (v.toNat : Int))
  unfold evalKnown at h
  cases computed : Known.eval known pc (fun _ => none) e with
  | none =>
    rw [computed] at h
    exact eval_sound hl hr (hp.symm ▸ unsigned pc) h
  | some word =>
    rw [computed] at h
    change some (.lit (word.toNat : Int)) = some v at h
    cases h
    rw [Known.eval_sound hk hp (by simp) computed]
    exact unsigned word

end NoCompiler.Generic.Affine
