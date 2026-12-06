import NoCompiler.Rel.Spec.Equiv

/-
Symbolic values for the relational checker: one term language for words, conditions and
memories, evaluated under a valuation of its variables.

Words are the machine's operations on terms (`rop`, `rwop`, …), so a symbolic step builds
exactly the operation the instruction performs; the normaliser (Rel/Norm.lean) then rewrites
terms to a canonical form that preserves their value.
-/
namespace NoCompiler.Rel

abbrev Mem := Word → Byte

inductive Tm where
  /-- A word variable: `var r` for `r < 32` is register `r` at the function's entry; the others
      are bound at cut points. -/
  | var (i : Nat)
  /-- A register's unknown value at the start of a segment (`side`: false left, true right). -/
  | hv (side : Bool) (r : Nat)
  | lit (w : Word)
  | rop (op : ROp) (a b : Tm)
  | rwop (op : RWOp) (a b : Tm)
  | uop (op : UOp) (a : Tm)
  | sh (op : ShOp) (a : Tm) (n : Nat)
  | shw (op : ShWOp) (a : Tm) (n : Nat)
  /-- A load from memory `m` at address `a`. -/
  | ld (op : LdOp) (m a : Tm)
  /-- An uninterpreted function `k` of three words (the environment interprets it: AArch64's
      floating-point operations, `A64/Rel/SoundFp.lean`). Equal arguments give equal results. -/
  | uf (k : Nat) (a b c : Tm)
  /-- `1` if the condition holds, else `0`. -/
  | b2w (c : Tm)
  -- conditions
  | blit (b : Bool)
  | br (op : BrOp) (a b : Tm)
  | bnot (c : Tm)
  /-- `a` if the condition holds, else `b` (any sort). -/
  | ite (c a b : Tm)
  -- memories
  /-- A memory variable: `mvar 0` is the entry memory. -/
  | mvar (j : Nat)
  /-- Memory `m` with the low `w` bytes of `v` stored at `a`. -/
  | st (w : Nat) (m a v : Tm)
  deriving DecidableEq, Repr, Inhabited

/-- The values of the three sorts. -/
inductive V where
  | w (x : Word)
  | b (x : Bool)
  | m (x : Mem)

namespace V
def W : V → Word | .w x => x | _ => 0
def B : V → Bool | .b x => x | _ => false
def M : V → Mem | .m x => x | _ => fun _ => 0
@[simp] theorem W_w (x : Word) : (V.w x).W = x := rfl
@[simp] theorem B_b (x : Bool) : (V.b x).B = x := rfl
@[simp] theorem M_m (x : Mem) : (V.m x).M = x := rfl
end V

/-- A valuation: word variables, the registers of the segment's start, memory variables. -/
structure Env where
  w : Nat → Word
  h : Bool → Nat → Word
  m : Nat → Mem
  /-- The interpretation of the uninterpreted functions (`Tm.uf`). -/
  u : Nat → Word → Word → Word → Word

namespace Tm

def eval (ρ : Env) : Tm → V
  | var i => .w (ρ.w i)
  | hv s r => .w (ρ.h s r)
  | lit x => .w x
  | rop op a b => .w (evalR op (eval ρ a).W (eval ρ b).W)
  | rwop op a b => .w (evalRW op (eval ρ a).W (eval ρ b).W)
  | uop op a => .w (evalU op (eval ρ a).W)
  | sh op a n => .w (evalSh op (eval ρ a).W n)
  | shw op a n => .w (evalShW op (eval ρ a).W n)
  | ld op m a => .w (loadVal op (eval ρ m).M (eval ρ a).W)
  | uf k a b c => .w (ρ.u k (eval ρ a).W (eval ρ b).W (eval ρ c).W)
  | b2w c => .w (bool64 (eval ρ c).B)
  | blit b => .b b
  | br op a b => .b (evalBr op (eval ρ a).W (eval ρ b).W)
  | bnot c => .b (!(eval ρ c).B)
  | ite c a b => if (eval ρ c).B then eval ρ a else eval ρ b
  | mvar j => .m (ρ.m j)
  | st w m a v => .m (writeLE (eval ρ m).M (eval ρ a).W (eval ρ v).W.toNat w)

def W (ρ : Env) (t : Tm) : Word := (t.eval ρ).W
def B (ρ : Env) (t : Tm) : Bool := (t.eval ρ).B
def M (ρ : Env) (t : Tm) : Mem := (t.eval ρ).M
@[simp] theorem eval_W (ρ : Env) (t : Tm) : (t.eval ρ).W = t.W ρ := rfl
@[simp] theorem eval_B (ρ : Env) (t : Tm) : (t.eval ρ).B = t.B ρ := rfl
@[simp] theorem eval_M (ρ : Env) (t : Tm) : (t.eval ρ).M = t.M ρ := rfl

/-- Syntactic sorts. -/
def isW : Tm → Bool
  | var _ | hv _ _ | lit _ | rop .. | rwop .. | uop .. | sh .. | shw .. | ld .. | uf .. | b2w _ => true
  | _ => false
def isB : Tm → Bool
  | blit _ | br .. | bnot _ => true
  | _ => false
def isM : Tm → Bool
  | mvar _ | st .. => true
  | _ => false

theorem eval_of_isW {t : Tm} (h : t.isW = true) (ρ : Env) : t.eval ρ = .w (t.W ρ) := by
  cases t <;> simp [isW] at h <;> rfl
theorem eval_of_isB {t : Tm} (h : t.isB = true) (ρ : Env) : t.eval ρ = .b (t.B ρ) := by
  cases t <;> simp [isB] at h <;> rfl
theorem eval_of_isM {t : Tm} (h : t.isM = true) (ρ : Env) : t.eval ρ = .m (t.M ρ) := by
  cases t <;> simp [isM] at h <;> rfl

/-- `true`, as a term. -/
abbrev tt : Tm := blit true

/-- A total order on terms, only used to sort sums and the operands of commutative
    operations (canonical forms); nothing depends on it for soundness. -/
def tag : Tm → Nat
  | var _ => 0 | hv .. => 1 | lit _ => 2 | rop .. => 3 | rwop .. => 4 | uop .. => 5
  | sh .. => 6 | shw .. => 7 | ld .. => 8 | b2w _ => 9 | blit _ => 10 | br .. => 11
  | bnot _ => 12 | mvar _ => 13 | st .. => 14 | ite .. => 15 | uf .. => 16


def cmp : Tm → Tm → Ordering
  | var i, var j => compare i j
  | hv s r, hv s' r' => (compare s s').then (compare r r')
  | lit x, lit y => compare x.toNat y.toNat
  | rop o a b, rop o' a' b' => (compare (ROp.ctorIdx o) (ROp.ctorIdx o')).then ((cmp a a').then (cmp b b'))
  | rwop o a b, rwop o' a' b' => (compare (RWOp.ctorIdx o) (RWOp.ctorIdx o')).then ((cmp a a').then (cmp b b'))
  | uop o a, uop o' a' => (compare (UOp.ctorIdx o) (UOp.ctorIdx o')).then (cmp a a')
  | sh o a n, sh o' a' n' => (compare (ShOp.ctorIdx o) (ShOp.ctorIdx o')).then ((compare n n').then (cmp a a'))
  | shw o a n, shw o' a' n' => (compare (ShWOp.ctorIdx o) (ShWOp.ctorIdx o')).then ((compare n n').then (cmp a a'))
  | ld o m a, ld o' m' a' => (compare (LdOp.ctorIdx o) (LdOp.ctorIdx o')).then ((cmp a a').then (cmp m m'))
  | uf k a b c, uf k' a' b' c' => (compare k k').then ((cmp a a').then ((cmp b b').then (cmp c c')))
  | b2w c, b2w c' => cmp c c'
  | blit b, blit b' => compare b b'
  | br o a b, br o' a' b' => (compare (BrOp.ctorIdx o) (BrOp.ctorIdx o')).then ((cmp a a').then (cmp b b'))
  | bnot c, bnot c' => cmp c c'
  | ite c a b, ite c' a' b' => (cmp c c').then ((cmp a a').then (cmp b b'))
  | mvar j, mvar j' => compare j j'
  | st w m a v, st w' m' a' v' => (compare w w').then ((cmp a a').then ((cmp v v').then (cmp m m')))
  | a, b => compare a.tag b.tag

end Tm

end NoCompiler.Rel
