import NoCompiler.Rel.Exec
import NoCompiler.Typed.Lin

/-
The relational checker.

A certificate gives the observation (result registers, the stack zone), facts assumed at the
entry, and cut points: pairs of program points (one per side) with a relational invariant, the
loops' synchronisation. Between cut points the two sides run one after the other (a product
program in sequence form): the left side's paths first, then the right side's from each of
them, under the conditions the left side took. A pair of path ends must both return (then the
results and the memory outside the zone must agree), or both reach the two points of one cut
(then its invariant must hold). Loops are cut, so every segment is finite.

The invariant of a cut: register `r` of the left side holds `e` (a term over the entry
variables `var 0..31` and the cut's variables), likewise on the right, both memories are one
memory `mvar mv`, and facts hold. Each cut variable is pinned by a register written as exactly
`var v`; at the end of a segment the variable is that register's symbolic value.
-/
namespace NoCompiler.Rel

structure Cut where
  pcL : Word
  pcR : Word
  /-- The visit of each point that ends a segment (2 for a loop unrolled twice on one side). -/
  kL : Nat := 1
  kR : Nat := 1
  /-- Word variables bound at the cut (≥ 32). -/
  vars : List Nat := []
  /-- The memory both sides have at the cut. -/
  mem : Nat := 1
  /-- Optional separate memory name for the right side at this cut. -/
  memRight : Option Nat := none
  /-- Check an existing memory binding without replacing it at the cut. -/
  keepMemL : Bool := false
  keepMemR : Bool := false
  regsL : List (Reg × Tm) := []
  regsR : List (Reg × Tm) := []
  facts : List Tm := []
  /-- Stack slots of each side at the cut (address, width, value): the side's memory is the
      common memory `mvar mem` with these stored. Each side's other bytes are the common ones. -/
  slotsL : List (Tm × Nat × Tm) := []
  slotsR : List (Tm × Nat × Tm) := []
  /-- The common memory is the right side's at the end of a segment (else the left's). -/
  baseR : Bool := false
  /-- The common memory is what lies below the left side's stores (both sides keep their own
      stores as slots); overrides `baseR`. -/
  baseC : Bool := false
  /-- The left side has returned (its pc is the entry `ra`; `pcL` is not used): the right side
      finishes alone. -/
  retL : Bool := false
  /-- Facts the unary type checker guarantees whenever the left (right) side is at this cut,
      over the entry registers (`var r`, `r < 32`) and the side's registers at the cut
      (`hv false r`, `hv true r`). Assumed here, not checked (`Cert.Uni`). -/
  uniL : List Tm := []
  uniR : List Tm := []
  /-- Which sides run in the segments that start here (at least one): a product program may
      move one side while the other waits. -/
  stepL : Bool := true
  stepR : Bool := true
  /-- Values handed to the next point's variables, as terms of this point's segment (its
      variables, its start registers `hv`): a variable the next point cannot pin from a
      register or slot (the value of an earlier point, kept). -/
  carry : List (Nat × Tm) := []
  deriving Repr

structure Cert where
  /-- Result registers. -/
  outs : List Reg
  /-- Stack bytes below the entry `sp` not compared. -/
  zone : Nat
  /-- Conditions on the entry registers (`var r`) and memory (`mvar 0`). -/
  pre : List Tm := []
  /-- Right entry memory name. Zero uses the shared entry memory name. -/
  entryMemR : Nat := 0
  /-- Bytes below the entry `sp` where the right entry memory may differ from the left one
      (`rightEntryZ`: there the right side reads its own unknown words). Zero: the same memory. -/
  entryZone : Nat := 0
  cuts : List Cut := []
  fuel : Nat := 4096
  /-- Refutation certificates found beforehand (Rel/Arith.lean `RefTable`): the kernel checks
      them instead of searching. -/
  table : List (List (Tm × Bool) × List Typed.Cert) := []
  /-- Search for refutations the table does not have (off: they fail, the kernel searches
      nothing). -/
  search : Bool := true
  deriving Repr

def entrySide (e : Word) : Side := ⟨some e, fun r => .var r, .mvar 0⟩

/-- The right entry uses its declared memory slot throughout exploration. -/
def Cert.rightEntry (X : Cert) (e : Word) : Side :=
  { entrySide e with mem := .mvar X.entryMemR }

/-! ## A right entry memory that differs in a zone

`Cert.entryZone = z`: the right function starts with the left one's memory except in the `z`
bytes below the entry `sp` (dead stack of an earlier call, `Walk`'s `AgreeZ`). The right entry
memory is the shared one with each 8-byte word of the zone overwritten by its own variable
`var (zoneVar + i)`; the soundness theorem (`checkWith_soundZ`) binds these to the right
state's words. -/

/-- The first index of the zone's word variables (far above the registers and cut variables). -/
def zoneVar : Nat := 1048576

/-- The address of the `i`-th word of the `z`-byte zone below the entry `sp` (`var 2`). -/
def zoneAddr (z i : Nat) : Tm :=
  nf (.rop .add (.var 2) (.lit (BitVec.ofNat 64 (8 * i) - BitVec.ofNat 64 z)))

/-- `base` with the first `n` words of the `z`-byte zone stored from their variables. -/
def zoneMemN (z : Nat) (base : Tm) : Nat → Tm
  | 0 => base
  | n + 1 => .st 8 (zoneMemN z base n) (zoneAddr z n) (.var (zoneVar + n))

/-- The memory `base` with the whole zone unknown. -/
def zoneMem (z : Nat) (base : Tm) : Tm := zoneMemN z base (z / 8)

/-- Word variables only below `k`. -/
def Tm.varsBelow (k : Nat) : Tm → Bool
  | .var i => decide (i < k)
  | .rop _ a b => a.varsBelow k && b.varsBelow k
  | .rwop _ a b => a.varsBelow k && b.varsBelow k
  | .br _ a b => a.varsBelow k && b.varsBelow k
  | .uop _ a => a.varsBelow k
  | .sh _ a _ => a.varsBelow k
  | .shw _ a _ => a.varsBelow k
  | .b2w a => a.varsBelow k
  | .bnot a => a.varsBelow k
  | .ld _ m a => m.varsBelow k && a.varsBelow k
  | .uf _ a b c => a.varsBelow k && b.varsBelow k && c.varsBelow k
  | .ite c a b => c.varsBelow k && a.varsBelow k && b.varsBelow k
  | .st _ m a v => m.varsBelow k && a.varsBelow k && v.varsBelow k
  | _ => true

/-- The right entry of a check: `rightEntry` with the zone's words unknown. -/
def Cert.rightEntryZ (X : Cert) (e : Word) : Side :=
  { X.rightEntry e with mem := zoneMem X.entryZone (.mvar X.entryMemR) }

/-- A zone is whole words, below an unsplit entry memory, and the entry facts do not mention its
    variables. -/
def Cert.zoneOk (X : Cert) : Bool :=
  X.entryZone == 0 ||
    (X.entryMemR == 0 && X.entryZone % 8 == 0 && decide (X.entryZone < 2 ^ 64) &&
      X.pre.all (Tm.varsBelow zoneVar))

/-- A side's memory at a cut: the common memory with its slots stored. -/
def cutMem (slots : List (Tm × Nat × Tm)) (mv : Nat) : Tm :=
  slots.foldr (fun s m => .st s.2.1 m s.1 s.2.2) (.mvar mv)

def cutSide (side : Bool) (p : Option Word) (regs : List (Reg × Tm)) (slots : List (Tm × Nat × Tm))
    (mv : Nat) : Side :=
  ⟨p, fun r => match regs.find? (fun q => q.1.val == r) with
    | some q => q.2
    | none => .hv side r, cutMem slots mv⟩

/-- The load that reads back a slot of `w` bytes. -/
def ldOfWidth : Nat → LdOp
  | 1 => .lbu | 2 => .lhu | 4 => .lwu | _ => .ld

def factsPath (fs : List Tm) : Path := fs.map fun f => litOf (norm f)

/-- A unary fact of side `side`: entry registers, that side's registers, no memory. -/
def uniOk (side : Bool) : Tm → Bool
  | .var i => decide (i < 32)
  | .hv s _ => s == side
  | .mvar _ => false
  | .lit _ | .blit _ => true
  | .rop _ a b | .rwop _ a b | .br _ a b | .ld _ a b => uniOk side a && uniOk side b
  | .uop _ a | .sh _ a _ | .shw _ a _ | .b2w a | .bnot a => uniOk side a
  | .st _ m a v | .ite m a v => uniOk side m && uniOk side a && uniOk side v
  | .uf .. => false

/-- Write a side's registers at the cut (`hv`) as the cut state's terms for them. -/
def substHv (σL σR : Side) : Tm → Tm
  | .hv s r =>
    if h : r < 32 then
      let t := (if s then σR else σL).get ⟨r, h⟩
      if t.isW then t else .hv s r
    else .hv s r
  | .rop op a b => .rop op (substHv σL σR a) (substHv σL σR b)
  | .rwop op a b => .rwop op (substHv σL σR a) (substHv σL σR b)
  | .uop op a => .uop op (substHv σL σR a)
  | .sh op a n => .sh op (substHv σL σR a) n
  | .shw op a n => .shw op (substHv σL σR a) n
  | .ld op m a => .ld op (substHv σL σR m) (substHv σL σR a)
  | .b2w c => .b2w (substHv σL σR c)
  | .br op a b => .br op (substHv σL σR a) (substHv σL σR b)
  | .bnot c => .bnot (substHv σL σR c)
  | .ite c a b => .ite (substHv σL σR c) (substHv σL σR a) (substHv σL σR b)
  | .st w m a v => .st w (substHv σL σR m) (substHv σL σR a) (substHv σL σR v)
  | .uf k a b c => .uf k (substHv σL σR a) (substHv σL σR b) (substHv σL σR c)
  | t => t

/-- Replace the cut's variables and the selected memory variables. -/
def substUsing (θ μ : Nat → Option Tm) : Tm → Tm
  | .var i => (θ i).getD (.var i)
  | .mvar j => (μ j).getD (.mvar j)
  | .hv s r => .hv s r
  | .lit x => .lit x
  | .blit b => .blit b
  | .rop op a b => .rop op (substUsing θ μ a) (substUsing θ μ b)
  | .rwop op a b => .rwop op (substUsing θ μ a) (substUsing θ μ b)
  | .uop op a => .uop op (substUsing θ μ a)
  | .sh op a n => .sh op (substUsing θ μ a) n
  | .shw op a n => .shw op (substUsing θ μ a) n
  | .ld op m a => .ld op (substUsing θ μ m) (substUsing θ μ a)
  | .b2w c => .b2w (substUsing θ μ c)
  | .br op a b => .br op (substUsing θ μ a) (substUsing θ μ b)
  | .bnot c => .bnot (substUsing θ μ c)
  | .ite c a b => .ite (substUsing θ μ c) (substUsing θ μ a) (substUsing θ μ b)
  | .st w m a v => .st w (substUsing θ μ m) (substUsing θ μ a) (substUsing θ μ v)
  | .uf k a b c => .uf k (substUsing θ μ a) (substUsing θ μ b) (substUsing θ μ c)

def subst (θ : Nat → Option Tm) (mv : Nat) (Mt : Tm) : Tm → Tm :=
  substUsing θ (fun j => if j = mv then some Mt else none)

/-- No segment-start register in the term. -/
def noHv : Tm → Bool
  | .hv .. => false
  | .rop _ a b | .rwop _ a b | .br _ a b | .ld _ a b => noHv a && noHv b
  | .uop _ a | .sh _ a _ | .shw _ a _ | .b2w a | .bnot a => noHv a
  | .st _ m a v | .ite m a v | .uf _ m a v => noHv m && noHv a && noHv v
  | _ => true

/-- Conditions under which the `ow` bytes at `a` and the `w` bytes at `b` are disjoint: one range
    ends (without wrapping) before the other starts, and the other's last byte does not wrap. -/
def disjLits (a b : Tm) (ow w : Nat) : List (List Tm) :=
  let aw := Tm.rop .add a (.lit (BitVec.ofNat 64 ow))
  let bw := Tm.rop .add b (.lit (BitVec.ofNat 64 w))
  let al := Tm.rop .add a (.lit (BitVec.ofNat 64 (ow - 1)))
  let bl := Tm.rop .add b (.lit (BitVec.ofNat 64 (w - 1)))
  [[.bnot (.br .bltu bw b), .bnot (.br .bltu a bw), .bnot (.br .bltu al a)],
   [.bnot (.br .bltu aw a), .bnot (.br .bltu b aw), .bnot (.br .bltu bl b)]]

/-- `x ∨ y` and `x₁ ∧ … ∧ xₙ` as conditions. -/
def orT (x y : Tm) : Tm := .ite x (.blit true) y
def andT : List Tm → Tm
  | [] => .blit true
  | [x] => x
  | x :: xs => .bnot (orT (.bnot x) (.bnot (andT xs)))

/-- The disjointness condition: one of the cases of `disjLits` (decided as one disjunction, so the
    path's own disjunctions can be split by the decision procedure). -/
def disjT (a b : Tm) (ow w : Nat) : Tm :=
  (disjLits a b ow w).foldr (fun c acc => orT (andT c) acc) (.blit false)

/-- The literal `t = b`, normalised, added to the path. -/
def pushLit (t : Tm) (b : Bool) (P : Path) : Path :=
  let l := litOf (norm t)
  (l.1, if b then l.2 else !l.2) :: P

/-- The variables a term mentions (entry registers, cut variables, registers at a cut). -/
def leaves : Tm → List Tm
  | .var i => [.var i]
  | .hv s r => [.hv s r]
  | .rop _ a b | .rwop _ a b | .br _ a b | .ld _ a b => leaves a ++ leaves b
  | .uop _ a | .sh _ a _ | .shw _ a _ | .b2w a | .bnot a => leaves a
  | .ite c a b | .st _ c a b => leaves c ++ leaves a ++ leaves b
  | _ => []

/-- A conditional literal (a disjunction, once encoded). -/
def isIteLit (q : Tm × Bool) : Bool :=
  match q.1 with
  | .ite .. => true
  | _ => false

/-- Some conjunction holds literal by literal: first under the plain literals of the path (the
    disjunctive ones only slow the arithmetic down, and the cases that matter have been split),
    then under all of them. -/
def provesConj (dec : Path → Tm → Option Bool) (P : Path) (cs : List (List Tm)) : Bool :=
  (cs.any fun conj => conj.all fun l => dec (P.filter (!isIteLit ·)) (norm l) == some true) ||
    (cs.any fun conj => conj.all fun l => dec P (norm l) == some true)

/-- One of the conjunctions `cs` holds under `P`: literal by literal, or by cases on a conditional
    literal of the path (`ite c x y = b`: `c` and `x = b`, or `¬c` and `y = b`). Each query is
    then small: the cases are split here, not by the arithmetic's branches. -/
def provesCases (dec : Path → Tm → Option Bool) : Nat → Path → List (List Tm) → Bool
  | 0, P, cs => provesConj dec P cs
  | n + 1, P, cs =>
    provesConj dec P cs ||
    -- split on a conditional literal that shares atoms with the goal (the others are irrelevant)
    let goal := cs.flatten.flatMap leaves
    match P.find? (fun q => (match q.1 with | .ite .. => true | _ => false) &&
        (leaves q.1).any (goal.contains ·)) with
    | some (.ite c x y, b) =>
      let P' := P.erase (.ite c x y, b)
      provesCases dec n (pushLit c true (pushLit x b P')) cs &&
        provesCases dec n (pushLit c false (pushLit y b P')) cs
    | _ => false

def disjP (dec : Path → Tm → Option Bool) (P : Path) (a : Tm) (ow : Nat) (b : Tm) (w : Nat) : Bool :=
  decide (w < 2 ^ 64) && decide (ow < 2 ^ 64) &&
    -- literal by literal first: small queries (the one query for the whole condition has a
    -- branch per combination of the cases, and its refutation is what the kernel checks)
    (provesCases dec 3 P (disjLits a b ow w) || dec P (norm (disjT a b ow w)) == some true)

/-- A load through stores the path shows it misses (the address distance need not be constant). -/
def resolveP (dec : Path → Tm → Option Bool) (P : Path) (op : LdOp) : Tm → Tm → Tm
  | .st w m b v, a =>
    match ((lin a).sub (lin b)).const? with
    | some k =>
      -- a store at a constant distance the load misses: on to the stores below it (an `-O0`
      -- stack slot read past the buffer stores that follow the slot's own)
      if w ≤ k.toNat ∧ k.toNat + op.width ≤ 2 ^ 64 then resolveP dec P op m a
      else nf (.ld op (.st w m b v) a)
    | none => if disjP dec P a op.width b w then resolveP dec P op m a else nf (.ld op (.st w m b v) a)
  | m, a => nf (.ld op m a)

/-- `a & b`, dropped to `a` when the path shows `a` has no bit outside the constant `b` (a mask
    that keeps what is there, e.g. rounding an aligned pointer down). -/
def andP (dec : Path → Tm → Option Bool) (P : Path) (a b : Tm) : Tm :=
  match b with
  | .lit c =>
    if a.isW && dec P (norm (.br .beq (.rop .and a (.lit (~~~c))) (.lit 0))) == some true then a
    else .rop .and a b
  | _ =>
    match a with
    | .lit c =>
      if b.isW && dec P (norm (.br .beq (.rop .and b (.lit (~~~c))) (.lit 0))) == some true then b
      else .rop .and a b
    | _ => .rop .and a b

/-- Resolve the conditionals whose condition the path decides, and loads through stores the path
    shows they miss. -/
def simpP (dec : Path → Tm → Option Bool) (P : Path) : Tm → Tm
  | .ite c a b =>
    let c' := simpP dec P c
    match dec P (norm c') with
    | some true => simpP dec P a
    | some false => simpP dec P b
    | none => .ite c' (simpP dec P a) (simpP dec P b)
  | .rop op a b =>
    match op with
    | .and => andP dec P (simpP dec P a) (simpP dec P b)
    | op => .rop op (simpP dec P a) (simpP dec P b)
  | .rwop op a b => .rwop op (simpP dec P a) (simpP dec P b)
  | .uop op a => .uop op (simpP dec P a)
  | .sh op a n => .sh op (simpP dec P a) n
  | .shw op a n => .shw op (simpP dec P a) n
  | .ld op m a => resolveP dec P op (simpP dec P m) (simpP dec P a)
  | .b2w c =>
    let c' := simpP dec P c
    match dec P (norm c') with
    | some b => .lit (bool64 b)
    | none => .b2w c'
  | .br op a b => .br op (simpP dec P a) (simpP dec P b)
  | .bnot c => .bnot (simpP dec P c)
  | .st w m a v => .st w (simpP dec P m) (simpP dec P a) (simpP dec P v)
  | t => t

/-- The condition of some conditional in the term. -/
def iteCond : Tm → Option Tm
  | .ite c _ _ => some c
  | .rop _ a b | .rwop _ a b | .br _ a b | .ld _ a b => iteCond a <|> iteCond b
  | .uop _ a | .sh _ a _ | .shw _ a _ | .b2w a | .bnot a => iteCond a
  | .st _ m a v => iteCond m <|> iteCond a <|> iteCond v
  | _ => none

/-- Two words are equal under the path: equal normal forms once the conditionals the path decides
    are resolved, or an equality the decision procedure proves, or both by cases on the condition
    of a remaining conditional (`n` levels). -/
def eqUnder (dec : Path → Tm → Option Bool) : Nat → Path → Tm → Tm → Bool
  | 0, _, _, _ => false
  | n + 1, P, a, b =>
    norm a == norm b ||
    let a' := norm (simpP dec P a)
    let b' := norm (simpP dec P b)
    a' == b' || dec P (norm (.br .beq a' b')) == some true ||
      match iteCond a' <|> iteCond b' with
      | some c =>
        let l := litOf (norm c)
        eqUnder dec n ((l.1, l.2) :: P) a b && eqUnder dec n ((l.1, !l.2) :: P) a b
      | none => false

namespace Cut
/-- The value of variable `v` at the end of a segment: the register that pins it. -/
def pin (C : Cut) (cr : List (Nat × Tm)) (σL σR : Side) (v : Nat) : Option Tm :=
  if v ∈ C.vars then
    match C.regsL.find? (fun p => p.2 == .var v) with
    | some p => some (σL.get p.1)
    | none =>
      match C.regsR.find? (fun p => p.2 == .var v) with
      | some p => some (σR.get p.1)
      | none =>
        match C.slotsL.find? (fun s => s.2.2 == .var v) with
        | some s => some (nf (.ld (ldOfWidth s.2.1) σL.mem s.1))
        | none =>
          match C.slotsR.find? (fun s => s.2.2 == .var v) with
          | some s => some (nf (.ld (ldOfWidth s.2.1) σR.mem s.1))
          | none => cr.lookup v
  else none

/-- The memory the common memory variable stands for at the end of a segment. -/
def base (C : Cut) (σL σR : Side) : Tm :=
  if C.baseC then Rel.base σL.mem else if C.baseR then σR.mem else σL.mem

/-- The memory names are bound simultaneously so a replacement term still
refers to the previous segment's valuation. -/
def memories (C : Cut) (σL σR : Side) (j : Nat) : Option Tm :=
  if C.memRight == some j then
    if C.keepMemR then none else some σR.mem
  else if j == C.mem then
    if C.keepMemL then none else some (C.base σL σR)
  else none

def rightMemory (C : Cut) : Nat := C.memRight.getD C.mem

/-- Where the left side is at the cut. -/
def pcLo (C : Cut) : Option Word := if C.retL then none else some C.pcL

/-- The unary facts assumed at the start of the cut's segment. -/
def uniFacts (C : Cut) : List Tm :=
  ((if C.retL then [] else C.uniL.filter (uniOk false)) ++ C.uniR.filter (uniOk true)).map
    (substHv (cutSide false C.pcLo C.regsL C.slotsL C.mem) (cutSide true (some C.pcR) C.regsR C.slotsR C.rightMemory))

def memL (C : Cut) : Tm := cutMem C.slotsL C.mem
def memR (C : Cut) : Tm := cutMem C.slotsR C.rightMemory

def wf (C : Cut) : Bool :=
  C.vars.all (32 ≤ ·) && C.regsL.all (noHv ·.2) && C.regsR.all (noHv ·.2) && C.facts.all noHv &&
    noHv C.memL && noHv C.memR && (C.stepL || C.stepR) && (!C.retL || !C.stepL)
end Cut

def Cut.keepsEntryMemories (C : Cut) (X : Cert) : Bool :=
  X.entryMemR == 0 ||
    ((C.keepMemL || (C.mem != 0 && C.mem != X.entryMemR)) &&
      (C.keepMemR || (C.memRight != some 0 && C.memRight != some X.entryMemR)))

theorem Cut.memory_untouched {C : Cut} {X : Cert} (keep : C.keepsEntryMemories X = true)
    (splitEntry : X.entryMemR ≠ 0) (L R : Side) :
    C.memories L R 0 = none ∧ C.memories L R X.entryMemR = none := by
  simp only [keepsEntryMemories, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    bne_iff_ne] at keep
  rcases keep with impossible | ⟨left, right⟩
  · exact (splitEntry impossible).elim
  · rcases left with keepL | ⟨left0, leftR⟩ <;>
    rcases right with keepR | ⟨right0, rightR⟩
    · simp [memories, keepL, keepR]
    · simp [memories, keepL, right0, rightR]
    · simp [memories, keepR, Ne.symm left0, Ne.symm leftR]
    · simp [memories, right0, rightR, Ne.symm left0, Ne.symm leftR]

section
variable (dec : Path → Tm → Option Bool)

/-- The invariant of `C` holds at the end of a segment. -/
def checkCut (C : Cut) (cr : List (Nat × Tm)) (σL σR : Side) (P : Path) : Bool :=
  let θ := C.pin cr σL σR
  let μ := C.memories σL σR
  C.vars.all (fun v => match θ v with | some t => t.isW | none => false) && (C.base σL σR).isM && (C.memRight.isNone || (C.memRight != some C.mem && σR.mem.isM)) &&
    C.regsL.all (fun q => eqUnder dec 4 P (substUsing θ μ q.2) (σL.get q.1)) &&
    C.regsR.all (fun q => eqUnder dec 4 P (substUsing θ μ q.2) (σR.get q.1)) &&
    memEq (eqUnder dec 4 P) none (substUsing θ μ C.memL) σL.mem &&
    memEq (eqUnder dec 4 P) none (substUsing θ μ C.memR) σR.mem &&
    C.facts.all (fun f => dec P (norm (substUsing θ μ f)) == some true)

/-- Split-entry runs frame each initial memory separately at return. -/
def checkFinalMemory (X : Cert) (L R : Tm) (P : Path) : Bool :=
  if X.entryMemR = 0 then
    memEq (eqUnder dec 4 P) (some X.zone) L R
  else
    memEq (eqUnder dec 4 P) (some X.zone) L (.mvar 0) &&
    memEq (eqUnder dec 4 P) (some X.zone) R (.mvar X.entryMemR)

/-- Additional checks on existing path ends. Cuts check the transfer of a
relational invariant. Returns check the observations selected by the caller. -/
structure SegmentChecks where
  cut : Cut → List (Nat × Tm) → Side → Side → Path → Bool := fun _ _ _ _ _ => true
  final : Side → Side → Path → Bool

/-- Two path ends. -/
def checkPairUsing (checks : SegmentChecks) (X : Cert) (cr : List (Nat × Tm)) (σL σR : Side) (P : Path) : Bool :=
  match σL.pc, σR.pc with
  | none, none => checks.final σL σR P
  | some pL, some pR =>
    match X.cuts.find? (fun C => !C.retL && C.pcL == pL && C.pcR == pR) with
    | some C => checkCut dec C cr σL σR P && checks.cut C cr σL σR P
    | none => false
  | none, some pR =>
    match X.cuts.find? (fun C => C.retL && C.pcR == pR) with
    | some C => checkCut dec C cr σL σR P && checks.cut C cr σL σR P
    | none => false
  | _, _ => false

/-- The existing return observations and ordinary cut conditions. -/
def defaultChecks (X : Cert) : SegmentChecks where
  final := fun L R P =>
    X.outs.all (fun r => eqUnder dec 4 P (L.get r) (R.get r)) &&
      checkFinalMemory dec X L.mem R.mem P

def checkPair (X : Cert) (cr : List (Nat × Tm)) (L R : Side) (P : Path) : Bool :=
  checkPairUsing dec (defaultChecks dec X) X cr L R P

def cfgL (X : Cert) (c : Code) (D : Dom) : Cfg :=
  ⟨c, D, (X.cuts.filter (!·.retL)).map (fun C => (C.pcL, C.kL)), dec, resolveP dec⟩
def cfgR (X : Cert) (c : Code) (D : Dom) : Cfg :=
  ⟨c, D, X.cuts.map (fun C => (C.pcR, C.kR)), dec, resolveP dec⟩

/-- One side of a segment: its paths to the next points, or, when it waits, where it is. -/
def sideRun (K : Cfg) (fuel : Nat) (step : Bool) (σ : Side) (P : Path) : Option (List (Side × Path)) :=
  if step then explore K fuel [] σ P else some [(σ, P)]

/-- One segment: every left path, then every right path under its conditions (a side that waits
    stays where it is). -/
def checkSegWith (checks : SegmentChecks) (extend : Side → Side → Path → Path) (X : Cert) (cL : Code) (DL : Dom) (cR : Code) (DR : Dom) (stL stR : Bool)
    (cr : List (Nat × Tm)) (σL σR : Side) (P : Path) : Bool :=
  match sideRun (cfgL dec X cL DL) X.fuel stL σL P with
  | none => false
  | some outsL => outsL.all fun oL =>
    match sideRun (cfgR dec X cR DR) X.fuel stR σR oL.2 with
    | none => false
    | some outsR => outsR.all fun oR => checkPairUsing dec checks X cr oL.1 oR.1 (extend oL.1 oR.1 oR.2)

/-- Verify the entry segment from two supplied symbolic states, then every cut. -/
def checkWithChecks (checks : SegmentChecks) (extend : Side → Side → Path → Path) (cL : Code) (DL : Dom) (cR : Code) (DR : Dom)
    (X : Cert) (left right : Side) : Bool :=
  X.cuts.all (fun C => C.wf && C.keepsEntryMemories X) &&
    checkSegWith dec checks extend X cL DL cR DR true true [] left right (factsPath X.pre) &&
    X.cuts.all fun C =>
      checkSegWith dec checks extend X cL DL cR DR C.stepL C.stepR C.carry (cutSide false C.pcLo C.regsL C.slotsL C.mem)
        (cutSide true (some C.pcR) C.regsR C.slotsR C.rightMemory)
        (factsPath (C.facts ++ C.uniFacts))

def checkSegUsing (extend : Side → Side → Path → Path) (X : Cert)
    (cL : Code) (DL : Dom) (cR : Code) (DR : Dom) (stL stR : Bool)
    (cr : List (Nat × Tm)) (L R : Side) (P : Path) : Bool :=
  checkSegWith dec (defaultChecks dec X) extend X cL DL cR DR stL stR cr L R P

def checkWithUsing (extend : Side → Side → Path → Path) (cL : Code) (DL : Dom)
    (cR : Code) (DR : Dom) (X : Cert) (L R : Side) : Bool :=
  checkWithChecks dec (defaultChecks dec X) extend cL DL cR DR X L R

def checkSeg (X : Cert) (cL : Code) (DL : Dom) (cR : Code) (DR : Dom) (stL stR : Bool)
    (cr : List (Nat × Tm)) (σL σR : Side) (P : Path) : Bool :=
  checkSegUsing dec (fun _ _ path => path) X cL DL cR DR stL stR cr σL σR P

def checkWithFrom (cL : Code) (DL : Dom) (cR : Code) (DR : Dom)
    (X : Cert) (left right : Side) : Bool :=
  checkWithUsing dec (fun _ _ path => path) cL DL cR DR X left right

/-- Verify the certificate with its standard entry sides (the right one with its zone, if any). -/
def checkWith (cL : Code) (DL : Dom) (eL : Word) (cR : Code) (DR : Dom) (eR : Word) (X : Cert) :
    Bool :=
  X.zoneOk && checkWithFrom dec cL DL cR DR X (entrySide eL) (X.rightEntryZ eR)
end

end NoCompiler.Rel
