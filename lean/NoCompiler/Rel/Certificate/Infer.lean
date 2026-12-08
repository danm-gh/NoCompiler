import NoCompiler.Rel.Checker.SigPre
import NoCompiler.Rel.Checker.Smt
import NoCompiler.Typed.Checker.Base
import NoCompiler.ISA.RV64.Rel.Lowered
import NoCompiler.Rel.Checker.Gen.Check

/-
Certificate inference (untrusted: everything here only proposes a certificate, which
`Rel.check` then checks; a wrong proposal is rejected, never accepted).

1. Cut points: the loop heads of each side (targets of backward jumps inside the function),
   paired in address order.
2. Samples: the symbolic states of both sides at the heads, at the first arrival from the entry
   and after a few more iterations (`explore` of both sides under the left side's conditions,
   as the checker runs them).
3. Invariant registers: a left register with the same value in every sample is that value;
   otherwise it gets a variable. A right register is that value, or an affine combination of the
   left variables found by solving the samples' linear forms modulo 2^64 (Gaussian elimination
   over ℤ/2^64, pivots of least 2-adic valuation), or its own variable.
4. Facts (Houdini): candidate comparisons between the variables and the entry arguments, then
   repeatedly drop every candidate the checker cannot prove at some arrival.
5. Entry facts from a typed signature: the least power-of-two bound of each argument register
   the signature entails (`sigEntails`), e.g. `n ≤ 2^61` for a buffer of `8n` bytes.
6. Loop alignment: 1:1, then 2:1 and 1:2 (a loop unrolled twice on one side).
-/
namespace NoCompiler.Rel

/-- The check inference runs on its candidates (arithmetic by the SMT oracle, `Rel/Smt.lean`);
    the verdict is `check`'s. -/
def checkI (cL : Code) (DL : Dom) (eL : Word) (cR : Code) (DR : Dom) (eR : Word) (X : Cert) : Bool :=
  checkWith decInfer cL DL eL cR DR eR X


instance : Inhabited Cut := ⟨{ pcL := 0, pcR := 0 }⟩

/-! ## Loop heads and samples -/

def domPcs (D : Dom) : List Word :=
  D.flatMap fun (b, n) => (List.range (n / 4)).map fun i => b + BitVec.ofNat 64 (4 * i)

/-- Targets of backward branches and jumps inside the region. -/
def loopHeads (c : Code) (D : Dom) : List Word :=
  let hs := (domPcs D).filterMap fun pc =>
    match c.instr pc with
    | some (.branch _ _ _ off) =>
      let t := pc + off.signExtend 64
      if t.toNat ≤ pc.toNat ∧ D.mem t then some t else none
    | some (.jal _ off) =>
      let t := pc + off.signExtend 64
      if t.toNat ≤ pc.toNat ∧ D.mem t then some t else none
    | _ => none
  (hs.eraseDups.toArray.qsort (fun a b => a.toNat < b.toNat)).toList

/-- `to` is reachable from `from` in `D` by fall-through and branch edges (an acyclic backward
    branch closes no loop). -/
def reachesIn (c : Code) (D : Dom) (target : Word → Option Word) (src dst : Word) : Bool :=
  let falls := fun (pc : Word) => match c.instr pc with
    | some (.jal rd _) | some (.jalr rd _ _) => rd.val != 0
    | _ => true
  let succs := fun (pc : Word) =>
    (if falls pc then [pc + 4] else []) ++ (target pc).toList
  let rec go : Nat → List Word → List Word → Bool
    | 0, _, _ => false
    | _ + 1, [], _ => false
    | n + 1, p :: todo, seen =>
      if p == dst then true
      else if !D.mem p || seen.contains p then go n todo seen
      else go n (succs p ++ todo) (p :: seen)
  go (4 * (domPcs D).length + 4) [src] []

/-- A loop's candidate points with its latches (the sources of its back edges) appended: the end
    of an iteration, where an unrolled loop and its original have done the same work (k:1). -/
def withLatches (backs : List (Word × Word)) (h : Word) (pts : List Word) : List Word :=
  let ls : List Word := (backs.filter fun (b : Word × Word) => b.1 == h && !pts.contains b.2).map
    (fun (b : Word × Word) => b.2)
  pts ++ (ls.eraseDups.toArray.qsort (fun (a b : Word) => a.toNat < b.toNat)).toList

/-- The ways to choose `n` elements of a list, in order (earlier elements first). -/
def chooseN {α : Type} : Nat → List α → List (List α)
  | 0, _ => [[]]
  | _, [] => []
  | n + 1, x :: xs => (chooseN n xs).map (x :: ·) ++ chooseN (n + 1) xs

/-- The loop pairs to cut: as many loops on each side; when one side has more, the loops left
    out run inside a segment (a remainder loop after an unrolled one: the check decides whether
    its iterations are bounded there). -/
def loopPairings (lL lR : List (List Word)) : List (List (List Word × List Word)) :=
  let n := min lL.length lR.length
  if n = 0 then [] else
  ((chooseN n lL).flatMap fun a => (chooseN n lR).map fun b => a.zip b).take 4

/-- Visit ratios tried: 1:1, then k:1 and 1:k (unrolled or vectorized loops). -/
def loopRatios : List (Nat × Nat) :=
  [(1, 1), (2, 1), (1, 2), (4, 1), (1, 4), (8, 1), (1, 8), (3, 1), (1, 3), (16, 1), (1, 16)]

/-- Each loop (by back edge, innermost-first order of heads): the block leaders from its head to
    its back edge, the candidate cut points (head first). -/
def loopCands (c : Code) (D : Dom) : List (List Word) :=
  let pcs := domPcs D
  let target := fun (pc : Word) => match c.instr pc with
    | some (.branch _ _ _ off) => some (pc + off.signExtend 64)
    | some (.jal _ off) => some (pc + off.signExtend 64)
    | _ => none
  let leaders := (pcs.flatMap fun pc => match target pc with
    | some t => [t, pc + 4]
    | none => []).eraseDups
  let backs := pcs.filterMap fun pc => match target pc with
    | some t => if t.toNat ≤ pc.toNat ∧ D.mem t ∧ reachesIn c D target t pc then some (t, pc) else none
    | none => none
  let heads := (backs.map (·.1)).eraseDups.toArray.qsort (fun a b => a.toNat < b.toNat) |>.toList
  heads.map fun h => withLatches backs h <|
    let last := (backs.filter (·.1 == h)).foldl (fun m b => if m.toNat < b.2.toNat then b.2 else m) h
    h :: ((leaders.filter fun l => h.toNat < l.toNat ∧ l.toNat ≤ last.toNat ∧ D.mem l).toArray.qsort
      (fun a b => a.toNat < b.toNat)).toList

/-- Choices of one cut point per loop pair, the loop heads first. -/
def cutChoices (cs : List (List Word × List Word)) : List (List (Word × Word)) :=
  let per := cs.map fun (a, b) =>
    let ps := a.flatMap fun x => b.map fun y => (x, y)
    let idx := fun (p : Word × Word) => a.idxOf p.1 + b.idxOf p.2
    (ps.toArray.qsort (fun p q => idx p < idx q)).toList
  (per.foldr (fun opts acc => (opts.flatMap fun o => acc.map (o :: ·)).take 32) [[]])

/-- The attempts of the inference, in order: per pairing of the loops, per ratio, the cut choices
    (the heads first). Each ISA's `infer` skips the ones whose path ends do not pair up. -/
def loopTries (lL lR : List (List Word)) : List (List (Word × Word) × (Nat × Nat)) :=
  (loopPairings lL lR).flatMap fun ps => loopRatios.flatMap fun r => (cutChoices ps).map fun c => (c, r)

structure Sample where
  cut : Nat
  L : Side
  R : Side
  P : Path

/-- The pairs of path ends of one segment (as `checkSeg` explores them). -/
def segEnds (X : Cert) (cL : Code) (DL : Dom) (cR : Code) (DR : Dom) (σL σR : Side) (P : Path)
    (stL stR : Bool := true) : Option (List (Side × Side × Path)) := do
  let outsL ← Gen.sideRun Lowered.isa (Gen.cfgL Lowered.isa decInfer X cL DL) X.fuel stL σL P
  let ps ← outsL.mapM fun oL => do
    let outsR ← Gen.sideRun Lowered.isa (Gen.cfgR Lowered.isa decInfer X cR DR) X.fuel stR σR oL.2
    pure (outsR.map fun oR => (oL.1, oR.1, oR.2))
  pure ps.flatten

def cutIdx (X : Cert) (σL σR : Side) : Option Nat :=
  match σL.pc, σR.pc with
  | some pL, some pR => X.cuts.findIdx? fun C => C.pcL == pL && C.pcR == pR
  | _, _ => none

/-- Samples at the cuts: the first arrivals, then `rounds` more iterations (at most `cap`). -/
def samples (X : Cert) (cL : Code) (DL : Dom) (eL : Word) (cR : Code) (DR : Dom) (eR : Word)
    (rounds cap : Nat) : List Sample := Id.run do
  let toS := fun (e : Side × Side × Path) => (cutIdx X e.1 e.2.1).map fun i => Sample.mk i e.1 e.2.1 e.2.2
  let first := ((segEnds X cL DL cR DR (entrySide eL) (X.rightEntryZ eR) (factsPath X.pre)).getD []).filterMap toS
  let mut all := first
  let mut front := first
  for _ in [0:rounds] do
    let next := front.flatMap fun s =>
      ((segEnds X cL DL cR DR s.L s.R s.P).getD []).filterMap toS
    all := all ++ next
    front := next
    if all.length ≥ cap then break
  return all.take cap

/-- The path ends from the entry, and from each first arrival one segment on, pair up as the
    checker needs them (both return, or both reach the two points of one cut): a cheap test of
    a choice of cuts and ratios before its invariants are solved. -/
def endsAlign (X : Cert) (cL : Code) (DL : Dom) (eL : Word) (cR : Code) (DR : Dom) (eR : Word) :
    Bool :=
  let ok := fun (e : Side × Side × Path) => match e.1.pc, e.2.1.pc with
    | none, none => true
    | some _, some _ => (cutIdx X e.1 e.2.1).isSome
    | _, _ => false
  match segEnds X cL DL cR DR (entrySide eL) (X.rightEntryZ eR) (factsPath X.pre) with
  | none => false
  | some es => es.all ok && es.all fun e =>
      match e.1.pc with
      | none => true
      | some _ => ((segEnds X cL DL cR DR e.1 e.2.1 e.2.2).map (·.all ok)).getD false

/-! ## Invariants -/

/-- Express `target k` as `D + Σ c_q · basis_q k` for every sample `k`, with a fixed linear
    form `D` (a term over the entry values): the coefficients and `D`. -/
def affine (basis : List (List LinW)) (target : List LinW) : Option (List Word × LinW) := do
  let atoms : List Tm := ((target ++ basis.flatten).flatMap fun l => l.ts.map (·.2)).eraseDups
  let slots : List (Option Tm) := none :: atoms.map some
  let nb := basis.length
  let n := nb + slots.length
  let rows := (List.range target.length).flatMap fun k =>
    slots.zipIdx.map fun (a, j) =>
      let cs := basis.map fun b => coeffOf (b.getD k ⟨0, []⟩) a
      let ds := (List.range slots.length).map fun j' => if j' = j then (1 : Word) else 0
      (cs ++ ds ++ [coeffOf (target.getD k ⟨0, []⟩) a]).toArray
  let x ← solveMod n rows
  let D : LinW := (atoms.zipIdx.foldl (fun acc (t, j) => acc.add ((LinW.atom t).smul (x.getD (nb + 1 + j) 0)))
    (.lit (x.getD nb 0)))
  pure (x.toList.take nb, D)

def lvar (r : Nat) : Nat := 32 + r
def rvar (r : Nat) : Nat := 64 + r

def combo (vs : List Nat) (cs : List Word) (D : LinW) : Tm :=
  ((vs.zip cs).foldl (fun acc (v, c) => acc.add ((LinW.atom (.var v)).smul c)) D).toTm

/-- A right observable that is no affine combination of the left variables may be one once
    scaled (`4·a3 = 4·(n >> 2) − i` for the counter of a loop unrolled 4 times): the fact
    `k·v = D + Σ c·x` for the least such `k` among 2, 4, 8, 16. Houdini drops it if it is not
    inductive. -/
def scaledFact (basis : List (List LinW)) (vs : List Nat) (target : List LinW) (v : Nat) :
    Option Tm :=
  [2, 4, 8, 16].findSome? fun (k : Nat) =>
    (affine basis (target.map (LinW.smul (BitVec.ofNat 64 k)))).map fun (cs, D) =>
      Tm.br .beq (.rop .mul (.lit (BitVec.ofNat 64 k)) (.var v)) (combo vs cs D)

/-- A degree-2 relation (strength reduction: `t = (i − 1)·k` against `t += k`): a variable that is
    no affine term of the others as `D + c₁·u + c₂·(u·r)`, `u` a counter variable and `r` an
    argument register. The fact `v = …`; Houdini drops it if it is not inductive. -/
def prodFact (ctrs : List (Nat × List LinW)) (args : List Nat) (target : List LinW) (v : Nat) :
    Option Tm :=
  ctrs.findSome? fun (u, us) => if u == v then none else args.findSome? fun r =>
    let col := us.map fun l => LinW.mulL l (LinW.atom (.var r))
    (affine [us, col] target).bind fun (cs, D) =>
      match cs with
      | [c1, c2] =>
        if c2 = 0 then none else
          some (Tm.br .beq (.var v)
            ((((LinW.atom (.var u)).smul c1).add
              ((LinW.atom (.rop .mul (.var u) (.var r))).smul c2)).add D).toTm)
      | _ => none

/-- What an invariant talks about on one side: a register, or a stack slot. -/
inductive Obsv where
  | reg (r : Reg)
  | slot (a : Tm) (w : Nat)
  deriving BEq

/-- An observable's value in a sample, simplified under the sample's path (loads through stores
    the path shows they miss, decided conditionals). -/
def Obsv.value (P : Path) (σ : Side) : Obsv → Tm
  | .reg r => norm (simpP decInfer P (σ.get r))
  | .slot a w => norm (simpP decInfer P (nf (.ld (ldOfWidth w) σ.mem a)))

/-- The stack slots one side stores to (in the zone below the entry `sp`). -/
def slotsOf (zone : Nat) (ms : List Tm) : List (Tm × Nat) :=
  (ms.flatMap fun m => (stores m).filterMap fun (a, w) =>
    let a := norm a
    if zone > 0 && inZone zone a w then some (a, w) else none).eraseDups

/-- The invariant at a cut from its samples: on the left, observables that vary are variables,
    except those affine in the others; on the right, each observable is constant, affine in the
    left variables, or its own variable. Registers and slots alike. -/
def invOf (zone : Nat) (ss : List Sample) :
    List (Reg × Tm) × List (Reg × Tm) × List (Tm × Nat × Tm) × List (Tm × Nat × Tm) × List Nat × Bool ×
      List Nat × List Tm :=
  Id.run do
  let regs : List Reg := (List.finRange 32).filter (·.val ≠ 0)
  let stL := slotsOf zone (ss.map (·.L.mem))
  let stR := slotsOf zone (ss.map (·.R.mem))
  -- the side that keeps nothing on the stack provides the common memory
  let baseR := stR.isEmpty && !stL.isEmpty
  let slots := (stL ++ stR).eraseDups
  let obs : List (Obsv × Nat × Nat) :=
    regs.map (fun r => (.reg r, 32 + r.val, 64 + r.val)) ++
      slots.zipIdx.map fun ((a, w), i) => (.slot a w, 96 + i, 160 + i)
  let valsL := fun (o : Obsv) => ss.map fun s => o.value s.P s.L
  let valsR := fun (o : Obsv) => ss.map fun s => o.value s.P s.R
  let constant := fun (vs : List Tm) => match vs with
    | [] => none
    | v :: rest => if rest.all (· == v) && noHv v then some v else none
  let fresh := obs.filter fun o => (constant (valsL o.1)).isNone
  let linsL := fun (o : Obsv) => (valsL o).map lin
  let mut indep := fresh
  let mut deps : List (Nat × Tm) := []
  for o in fresh do
    let others := indep.erase o
    match affine (others.map (linsL ·.1)) (linsL o.1) with
    | some (cs, D) =>
      indep := others
      deps := deps ++ [(o.2.1, combo (others.map (·.2.1)) cs D)]
    | none => pure ()
  deps := deps.map fun (v, e) =>
    match (fresh.find? (·.2.1 == v)) with
    | some o => match affine (indep.map (linsL ·.1)) (linsL o.1) with
      | some (cs, D) => (v, combo (indep.map (·.2.1)) cs D)
      | none => (v, e)
    | none => (v, e)
  let exprL := fun (o : Obsv × Nat × Nat) =>
    match constant (valsL o.1) with
    | some v => v
    | none => match deps.find? (·.1 == o.2.1) with
      | some (_, e) => e
      | none => .var o.2.1
  let basis := indep.map (linsL ·.1)
  let mut vars := indep.map (·.2.1)
  let mut exprsR : List Tm := []
  let mut rels : List Tm := []
  let mut rints : List Nat := []
  for o in obs do
    let vs := valsR o.1
    match constant vs with
    | some v => exprsR := exprsR ++ [v]
    | none =>
      match affine basis (vs.map lin) with
      | some (cs, D) => exprsR := exprsR ++ [combo (indep.map (·.2.1)) cs D]
      | none =>
        exprsR := exprsR ++ [.var o.2.2]; vars := vars ++ [o.2.2]
        -- a scaled relation to the left variables (a counter of an unrolled loop)
        match scaledFact basis (indep.map (·.2.1)) (vs.map lin) o.2.2 with
        | some f => rels := rels ++ [f]; rints := rints ++ [o.2.2]
        | none =>
          -- a degree-2 relation to a left counter (a strength-reduced `t += k` on the right)
          let ctrs := indep.map fun o => (o.2.1, linsL o.1)
          match prodFact ctrs ((List.range 8).map (10 + ·)) (vs.map lin) o.2.2 with
          | some f => rels := rels ++ [f]
          | none => pure ()
  let both := obs.zip exprsR
  let rL := both.filterMap fun (o, _) => match o.1 with | .reg r => some (r, exprL o) | _ => none
  let rR := both.filterMap fun (o, e) => match o.1 with | .reg r => some (r, e) | _ => none
  let sL := if stL.isEmpty then [] else
    both.filterMap fun (o, _) => match o.1 with | .slot a w => some (a, w, exprL o) | _ => none
  let sR := if stR.isEmpty then [] else
    both.filterMap fun (o, e) => match o.1 with | .slot a w => some (a, w, e) | _ => none
  -- the variables comparisons can be about: counters and pointers, whose samples are linear in
  -- the entry registers (no loaded values)
  let counter := fun (vs : List Tm) => vs.all fun v => (lin v).ts.all fun (_, a) =>
    match a with | .var i => i < 32 | _ => false
  let ints := (indep.filter fun o => counter (valsL o.1)).map (·.2.1)
  let ctrs := (indep.filter fun o => counter (valsL o.1)).map fun o => (o.2.1, linsL o.1)
  -- (a strength-reduced `t = (i − 1)·k` is linear in the entry registers per sample, so it is a
  -- counter too: every variable is tried, against the other counters)
  let prods := indep.filterMap fun o =>
    prodFact ctrs ((List.range 8).map (10 + ·)) (linsL o.1) o.2.1
  return (rL, rR, sL, sR, vars, baseR, ints ++ rints, rels ++ prods)

/-- The entry registers (`var r`, other than `ra`/`sp`) an invariant mentions. -/
def entryVars (ts : List Tm) : List Tm :=
  (ts.flatMap fun t => (lin t).ts.map (·.2) ++ [t]).filter (fun t =>
    match t with | .var i => 3 ≤ i ∧ i < 32 | _ => false) |>.eraseDups

/-- Candidate facts at a cut: each variable nonzero, and unsigned comparisons of each variable
    with the other variables and the entry registers the invariant and the entry facts mention. -/
def candFacts (vars : List Nat) (pre : List Tm) (inv : List Tm) : List Tm :=
  let args := entryVars (inv ++ pre.flatMap fun f => (opsOf (litOf (norm f))))
  let vs : List Tm := vars.map Tm.var
  let others := (vs ++ args).eraseDups
  pre ++ vs.map (fun x => .bnot (.br .beq x (.lit 0))) ++
    vs.flatMap fun x => others.filterMap fun y => if x == y then none else
      some (.bnot (.br .bltu y x))

/-- Every arrival at a cut, with the cut's valuation of the variables. -/
def arrivals (X : Cert) (cL : Code) (DL : Dom) (eL : Word) (cR : Code) (DR : Dom) (eR : Word) :
    List (Nat × Side × Side × Path × List (Nat × Tm)) :=
  let starts := (entrySide eL, X.rightEntryZ eR, factsPath X.pre, true, true, ([] : List (Nat × Tm))) ::
    X.cuts.map fun C => (cutSide false C.pcLo C.regsL C.slotsL C.mem,
      cutSide true (some C.pcR) C.regsR C.slotsR C.rightMemory, factsPath (C.facts ++ C.uniFacts), C.stepL,
      C.stepR, C.carry)
  starts.flatMap fun (σL, σR, P, sl, sr, cr) =>
    ((segEnds X cL DL cR DR σL σR P sl sr).getD []).filterMap fun (a, b, Q) =>
      (cutIdx X a b).map fun i => (i, a, b, Q, cr)

/-- The number of product paths the check of a certificate explores (the largest segment's, and
    the total). -/
def pathCount (X : Cert) (cL : Code) (DL : Dom) (eL : Word) (cR : Code) (DR : Dom) (eR : Word) :
    Nat × Nat :=
  let starts := (entrySide eL, X.rightEntryZ eR, factsPath X.pre, true, true) ::
    X.cuts.map fun C => (cutSide false C.pcLo C.regsL C.slotsL C.mem,
      cutSide true (some C.pcR) C.regsR C.slotsR C.rightMemory, factsPath (C.facts ++ C.uniFacts), C.stepL,
      C.stepR)
  let ns := starts.map fun (σL, σR, P, sl, sr) => ((segEnds X cL DL cR DR σL σR P sl sr).getD []).length
  (ns.foldl max 0, ns.foldl (· + ·) 0)

/-- One Houdini round: drop the facts some arrival does not establish. -/
def houdini1 (X : Cert) (cL : Code) (DL : Dom) (eL : Word) (cR : Code) (DR : Dom) (eR : Word) : Cert :=
  let arr := arrivals X cL DL eL cR DR eR
  { X with cuts := X.cuts.zipIdx.map fun (C, i) =>
      let here := arr.filter (·.1 == i)
      { C with facts := C.facts.filter fun f => here.all fun (_, σL, σR, P, cr) =>
          decInfer P (norm (substUsing (Gen.pin C cr σL σR) (C.memories σL σR) f)) == some true } }

def houdini (X : Cert) (cL : Code) (DL : Dom) (eL : Word) (cR : Code) (DR : Dom) (eR : Word) :
    Nat → Cert
  | 0 => X
  | n + 1 =>
    -- no cut, no fact to prune (and the arrivals would be every path of the function)
    if X.cuts.all (·.facts.isEmpty) then X else
    let Y := houdini1 X cL DL eL cR DR eR
    if Y.cuts.map (·.facts.length) == X.cuts.map (·.facts.length) then Y
    else houdini Y cL DL eL cR DR eR n

/-- Drop invariant entries and facts the check does not need (greedy). -/
def minimize (X : Cert) (cL : Code) (DL : Dom) (eL : Word) (cR : Code) (DR : Dom) (eR : Word) : Cert := Id.run do
  let ok := fun (Z : Cert) => checkI cL DL eL cR DR eR Z
  let prune := fun (C : Cut) =>
    { C with vars := C.vars.filter fun v => (C.regsL ++ C.regsR).any (·.2 == .var v) ||
        (C.slotsL ++ C.slotsR).any (·.2.2 == .var v) }
  let mut Y := X
  for i in [0:Y.cuts.length] do
    for q in (Y.cuts.getD i default).regsR.reverse do
      let Z := { Y with cuts := Y.cuts.modify i fun C => prune { C with regsR := C.regsR.erase q } }
      if ok Z then Y := Z
    for q in (Y.cuts.getD i default).slotsR.reverse do
      let Z := { Y with cuts := Y.cuts.modify i fun C => prune { C with slotsR := C.slotsR.erase q } }
      if ok Z then Y := Z
    for q in (Y.cuts.getD i default).slotsL.reverse do
      let Z := { Y with cuts := Y.cuts.modify i fun C => prune { C with slotsL := C.slotsL.erase q } }
      if ok Z then Y := Z
    for q in (Y.cuts.getD i default).regsL.reverse do
      let Z := { Y with cuts := Y.cuts.modify i fun C => prune { C with regsL := C.regsL.erase q } }
      if ok Z then Y := Z
    for f in (Y.cuts.getD i default).facts.reverse do
      let Z := { Y with cuts := Y.cuts.modify i fun C => { C with facts := C.facts.erase f } }
      if ok Z then Y := Z
    for f in (Y.cuts.getD i default).uniL.reverse do
      let Z := { Y with cuts := Y.cuts.modify i fun C => { C with uniL := C.uniL.erase f } }
      if ok Z then Y := Z
    for f in (Y.cuts.getD i default).uniR.reverse do
      let Z := { Y with cuts := Y.cuts.modify i fun C => { C with uniR := C.uniR.erase f } }
      if ok Z then Y := Z
  for f in Y.pre.reverse do
    let Z := { Y with pre := Y.pre.erase f }
    if ok Z then Y := Z
  return Y

/-- Signed bounds of an entry register tighter than 32 bits (a shift amount, a small index):
    `lo ≤ r` and `r ≤ hi` for the tightest candidates the signature entails. -/
def sigSBounds (σ : Typed.Sig) (r : Nat) : List Tm :=
  let ge := fun (k : Int) => Tm.bnot (.br .blt (.var r) (.lit (BitVec.ofInt 64 k)))
  let le := fun (k : Int) => Tm.bnot (.br .blt (.lit (BitVec.ofInt 64 k)) (.var r))
  let his : List Int := (List.range 65).map (fun (i : Nat) => (i : Int)) ++
    (List.range 24).map (fun (j : Nat) => (2 : Int) ^ (j + 7) - 1)
  let los : List Int := (List.range 65).map (fun (i : Nat) => -(i : Int)) ++
    (List.range 24).map (fun (j : Nat) => -(2 : Int) ^ (j + 7))
  -- only when some bound tighter than 32 bits holds (one query each when none does)
  let hi := if sigEntails σ (le (2 ^ 30 - 1)) then (his.find? fun k => sigEntails σ (le k)).map le
    else none
  let lo := if sigEntails σ (ge (-2 ^ 30)) then (los.find? fun k => sigEntails σ (ge k)).map ge
    else none
  lo.toList ++ hi.toList

/-- Entry facts a signature implies: for each argument register, the least power of two
    bounding it (unsigned), and signed bounds tighter than 32 bits. -/
def sigBounds0 (σ : Typed.Sig) : List Tm :=
  σ.inRegs.flatMap fun (r, _) =>
    let le := fun (j : Nat) => Tm.bnot (.br .bltu (.lit (BitVec.ofNat 64 (2 ^ j))) (.var r.val))
    let lt := fun (j : Nat) => Tm.br .bltu (.var r.val) (.lit (BitVec.ofNat 64 (2 ^ j)))
    (((List.range 64).find? fun j => sigEntails σ (le j)).map le).toList ++
      (((List.range 64).find? fun j => sigEntails σ (lt j)).map lt).toList ++
      sigSBounds σ r.val

/-- A signature expression as a term over the entry registers (its variables bound by `in`). -/
def iexprTm (σ : Typed.Sig) (e : Typed.IExpr) : Option Tm := do
  let ts ← e.terms.mapM fun (k, v) => do
    let r ← (σ.inRegs.find? fun q => q.2 == Typed.IExpr.var v).map (·.1)
    pure (Tm.rop .mul (.lit (BitVec.ofInt 64 k)) (.var r.val))
  pure (ts.foldl (fun acc t => .rop .add acc t) (.lit (BitVec.ofInt 64 e.const)))

/-- For each unguarded byte capability of the signature, written over the entry registers: it
    does not wrap, and it misses the stack (`len = 0 ∨ base + len − 1 < sp − stack ∨ sp ≤ base`). -/
def sigSeps (σ : Typed.Sig) : List Tm :=
  σ.entryCaps.flatMap fun c =>
    match c.guard, c.kind with
    | .tt, .bytes b =>
      match iexprTm σ b.base, iexprTm σ b.len with
      | some base, some len =>
        let e := Tm.rop .add base len
        let sp := Tm.var 2
        let lo := Tm.rop .add sp (.lit (-(BitVec.ofNat 64 σ.stack)))
        -- empty, or its last byte below the stack, or at or above sp
        let sep : Tm := .ite (.br .beq len (.lit 0)) (.blit true)
          (.ite (.br .bltu (.rop .add e (.lit (-1))) lo) (.blit true) (.bnot (.br .bltu base sp)))
        -- the last byte does not wrap (the range may end at 2^64)
        let nowrap : Tm := .ite (.br .beq len (.lit 0)) (.blit true)
          (.bnot (.br .bltu (.rop .add e (.lit (-1))) base))
        let spOk : Tm := .bnot (.br .bltu (.var 2) (.lit (BitVec.ofNat 64 σ.stack)))
        ([nowrap] ++ if 0 < σ.stack then [sep, spOk] else []).filter (sigEntails σ ·)
      | _, _ => []
    | _, _ => []

/-- The alignment of each argument register the signature fixes: the largest power of two up
    to 8 dividing it (`var r & (2^j − 1) = 0`). -/
def sigAligns (σ : Typed.Sig) : List Tm :=
  σ.inRegs.filterMap fun (r, _) =>
    [3, 2, 1].findSome? fun j =>
      let t := Tm.br .beq (.rop .and (.var r.val) (.lit (BitVec.ofNat 64 (2 ^ j - 1)))) (.lit 0)
      if sigEntails σ t then some t else none

/-- Entry facts a signature implies: the least power-of-two bound of each argument register, and
    for each capability that it does not wrap and misses the stack. -/
def sigBounds (σ : Typed.Sig) : List Tm := sigBounds0 σ ++ sigSeps σ ++ sigAligns σ

/-! ## Refutation certificates for the kernel -/

/-- The refutations a check performs (recorded through a side effect: untrusted, used only to
    build the table the kernel then checks). -/
@[noinline] unsafe def recordRefutation (r : IO.Ref (List (List (Tm × Bool)))) (L : List (Tm × Bool)) :
    Bool := unsafeBaseIO do
  -- memoised (the same query recurs: memory compared word and byte, both polarities)
  let b := refutesSMT L
  if b then r.modify (L :: ·)
  pure b

unsafe def refutationsImpl (cL : Code) (DL : Dom) (eL : Word) (cR : Code) (DR : Dom) (eR : Word)
    (X : Cert) : Bool × List (List (Tm × Bool)) := unsafeBaseIO do
  let r ← IO.mkRef ([] : List (List (Tm × Bool)))
  let ok := checkWith (decArithWith (recordRefutation r)) cL DL eL cR DR eR X
  if ok then
    let ls ← r.get
    pure (true, ls)
  else
    let ls ← r.get
    pure (false, ls)

@[implemented_by refutationsImpl]
opaque refutations (cL : Code) (DL : Dom) (eL : Word) (cR : Code) (DR : Dom) (eR : Word)
    (X : Cert) : Bool × List (List (Tm × Bool))

/-- A refuted list of literals made minimal: each literal dropped when the rest is still refuted
    (the kernel then checks a smaller query; `refutesT` takes an entry for any of its supersets). -/
def shrinkRef (L : List (Tm × Bool)) : List (Tm × Bool) := Id.run do
  let mut K := L
  for q in L.reverse do
    let K' := K.erase q
    if refutesSMT K' then K := K'
  return K

/-- The refuted literal lists without the ones another refutes (a table entry is used for any
    query whose literals include its own, `refutesV`): the smallest first, each kept only if no
    kept one is among its literals. Untrusted, like the table. -/
def subsumeRefs (ls : List (List (Tm × Bool))) : List (List (Tm × Bool)) :=
  let sorted := (ls.toArray.qsort (fun a b => a.length < b.length)).toList
  let kept := sorted.foldl (fun kept L => if kept.any (fun K => K.all (L.contains ·)) then kept
    else kept ++ [L]) []
  -- each entry's rarest literals first: an entry is matched by `e.1.all (L.contains ·)`, so
  -- one that does not apply fails at its first literal instead of after comparing the
  -- literals every entry shares (the entry facts, large terms)
  let count := fun (q : Tm × Bool) => (kept.filter (·.contains q)).length
  kept.map fun L => (L.toArray.qsort (fun a b => count a < count b)).toList

/-- How often each entry is the first one `refutesV` matches when `run` checks with it
    (recorded through a side effect: untrusted, used only to order the table). -/
@[noinline] unsafe def countUse (tbl : RefTable) (r : IO.Ref (Array Nat)) (L : List (Tm × Bool)) :
    Bool := unsafeBaseIO do
  match tbl.findIdx? (fun e => e.1.all (L.contains ·)) with
  | some i => r.modify (·.modify i (· + 1)); pure true
  | none => pure false

unsafe def tableUseImpl (tbl : RefTable) (run : (List (Tm × Bool) → Bool) → Bool) :
    Bool × Array Nat := unsafeBaseIO do
  let r ← IO.mkRef (Array.replicate tbl.length 0)
  let ok := run (countUse tbl r)
  -- branch on `ok` so that the check runs before the counts are read
  if ok then
    let a ← r.get
    pure (true, a)
  else
    let a ← r.get
    pure (false, a)

@[implemented_by tableUseImpl]
opaque tableUse (tbl : RefTable) (run : (List (Tm × Bool) → Bool) → Bool) : Bool × Array Nat

/-- The table with the entries the check uses, most used first: in the kernel, each lookup
    (`refutesV`) compares the query with the entries in order, so a lookup that fails pays for
    every entry and one that succeeds for the entries before its match. Kept only if the check
    still passes with it. Untrusted, like the table. -/
def orderByUse (tbl : RefTable) (run : (List (Tm × Bool) → Bool) → Bool) : RefTable :=
  let (ok, use) := tableUse tbl run
  if !ok then tbl else
  let used := (tbl.zipIdx.filter fun (_, i) => use.getD i 0 > 0).toArray
  let sorted := (used.qsort (fun a b => use.getD a.2 0 > use.getD b.2 0)).toList.map (·.1)
  if run (refutesV sorted) then sorted else tbl

/-- A table entry refuting `L`: certificates for the linear query, else for the extended one
    (the entry marked `xMark`), each cut down to the steps its contradiction uses (`pruneCerts`):
    the kernel replays a step in time linear in the steps before it. -/
def proveRef (L : List (Tm × Bool)) : Option (List (Tm × Bool) × List Typed.Cert) :=
  let q := refuteQuery L
  match Typed.Search.prove q with
  | some cs => some (L, Typed.STy.pruneCerts q cs)
  | none =>
    if needX L then
      let qx := refuteQueryX L
      (Typed.Search.prove qx).map fun cs => (xMark :: L, Typed.STy.pruneCerts qx cs)
    else none

/-- The certificate with the refutations it needs, so the kernel searches nothing. -/
def withTable (cL : Code) (DL : Dom) (eL : Word) (cR : Code) (DR : Dom) (eR : Word) (X : Cert) : Cert :=
  let ls := subsumeRefs ((refutations cL DL eL cR DR eR X).2.map shrinkRef)
  -- each certificate cut down to the steps its contradiction uses (`pruneCerts`, kept only if
  -- the query still checks): the kernel replays a step in time linear in the steps before it
  let tbl := ls.filterMap proveRef
  { X with table := orderByUse tbl (fun ref => checkWith (decArithWith ref) cL DL eL cR DR eR X),
           search := false }

/-- `refutations` with refutations proved by hand taken as they are (not searched, not recorded). -/
unsafe def refutationsHImpl (hs : HandRefs) (cL : Code) (DL : Dom) (eL : Word) (cR : Code)
    (DR : Dom) (eR : Word) (X : Cert) : Bool × List (List (Tm × Bool)) := unsafeBaseIO do
  let r ← IO.mkRef ([] : List (List (Tm × Bool)))
  let ok := checkWith (decH hs (recordRefutation r)) cL DL eL cR DR eR X
  pure (ok, ← r.get)

@[implemented_by refutationsHImpl]
opaque refutationsH (hs : HandRefs) (cL : Code) (DL : Dom) (eL : Word) (cR : Code) (DR : Dom)
    (eR : Word) (X : Cert) : Bool × List (List (Tm × Bool))

/-- `withTable` beside refutations proved by hand (`checkVH`). -/
def withTableH (hs : HandRefs) (cL : Code) (DL : Dom) (eL : Word) (cR : Code) (DR : Dom)
    (eR : Word) (X : Cert) : Cert :=
  let ls := subsumeRefs ((refutationsH hs cL DL eL cR DR eR X).2.map shrinkRef)
  let tbl := ls.filterMap proveRef
  { X with table := orderByUse tbl (fun ref => checkWith (decH hs ref) cL DL eL cR DR eR X),
           search := false }

/-- Propose a certificate; `pre` is kept as given. -/
def infer (cL : Code) (DL : Dom) (eL : Word) (cR : Code) (DR : Dom) (eR : Word) (outs : List Reg)
    (zone : Nat) (pre : List Tm) (uni : Bool → Word → List Tm := fun _ _ => [])
    (table : Bool := true) : Cert × Bool := Id.run do
  let withTable := fun cL DL eL cR DR eR (X : Cert) =>
    if table then withTable cL DL eL cR DR eR X else X
  let lL := loopCands cL DL
  let lR := loopCands cR DR
  let base : Cert := { outs := outs, zone := zone, pre := pre }
  if lL.isEmpty && lR.isEmpty then
    -- no loop: one check, the checker's own
    if check cL DL eL cR DR eR base then
      return (withTable cL DL eL cR DR eR base, true)
    return (base, false)
  -- the unary facts at each candidate point, once
  let memoL := lL.flatten.eraseDups.map fun p => (p, uni false p)
  let memoR := lR.flatten.eraseDups.map fun p => (p, uni true p)
  let mut last := base
  -- the heads first at every ratio, then the other cut points; a choice whose path ends do not
  -- pair up (`endsAlign`) is skipped before its invariants are solved; at most 24 solved
  let tries := loopTries lL lR
  let mut solved := 0
  for (choice, (kL, kR)) in tries do
    if solved ≥ 24 then break
    let cuts0 : List Cut := choice.zipIdx.map fun ((pL, pR), i) =>
      { pcL := pL, pcR := pR, kL := kL, kR := kR, mem := i + 1,
        uniL := ((memoL.find? (·.1 == pL)).map (·.2)).getD [],
        uniR := ((memoR.find? (·.1 == pR)).map (·.2)).getD [] }
    let X0 := { base with cuts := cuts0 }
    if !endsAlign X0 cL DL eL cR DR eR then continue
    solved := solved + 1
    let ss := samples X0 cL DL eL cR DR eR 3 24
    let cuts1 := cuts0.zipIdx.map fun (C, i) =>
      let (rL, rR, sL, sR, vars, bR, ints, rels) := invOf zone (ss.filter (·.cut == i))
      { C with vars := vars, regsL := rL, regsR := rR, slotsL := sL, slotsR := sR, baseR := bR,
               facts := candFacts ints pre
                 (((rL ++ rR).filter fun (q : Reg × Tm) => q.2 != .var q.1.val).map (·.2) ++
                   (sL ++ sR).map (·.2.2)) ++ rels }
    let X1 := { X0 with cuts := cuts1 }
    let X2 := houdini X1 cL DL eL cR DR eR 8
    last := X2
    if checkI cL DL eL cR DR eR X2 then
      -- the oracle accepts: the checker's own procedure decides (minimised if it still checks)
      -- minimised only for the kernel (its proof's cost grows with the certificate)
      let X3 := if table then minimize X2 cL DL eL cR DR eR else X2
      if check cL DL eL cR DR eR X3 then return (withTable cL DL eL cR DR eR X3, true)
      if check cL DL eL cR DR eR X2 then return (withTable cL DL eL cR DR eR X2, true)
  return (last, false)

/-! ## Printing a certificate as Lean -/

def hexW (w : Word) : String := s!"0x{String.ofList (Nat.toDigits 16 w.toNat)}#64"

def ropName : ROp → String := fun o => (reprStr o).replace "NoCompiler.ROp." "."
def tmLean : Tm → String
  | .var i => s!"(.var {i})"
  | .hv s r => s!"(.hv {s} {r})"
  | .lit w => s!"(.lit {hexW w})"
  | .rop op a b => s!"(.rop {reprStr op} {tmLean a} {tmLean b})"
  | .rwop op a b => s!"(.rwop {reprStr op} {tmLean a} {tmLean b})"
  | .uop op a => s!"(.uop {reprStr op} {tmLean a})"
  | .sh op a n => s!"(.sh {reprStr op} {tmLean a} {n})"
  | .shw op a n => s!"(.shw {reprStr op} {tmLean a} {n})"
  | .ld op m a => s!"(.ld {reprStr op} {tmLean m} {tmLean a})"
  | .b2w c => s!"(.b2w {tmLean c})"
  | .blit b => s!"(.blit {b})"
  | .br op a b => s!"(.br {reprStr op} {tmLean a} {tmLean b})"
  | .bnot c => s!"(.bnot {tmLean c})"
  | .ite c a b => s!"(.ite {tmLean c} {tmLean a} {tmLean b})"
  | .mvar j => s!"(.mvar {j})"
  | .st w m a v => s!"(.st {w} {tmLean m} {tmLean a} {tmLean v})"
  | .uf k a b c => s!"(.uf {k} {tmLean a} {tmLean b} {tmLean c})"

def listLean {α : Type} (f : α → String) (xs : List α) : String :=
  "[" ++ ", ".intercalate (xs.map f) ++ "]"

def cutLean (C : Cut) : String :=
  s!"\{ pcL := {hexW C.pcL}, pcR := {hexW C.pcR}, kL := {C.kL}, kR := {C.kR}, vars := {C.vars}, " ++
  (match C.memRight with | none => "" | some m => s!"memRight := some {m}, ") ++
  (if C.keepMemL then "keepMemL := true, " else "") ++
  (if C.keepMemR then "keepMemR := true, " else "") ++
  s!"mem := {C.mem}, regsL := {listLean (fun (q : Reg × Tm) => s!"({q.1.val}, {tmLean q.2})") C.regsL}, " ++
  s!"      regsR := {listLean (fun (q : Reg × Tm) => s!"({q.1.val}, {tmLean q.2})") C.regsR}, " ++
  s!"      facts := {listLean tmLean C.facts}, " ++
  s!"slotsL := {listLean (fun (q : Tm × Nat × Tm) => s!"({tmLean q.1}, {q.2.1}, {tmLean q.2.2})") C.slotsL}, " ++
  s!"slotsR := {listLean (fun (q : Tm × Nat × Tm) => s!"({tmLean q.1}, {q.2.1}, {tmLean q.2.2})") C.slotsR}, baseR := {C.baseR}, " ++
  s!"baseC := {C.baseC}, retL := {C.retL}, stepL := {C.stepL}, stepR := {C.stepR}, " ++
  s!"carry := {listLean (fun (q : Nat × Tm) => s!"({q.1}, {tmLean q.2})") C.carry}, " ++
  s!"uniL := {listLean tmLean C.uniL}, uniR := {listLean tmLean C.uniR} }"

def stepLean : Typed.CStep → String
  | .hyp i => s!"(.hyp {i})"
  | .comb i ki j kj => s!"(.comb {i} {ki} {j} {kj})"
  | .tight i => s!"(.tight {i})"

def tableLean (t : List (List (Tm × Bool) × List Typed.Cert)) : String :=
  listLean (fun (e : List (Tm × Bool) × List Typed.Cert) =>
    s!"({listLean (fun (q : Tm × Bool) => s!"({tmLean q.1}, {q.2})") e.1}, {listLean (listLean stepLean) e.2})") t

def hintLean (h : Hint) : String :=
  s!"\{ lem := {(reprStr h.lem).replace "NoCompiler.Rel.NLemma" ""}, args := {listLean tmLean h.args} }"

def Cert.toLean (X : Cert) : String :=
  s!"\{ outs := {listLean (fun (r : Reg) => toString r.val) X.outs}, zone := {X.zone}, fuel := {X.fuel}, " ++
  s!"search := {X.search}, table := {tableLean X.table}, " ++
  s!"  pre := {listLean tmLean X.pre}, " ++
  (if X.entryMemR = 0 then "" else s!"entryMemR := {X.entryMemR}, ") ++
  (if X.entryZone = 0 then "" else s!"entryZone := {X.entryZone}, ") ++
  (if X.lemmas.isEmpty then "" else s!"lemmas := {listLean hintLean X.lemmas}, ") ++
  s!"  cuts := {listLean cutLean X.cuts} }"

/-! ### The goals of a check, for `prove`'s goal export

Untrusted and for reporting only: the last condition the decision left open (the goal a rejected
check needs), and a watchdog thread that prints each condition still undecided after some
seconds. Either is written as a goal (`HandGoal`) to prove by hand. -/

/-- The last open goal; the goal being decided and when it started (ms, 0: none). -/
structure GoalLog where
  last : IO.Ref (Option (List (Tm × Bool)))
  cur : IO.Ref (Nat × List (Tm × Bool))

def GoalLog.new : IO GoalLog := do
  pure { last := ← IO.mkRef none, cur := ← IO.mkRef (0, []) }

def litsLean (e : List (Tm × Bool)) : String :=
  listLean (fun (q : Tm × Bool) => s!"({tmLean q.1}, {q.2})") e

/-- `dec P c`, with an argument from the log so that the call stays after the log's update. -/
@[noinline] def callDec (dec : Path → Tm → Option Bool) (P : Path) (c : Tm) (_ : Nat) :
    Option Bool := dec P c

@[noinline] unsafe def logDecImpl (g : GoalLog) (dec : Path → Tm → Option Bool) (P : Path)
    (c : Tm) : Option Bool := unsafeBaseIO do
  let t ← IO.monoMsNow
  g.cur.set (t + 1, (c, false) :: P)
  let s ← g.cur.get
  match callDec dec P c s.1 with
  | some b => g.cur.set (0, []); pure (some b)
  | none => g.cur.set (0, []); g.last.set (some ((c, false) :: P)); pure none

@[implemented_by logDecImpl]
opaque logDec (g : GoalLog) (dec : Path → Tm → Option Bool) (P : Path) (c : Tm) : Option Bool

/-- `checkH`, logged. -/
def checkG (hs : HandRefs) (g : GoalLog) (cL : Code) (DL : Dom) (eL : Word) (cR : Code) (DR : Dom)
    (eR : Word) (X : Cert) : Bool :=
  checkWith (logDec g (decH hs (refutesT X.table X.search))) cL DL eL cR DR eR X

/-- Print (`REL slow SECS LITS`) each goal still undecided after `secs` seconds, until `stop`. -/
partial def watchGoals (g : GoalLog) (secs : Nat) (stop : IO.Ref Bool) (seen : Nat := 0) :
    IO Unit := do
  if (← stop.get) then return
  IO.sleep 500
  let (t, e) ← g.cur.get
  let now ← IO.monoMsNow
  if t != 0 && t != seen && now + 1 - t > secs * 1000 then
    IO.println s!"REL slow {secs} {litsLean e}"
    (← IO.getStdout).flush
    watchGoals g secs stop t
  else
    watchGoals g secs stop seen

/-! ## Explaining a rejection -/

def showPc : Option Word → String
  | some p => s!"0x{String.ofList (Nat.toDigits 16 p.toNat)}"
  | none => "return"

/-- Why the checker rejects: the first failing segment and pair, in words. -/
def explain (cL : Code) (DL : Dom) (eL : Word) (cR : Code) (DR : Dom) (eR : Word) (X : Cert) :
    List String := Id.run do
  -- the decision the checker uses: with the certificate's lemma hints
  let decArith := decLem X.lemmas decArith
  let mut out : List String := []
  for C in X.cuts do
    if !C.wf then out := out ++ [s!"cut {showPc (some C.pcL)}~{showPc (some C.pcR)}: ill-formed (variables below 32 or hv terms)"]
  let starts := ("entry", entrySide eL, X.rightEntryZ eR, factsPath X.pre, true, true,
      ([] : List (Nat × Tm))) ::
    X.cuts.map fun C => (s!"cut {showPc (some C.pcL)}~{showPc (some C.pcR)}",
      cutSide false C.pcLo C.regsL C.slotsL C.mem, cutSide true (some C.pcR) C.regsR C.slotsR C.rightMemory,
      factsPath (C.facts ++ C.uniFacts), C.stepL, C.stepR, C.carry)
  for (nm, σL, σR, P, sl, sr, cr) in starts do
    match Gen.sideRun Lowered.isa (Gen.cfgL Lowered.isa decArith X cL DL) X.fuel sl σL P with
    | none => out := out ++ [s!"{nm}: left exploration failed (unsupported instruction, jump out of the function, or fuel)"]
    | some outsL =>
      for oL in outsL do
        match Gen.sideRun Lowered.isa (Gen.cfgR Lowered.isa decArith X cR DR) X.fuel sr σR oL.2 with
        | none => out := out ++ [s!"{nm}: right exploration failed after left end {showPc oL.1.pc}"]
        | some outsR =>
          for oR in outsR do
            if !Gen.checkPair Lowered.isa decArith [] X cr oL.1 oR.1 oR.2 then
              let what := match oL.1.pc, oR.1.pc with
                | none, none =>
                  let bad := X.outs.filter fun (r : Reg) =>
                    !eqUnder decArith 4 oR.2 (oL.1.get r) (oR.1.get r)
                  let mem := memEq (eqUnder decArith 4 oR.2) (some X.zone) oL.1.mem oR.1.mem
                  let terms := bad.map fun (r : Reg) =>
                    s!"x{r.val}: left {tmLean (norm (simpP decArith oR.2 (oL.1.get r)))} right {tmLean (norm (simpP decArith oR.2 (oR.1.get r)))}"
                  s!"both return; differing result registers {bad.map (fun (r : Reg) => r.val)}; memory equal: {mem}; {"; ".intercalate terms}; path {listLean (fun (q : Tm × Bool) => s!"{tmLean q.1}={q.2}") oR.2}"
                | some _, some _ =>
                  match X.cuts.find? (fun (C : Cut) => some C.pcL == oL.1.pc && some C.pcR == oR.1.pc) with
                  | none => "the two sides stop at points that are not a cut pair"
                  | some C =>
                    let θ := Gen.pin C cr oL.1 oR.1
                    let bl := C.regsL.filter fun (q : Reg × Tm) => !eqUnder decArith 4 oR.2 (substUsing θ (C.memories oL.1 oR.1) q.2) (oL.1.get q.1)
                    let br := C.regsR.filter fun (q : Reg × Tm) => !eqUnder decArith 4 oR.2 (substUsing θ (C.memories oL.1 oR.1) q.2) (oR.1.get q.1)
                    let bf := C.facts.filter fun (f : Tm) => decArith oR.2 (norm (substUsing θ (C.memories oL.1 oR.1) f)) != some true
                    s!"invariant fails: left regs {bl.map (fun (q : Reg × Tm) => q.1.val)}, right regs {br.map (fun (q : Reg × Tm) => q.1.val)}, facts {bf.length}, memory: left {memEq (eqUnder decArith 4 oR.2) none (substUsing θ (C.memories oL.1 oR.1) C.memL) oL.1.mem} right {memEq (eqUnder decArith 4 oR.2) none (substUsing θ (C.memories oL.1 oR.1) C.memR) oR.1.mem}"
                | _, _ => "one side returns while the other reaches a cut"
              out := out ++ [s!"{nm}: left end {showPc oL.1.pc}, right end {showPc oR.1.pc}: {what}"]
  return out

end NoCompiler.Rel
