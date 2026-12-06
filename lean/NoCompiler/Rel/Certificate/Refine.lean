import NoCompiler.Rel.Certificate.Infer

/-
Block-level certificates (untrusted): from a certificate whose cuts are the loops' points, one
whose every segment is one basic block of one side.

Each segment of the given certificate (from the entry or a cut, to a cut or the return) is split
into product nodes: first the left side block by block while the right one waits (`stepR :=
false`), then the right side block by block while the left one waits at its end (`stepL :=
false`, or `retL` when it has returned). A node's invariant is the merge of the states that reach
it: equal values as they are, differing ones as conditionals on the path literals that separate
them (`ite`), the literals common to all paths as facts. The values of the segment's start (its
variables and start registers) are kept as variables of every node of the segment (`carry`).
The kernel then checks one block per edge instead of every path of the segment.
-/
namespace NoCompiler.Rel

/-- Block leaders: targets of branches and jumps and the instructions after them. -/
def leaders (c : Code) (D : Dom) : List Word :=
  ((domPcs D).flatMap fun pc => match c.instr pc with
    | some (.branch _ _ _ off) => [pc + off.signExtend 64, pc + 4]
    | some (.jal _ off) => [pc + off.signExtend 64, pc + 4]
    | some (.jalr ..) => [pc + 4]
    | _ => []).filter (D.mem ·) |>.eraseDups

/-- The leaders the block at `p` can go to (`none`: it leaves the function). -/
def blockSuccs (c : Code) (D : Dom) (ls : List Word) (p : Word) : List (Option Word) :=
  let rec go : Nat → Word → List (Option Word)
    | 0, _ => []
    | n + 1, pc =>
      match c.instr pc with
      | some (.branch _ _ _ off) => [some (pc + off.signExtend 64), some (pc + 4)]
      | some (.jal _ off) => [some (pc + off.signExtend 64)]
      | some (.jalr ..) => [none]
      | some _ => if ls.contains (pc + 4) then [some (pc + 4)] else go n (pc + 4)
      | none => []
  go 4096 p

/-- The leaders reachable from `s` without passing an end, in topological order (`s` first). -/
def topo (c : Code) (D : Dom) (ls : List Word) (ends : List Word) (ss : List Word) : List Word := Id.run do
  let mut order : List Word := []
  let mut seen : List Word := []
  -- iterative DFS with an explicit stack of (node, expanded?)
  let mut stack : List (Word × Bool) := ss.map (·, false)
  for _ in [0:100000] do
    match stack with
    | [] => break
    | (p, true) :: rest => stack := rest; order := p :: order
    | (p, false) :: rest =>
      if seen.contains p then stack := rest else
      seen := p :: seen
      let succs := (blockSuccs c D ls p).filterMap id |>.filter fun q =>
        D.mem q && !ends.contains q
      stack := succs.map (·, false) ++ (p, true) :: rest
  return order

/-! ## Merging states -/

def commonLits (ps : List Path) : Path :=
  match ps with
  | [] => []
  | p :: rest => p.filter fun q => rest.all (·.contains q)

/-- One term for all the items: equal ones, or a conditional on a literal that splits them. -/
def dtree : Nat → List (Path × Tm) → Option Tm
  | 0, _ => none
  | _, [] => none
  | fuel + 1, (P0, t) :: rest =>
    let items := (P0, t) :: rest
    if items.all (·.2 == t) then some t else
    let cands := (items.flatMap (·.1)).eraseDups
    match cands.find? (fun q => items.all (fun it => it.1.any (·.1 == q.1)) &&
        items.any (fun it => it.1.contains (q.1, !q.2))) with
    | none => none
    | some (a, b) =>
      let pos := items.filter (·.1.contains (a, b))
      let neg := items.filter (!·.1.contains (a, b))
      match dtree fuel pos, dtree fuel neg with
      | some tp, some tn => some (norm (if b then .ite a tp tn else .ite a tn tp))
      | _, _ => none

/-- The stores of a memory term with their values. -/
def storesV : Tm → List (Tm × Nat × Tm)
  | .st w m a v => (a, w, v) :: storesV m
  | _ => []

/-- One side's merged state: all registers, and the stores above the common memory. -/
def mergeSide (items : List (Side × Path)) (mv : Nat) :
    Option (List (Reg × Tm) × List (Tm × Nat × Tm)) := do
  let regs : List Reg := (List.finRange 32).filter (·.val ≠ 0)
  let rs ← regs.mapM fun r => do
    let t ← dtree 32 (items.map fun (σ, P) => (P, norm (σ.get r)))
    pure (r, t)
  let sts := items.map fun (σ, _) => storesV σ.mem
  match items with
  | [] => none
  | (σ0, _) :: _ =>
    if !(items.all fun (σ, _) => base σ.mem == .mvar mv) then none
    let shape := (storesV σ0.mem).map fun (a, w, _) => (norm a, w)
    if !(sts.all fun s => s.map (fun (a, w, _) => (norm a, w)) == shape) then none
    let vals ← (List.range shape.length).mapM fun i =>
      dtree 32 ((items.zip sts).map fun ((_, P), s) => (P, norm ((s.getD i default).2.2)))
    pure (rs, (shape.zip vals).map fun ((a, w), v) => (a, w, v))

instance : Inhabited (Tm × Nat × Tm) := ⟨(.lit 0, 0, .lit 0)⟩

/-! ## The vocabulary of a segment -/

/-- Ghost variables standing for a segment's start values: its variables and start registers. -/
def ghostOfVar (gb v : Nat) : Nat := gb + v
def ghostOfHv (gb : Nat) (s : Bool) (r : Nat) : Nat := gb + 400 + (if s then 32 else 0) + r

/-- Write a term of the segment start's vocabulary with ghosts. -/
def toGhost (gb : Nat) (vars : List Nat) : Tm → Tm
  | .var i => if vars.contains i then .var (ghostOfVar gb i) else .var i
  | .hv s r => .var (ghostOfHv gb s r)
  | .rop op a b => .rop op (toGhost gb vars a) (toGhost gb vars b)
  | .rwop op a b => .rwop op (toGhost gb vars a) (toGhost gb vars b)
  | .uop op a => .uop op (toGhost gb vars a)
  | .sh op a n => .sh op (toGhost gb vars a) n
  | .shw op a n => .shw op (toGhost gb vars a) n
  | .ld op m a => .ld op (toGhost gb vars m) (toGhost gb vars a)
  | .b2w c => .b2w (toGhost gb vars c)
  | .br op a b => .br op (toGhost gb vars a) (toGhost gb vars b)
  | .bnot c => .bnot (toGhost gb vars c)
  | .ite c a b => .ite (toGhost gb vars c) (toGhost gb vars a) (toGhost gb vars b)
  | .st w m a v => .st w (toGhost gb vars m) (toGhost gb vars a) (toGhost gb vars v)
  | t => t

def ghostCarry (gb : Nat) (vars : List Nat) : List (Nat × Tm) :=
  vars.map (fun v => (ghostOfVar gb v, .var v)) ++
    (List.range 32).flatMap fun r => [(ghostOfHv gb false r, .hv false r), (ghostOfHv gb true r, .hv true r)]

/-- Variables (at or above 32) a term mentions. -/
def varsOf : Tm → List Nat
  | .var i => if 32 ≤ i then [i] else []
  | .rop _ a b | .rwop _ a b | .br _ a b | .ld _ a b => varsOf a ++ varsOf b
  | .uop _ a | .sh _ a _ | .shw _ a _ | .b2w a | .bnot a => varsOf a
  | .ite c a b | .st _ c a b => varsOf c ++ varsOf a ++ varsOf b
  | _ => []

/-! ## Building the nodes -/

structure Item where
  L : Side
  R : Side
  P : Path

/-- A product node from the items that reach it. -/
def mkNode (key : Option Word × Word) (pcLdefault : Word) (mv : Nat) (items : List Item)
    (stepL stepR : Bool) : Option Cut := do
  let (rL, sL) ← mergeSide (items.map fun it => (it.L, it.P)) mv
  let (rR, sR) ← mergeSide (items.map fun it => (it.R, it.P)) mv
  let facts := commonLits (items.map (·.P))
  let fts : List Tm := facts.map fun (a, b) => if b then a else .bnot a
  let all := (rL ++ rR).map (·.2) ++ (sL ++ sR).flatMap (fun (a, _, v) => [a, v]) ++ fts
  if !(all.all noHv) then none
  let vars := (all.flatMap varsOf).eraseDups
  pure { pcL := key.1.getD pcLdefault, pcR := key.2, retL := key.1.isNone, vars := vars, mem := mv,
         regsL := rL, regsR := rR, slotsL := sL, slotsR := sR, facts := fts, baseC := true,
         stepL := stepL, stepR := stepR, carry := vars.map fun v => (v, .var v) }

/-- One block of a side from a node (`explore` stopping at the leaders). -/
def stepBlock (c : Code) (D : Dom) (ls : List Word) (σ : Side) (P : Path) :
    Option (List (Side × Path)) :=
  Gen.explore Lowered.isa ⟨c, D, Lowered.isa.inDom, ls.map (·, 1), decInfer, resolveP decInfer⟩ 4096 [] σ P

/-- The start state of a node, as the kernel will take it. -/
def nodeStart (C : Cut) : Item :=
  ⟨cutSide false C.pcLo C.regsL C.slotsL C.mem, cutSide true (some C.pcR) C.regsR C.slotsR C.rightMemory,
   factsPath (C.facts ++ C.uniFacts)⟩

def mapSide (f : Tm → Tm) (σ : Side) : Side := ⟨σ.pc, fun r => f (σ.regs r), f σ.mem⟩
def mapItem (f : Tm → Tm) (it : Item) : Item :=
  ⟨mapSide f it.L, mapSide f it.R, it.P.map fun (a, b) => (f a, b)⟩

/-- Group items by position. -/
def groupBy {α : Type} [BEq α] (xs : List (α × List Item)) : List (α × List Item) :=
  (xs.map (·.1)).eraseDups.map fun k => (k, (xs.filter (·.1 == k)).flatMap (·.2))

/-- Walk one side (`side`: false left, true right) block by block from the start items, the other
    side waiting at `wait`. The start is an existing cut (`startIsNode`, its outcomes rewritten
    into the ghosts by `f`) or a new node. Returns the new nodes and the items at the side's
    segment ends (`ends`) or its return. -/
def phase (side : Bool) (c : Code) (D : Dom) (ls ends : List Word) (wait : Option Word) (mv : Nat)
    (starts : List (Word × List Item)) (startIsNode : Bool) (f : Tm → Tm) :
    Option (List Cut × List (Option Word × List Item)) := Id.run do
  let start := (starts.head?.map (·.1)).getD 0
  let order := topo c D ls ends (starts.map (·.1))
  let mut pending : List (Word × List Item) := starts
  let mut nodes : List Cut := []
  let mut finals : List (Option Word × List Item) := []
  for p in order do
    let items := (pending.filter (·.1 == p)).flatMap (·.2)
    if items.isEmpty then continue
    let fromStart := p == start && startIsNode
    let src : List Item ←
      if fromStart then pure items else
        let key : Option Word × Word := if side then (wait, p) else (some p, wait.getD 0)
        match mkNode key 0 mv items (!side) side with
        | none => return none
        | some C => nodes := nodes ++ [C]; pure [nodeStart C]
    for it in src do
      let σ := if side then it.R else it.L
      match stepBlock c D ls σ it.P with
      | none => return none
      | some outs =>
        for (σ', P') in outs do
          let it' := if side then { it with R := σ', P := P' } else { it with L := σ', P := P' }
          let it' := if fromStart then mapItem f it' else it'
          match σ'.pc with
          | some q =>
            if ends.contains q then finals := finals ++ [(some q, [it'])]
            else pending := pending ++ [(q, [it'])]
          | none => finals := finals ++ [(none, [it'])]
  return some (nodes, finals)

/-- The right phase from every end of a left phase: the right side block by block, the left one
    waiting where its phase ended. -/
def rightPhases (cR : Code) (DR : Dom) (lsR endsR : List Word) (mv : Nat) (startR : Word)
    (finalsL : List (Option Word × List Item)) : Option (List Cut) := do
  let groups := groupBy finalsL
  let ns ← groups.mapM fun (pE, items) => do
    match pE with
    | none =>
      -- the left side has returned: one node, the right side runs to its end from there
      let C ← mkNode (none, startR) 0 mv items false true
      pure [C]
    | some _ =>
      let (nodes, _) ← phase true cR DR lsR endsR pE mv [(startR, items)] false id
      pure nodes
  pure ns.flatten

/-- The nodes of one segment, from the items at its start node: the start node steps the left
    side one block and the right side one instruction (so that no later node of the segment sits
    at the start's pair of pcs); then, for each position of the right side, the left side block
    by block, then the right side block by block. `f` rewrites the first outcomes into the
    segment's ghosts. -/
def segNodes (cL : Code) (DL : Dom) (lsL endsL : List Word) (cR : Code) (DR : Dom)
    (lsR endsR : List Word) (mv : Nat) (items : List Item) (f : Tm → Tm) : Option (List Cut) := do
  let firsts ← items.mapM fun it => do
    let outsL ← stepBlock cL DL lsL it.L it.P
    let r ← outsL.mapM fun (σL, PL) => do
      let outsR ← stepBlock cR DR (domPcs DR) it.R PL
      pure (outsR.map fun (σR, PR) => (σL.pc, σR.pc, mapItem f (Item.mk σL σR PR)))
    pure r.flatten
  let all := firsts.flatten
  let rposs := (all.filterMap (·.2.1)).eraseDups
  let ns : List (List Cut) ← rposs.mapM fun pR => do
    let here := all.filter (·.2.1 == some pR)
    let lstarts : List (Word × List Item) := here.filterMap fun (a, _, it) =>
      match a with
      | some pL => if endsL.contains pL then none else some (pL, [it])
      | none => none
    let lends : List (Option Word × List Item) := here.filterMap fun (a, _, it) =>
      match a with
      | some pL => if endsL.contains pL then some (some pL, [it]) else none
      | none => some (none, [it])
    let (nodesL, finalsL) ←
      if lstarts.isEmpty then pure ([], []) else
        phase false cL DL lsL endsL (some pR) mv (groupBy lstarts) false id
    let nodesR ← rightPhases cR DR lsR endsR mv pR (finalsL ++ lends)
    pure (nodesL ++ nodesR)
  pure ns.flatten

/-- Split every segment of a certificate into blocks (`none` when the split does not apply:
    unrolled cuts, or two nodes at the same pair of pcs). -/
def refineCert (cL : Code) (DL : Dom) (eL : Word) (cR : Code) (DR : Dom) (eR : Word) (X : Cert) :
    Option Cert := do
  if X.entryMemR != 0 || !(X.cuts.all fun C => C.kL == 1 && C.kR == 1 && C.memRight.isNone) then none
  let lsL := leaders cL DL
  let lsR := leaders cR DR
  let endsL := X.cuts.map (·.pcL)
  let endsR := X.cuts.map (·.pcR)
  let parts ← X.cuts.zipIdx.mapM fun (C, k) => do
    let gb := 1000 * (k + 1)
    let nodes ← segNodes cL DL lsL endsL cR DR lsR endsR C.mem [nodeStart C] (toGhost gb C.vars)
    pure ({ C with carry := ghostCarry gb C.vars }, nodes)
  let e0 : Item := ⟨entrySide eL, entrySide eR, factsPath X.pre⟩
  let entryNodes ← segNodes cL DL lsL endsL cR DR lsR endsR 0 [e0] id
  let cuts := parts.map (·.1) ++ parts.flatMap (·.2) ++ entryNodes
  let keys := cuts.map fun C => (C.retL, if C.retL then 0 else C.pcL, C.pcR)
  if keys.eraseDups.length != keys.length then none
  pure { X with cuts := cuts }

/-- `infer`, then the block-level certificate when it checks (else the segment-level one).
    The flag says which one is returned. -/
def inferBlocks (cL : Code) (DL : Dom) (eL : Word) (cR : Code) (DR : Dom) (eR : Word)
    (outs : List Reg) (zone : Nat) (pre : List Tm)
    (uni : Bool → Word → List Tm := fun _ _ => []) (blocks : Bool := true) (table : Bool := true) :
    Cert × Bool × Bool :=
  -- without the unary facts first (each one is a literal on every path of its segment)
  let (X0, ok0) := infer cL DL eL cR DR eR outs zone pre (table := table)
  let (X, ok) := if ok0 then (X0, ok0) else infer cL DL eL cR DR eR outs zone pre uni table
  if !blocks then (X, ok, false) else
  -- blocks pay off only when a segment has many paths (each node costs a check of its own)
  if (pathCount X cL DL eL cR DR eR).1 ≤ 8 then (X, ok, false) else
  if !ok then (X, false, false) else
  match refineCert cL DL eL cR DR eR { X with table := [], search := true } with
  | none => (X, true, false)
  | some X1 =>
    if !check cL DL eL cR DR eR X1 then (X, true, false) else
    let X2 := if table then withTable cL DL eL cR DR eR X1 else X1
    (X2, true, true)

end NoCompiler.Rel
