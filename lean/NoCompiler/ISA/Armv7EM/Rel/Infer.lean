import NoCompiler.ISA.Armv7EM.Rel.Main
import NoCompiler.Rel.Certificate.Infer

/-!
Certificate inference for ARMv7E-M / Thumb-2 pairs (untrusted: it only proposes;
`Armv7em.Rel.check` / `Armv7em.Rel.checkV` decides).

Follows `NoCompiler/A64/Rel/Infer.lean` and `NoCompiler/Rel/Infer.lean`: cut points at loop
heads discovered by scanning mixed-width 16-bit/32-bit Thumb-2 instructions in each code domain,
symbolic samples, affine invariants over `r0..r14` and stack slots, Houdini for inductive facts,
minimization, and refutation tables for the kernel.
-/
namespace NoCompiler.Armv7em.Rel
open NoCompiler NoCompiler.Rel

/-- The check inference runs on its candidates (arithmetic by the SMT oracle). -/
def checkI (prof : Profile) (cL : Code) (DL : Dom32) (eL : Addr32)
    (cR : Code) (DR : Dom32) (eR : Addr32) (X : Cert) : Bool :=
  Rel.Gen.checkWith (isa prof) decInfer keepRegs cL DL (eL.zeroExtend 64)
    cR DR (eR.zeroExtend 64) X

/-- Scan mixed-width 16-bit/32-bit Thumb-2 instruction boundaries inside a 32-bit code domain. -/
def domPcs32 (c : Code) (D : Dom32) : List Addr32 := Id.run do
  let mut pcs : List Addr32 := []
  for (base, len) in D do
    let mut off : Nat := 0
    while off < len do
      let pc := base + BitVec.ofNat 32 off
      pcs := pcs ++ [pc]
      let step := match c.fetch16 pc with
        | some hw => if hw.toNat ≥ 0xE800 then 4 else 2
        | none => 2
      off := off + step
  return pcs

/-- Direct branch target and instruction byte width at `pc`. -/
def branchTarget (c : Code) (pc : Addr32) : Option (Addr32 × Nat) :=
  match c.instr pc with
  | some (.b imm w) | some (.bCond _ imm w) =>
    some ((pc + 4#32) + BitVec.ofInt 32 imm, w)
  | some (.cbz _ _ imm) =>
    some ((pc + 4#32) + BitVec.ofNat 32 imm, 2)
  | _ => none

/-- Candidate loop-cut addresses (as zero-extended 64-bit `Word`s for `Cert.cuts`). -/
def loopCands (c : Code) (D : Dom32) : List (List Word) :=
  let pcs := domPcs32 c D
  let leaders := (pcs.flatMap fun pc => match branchTarget c pc with
    | some (t, w) => [t, pc + BitVec.ofNat 32 w]
    | none => []).eraseDups
  let backs := pcs.filterMap fun pc => match branchTarget c pc with
    | some (t, _) => if t.toNat ≤ pc.toNat ∧ D.mem t then some (t, pc) else none
    | none => none
  let heads := (backs.map (·.1)).eraseDups.toArray.qsort (fun a b => a.toNat < b.toNat) |>.toList
  heads.map fun h =>
    let last := (backs.filter (·.1 == h)).foldl (fun m b => if m.toNat < b.2.toNat then b.2 else m) h
    let pts := h :: ((leaders.filter fun l => h.toNat < l.toNat ∧ l.toNat ≤ last.toNat ∧ D.mem l).toArray.qsort
      (fun a b => a.toNat < b.toNat)).toList
    pts.map (·.zeroExtend 64)

/-- The pairs of path ends of one segment (as the checker explores them). -/
def segEnds (prof : Profile) (X : Cert) (cL : Code) (DL : Dom32) (cR : Code) (DR : Dom32)
    (σL σR : Side) (P : Path) (stL stR : Bool := true) : Option (List (Side × Side × Path)) := do
  let outsL ← Rel.Gen.sideRun (isa prof) (Rel.Gen.cfgL (isa prof) decInfer X cL DL) X.fuel stL σL P
  let ps ← outsL.mapM fun oL => do
    let outsR ← Rel.Gen.sideRun (isa prof) (Rel.Gen.cfgR (isa prof) decInfer X cR DR) X.fuel stR σR oL.2
    pure (outsR.map fun oR => (oL.1, oR.1, oR.2))
  pure ps.flatten

def samples (prof : Profile) (X : Cert) (cL : Code) (DL : Dom32) (eL : Addr32)
    (cR : Code) (DR : Dom32) (eR : Addr32) (rounds cap : Nat) : List Sample := Id.run do
  let toS := fun (e : Side × Side × Path) => (cutIdx X e.1 e.2.1).map fun i => Sample.mk i e.1 e.2.1 e.2.2
  let first := ((segEnds prof X cL DL cR DR (entrySide (eL.zeroExtend 64))
    (X.rightEntry (eR.zeroExtend 64)) (factsPath X.pre)).getD []).filterMap toS
  let mut all := first
  let mut front := first
  for _ in [0:rounds] do
    let next := front.flatMap fun s =>
      ((segEnds prof X cL DL cR DR s.L s.R s.P).getD []).filterMap toS
    all := all ++ next
    front := next
    if all.length ≥ cap then break
  return all.take cap

/-- An observable's value in a sample (`r0..r14` or a stack slot). -/
def obsValue (P : Path) (σ : Side) : Obsv → Tm
  | .reg r => norm (simpP decInfer P (Rel.Gen.get σ r.val))
  | .slot a w => norm (simpP decInfer P (nf (.ld (ldOfWidth w) σ.mem a)))

/-- Strip an outer 32-bit zero-extension mask (`& 0xFFFFFFFF`) when matching stack-slot offsets. -/
def stripMask32 : Tm → Tm
  | .rop .and (.lit 0xFFFFFFFF#64) a => a
  | .rop .and a (.lit 0xFFFFFFFF#64) => a
  | a => a

/-- The stack slots one side stores to (in the zone below entry `sp`), matching both unmasked
    and 32-bit masked Thumb-2 stack addresses (`(sp - k) & 0xFFFFFFFF`). -/
def slotsOf (prof : Profile) (zone : Nat) (ms : List Tm) : List (Tm × Nat) :=
  (ms.flatMap fun m => (stores m).filterMap fun (a, w) =>
    let a := norm a
    if zone > 0 && Rel.Gen.inZone (isa prof) zone (stripMask32 a) w then some (a, w) else none).eraseDups

/-- All 15 Thumb-2 core registers (`r0..r14`) embedded in `NoCompiler.Reg`. -/
def thumbRegs : List NoCompiler.Reg :=
  (List.finRange 15).map fun r => ⟨r.val, by omega⟩

/-- A 32-bit value from a relation found over low words (`strip32`): the term with the mask,
    unless it is a variable (a 32-bit cut value) or a word literal. -/
def lowMask : Tm → Tm
  | .var v => .var v
  | t => .rop .and t (.lit 0xffffffff)

/-- The invariant at a cut from its samples (Thumb-2 registers `r0..r14` and stack slots). -/
def invOf (prof : Profile) (zone : Nat) (ss : List Sample) :
    List (NoCompiler.Reg × Tm) × List (NoCompiler.Reg × Tm) × List (Tm × Nat × Tm) ×
      List (Tm × Nat × Tm) × List Nat × Bool × List Nat :=
  Id.run do
  let stL := slotsOf prof zone (ss.map (·.L.mem))
  let stR := slotsOf prof zone (ss.map (·.R.mem))
  let baseR := stR.isEmpty && !stL.isEmpty
  let slots := (stL ++ stR).eraseDups
  let obs : List (Obsv × Nat × Nat) :=
    thumbRegs.map (fun r => (.reg r, 32 + r.val, 64 + r.val)) ++
      slots.zipIdx.map fun ((a, w), i) => (.slot a w, 96 + i, 160 + i)
  let valsL := fun (o : Obsv) => ss.map fun s => obsValue s.P s.L o
  let valsR := fun (o : Obsv) => ss.map fun s => obsValue s.P s.R o
  let constant := fun (vs : List Tm) => match vs with
    | [] => none
    | v :: rest => if rest.all (· == v) && noHv v && v.isW then some v else none
  let fresh := obs.filter fun o => (constant (valsL o.1)).isNone
  -- linear forms of the low words: offset pointers and negated counters are linear modulo 2^32
  let linsL := fun (o : Obsv) => (valsL o).map fun v => strip32 (lin v)
  let mut indep := fresh
  let mut deps : List (Nat × Tm) := []
  for o in fresh do
    let others := indep.erase o
    match affine (others.map (linsL ·.1)) (linsL o.1) with
    | some (cs, D) =>
      indep := others
      deps := deps ++ [(o.2.1, lowMask (combo (others.map (·.2.1)) cs D))]
    | none => pure ()
  deps := deps.map fun (v, e) =>
    match (fresh.find? (·.2.1 == v)) with
    | some o => match affine (indep.map (linsL ·.1)) (linsL o.1) with
      | some (cs, D) => (v, lowMask (combo (indep.map (·.2.1)) cs D))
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
  for o in obs do
    let vs := valsR o.1
    match constant vs with
    | some v => exprsR := exprsR ++ [v]
    | none =>
      match affine basis (vs.map fun v => strip32 (lin v)) with
      | some (cs, D) => exprsR := exprsR ++ [lowMask (combo (indep.map (·.2.1)) cs D)]
      | none => exprsR := exprsR ++ [.var o.2.2]; vars := vars ++ [o.2.2]
  let both := obs.zip exprsR
  let rL := both.filterMap fun (o, _) => match o.1 with | .reg r => some (r, exprL o) | _ => none
  let rR := both.filterMap fun (o, e) => match o.1 with | .reg r => some (r, e) | _ => none
  let sL := if stL.isEmpty then [] else
    both.filterMap fun (o, _) => match o.1 with | .slot a w => some (a, w, exprL o) | _ => none
  let sR := if stR.isEmpty then [] else
    both.filterMap fun (o, e) => match o.1 with | .slot a w => some (a, w, e) | _ => none
  let counter := fun (vs : List Tm) => vs.all fun v => (lin v).ts.all fun (_, a) =>
    match a with | .var i => i < 15 | _ => false
  let ints := (indep.filter fun o => counter (valsL o.1)).map (·.2.1)
  return (rL, rR, sL, sR, vars, baseR, ints)

/-- The entry registers (other than `sp` = 13 and `lr` = 14) a list of terms mentions. -/
def entryVars (ts : List Tm) : List Tm :=
  (ts.flatMap fun t => (lin t).ts.map (·.2) ++ [t]).filter (fun t =>
    match t with | .var i => i < 13 | _ => false) |>.eraseDups

def candFacts (vars : List Nat) (pre : List Tm) (inv : List Tm) : List Tm :=
  let args := entryVars (inv ++ pre.flatMap fun f => (opsOf (litOf (norm f))))
  let vs : List Tm := vars.map Tm.var
  let others := (vs ++ args).eraseDups
  pre ++ vs.map (fun x => .bnot (.br .beq x (.lit 0))) ++
    vs.flatMap (fun x => others.filterMap fun y => if x == y then none else
      some (.bnot (.br .bltu y x))) ++
    vs.map (fun x => .bnot (.br .blt x (.lit 0))) ++
    vs.flatMap (fun x => others.filterMap fun y => if x == y then none else
      some (.br .blt x y))

/-- Every arrival at a cut, with the cut's valuation of the variables. -/
def arrivals (prof : Profile) (X : Cert) (cL : Code) (DL : Dom32) (eL : Addr32)
    (cR : Code) (DR : Dom32) (eR : Addr32) :
    List (Nat × Side × Side × Path × List (Nat × Tm)) :=
  let starts := (entrySide (eL.zeroExtend 64), X.rightEntry (eR.zeroExtend 64),
      factsPath X.pre, true, true, ([] : List (Nat × Tm))) ::
    X.cuts.map fun C => (cutSide false C.pcLo C.regsL C.slotsL C.mem,
      cutSide true (some C.pcR) C.regsR C.slotsR C.rightMemory, factsPath C.facts, C.stepL, C.stepR, C.carry)
  starts.flatMap fun (σL, σR, P, sl, sr, cr) =>
    ((segEnds prof X cL DL cR DR σL σR P sl sr).getD []).filterMap fun (a, b, Q) =>
      (cutIdx X a b).map fun i => (i, a, b, Q, cr)

def houdini1 (prof : Profile) (X : Cert) (cL : Code) (DL : Dom32) (eL : Addr32)
    (cR : Code) (DR : Dom32) (eR : Addr32) : Cert :=
  let arr := arrivals prof X cL DL eL cR DR eR
  { X with cuts := X.cuts.zipIdx.map fun (C, i) =>
      let here := arr.filter (·.1 == i)
      { C with facts := C.facts.filter fun f => here.all fun (_, σL, σR, P, cr) =>
          decInfer P (norm (substUsing (Rel.Gen.pin C cr σL σR) (C.memories σL σR) f)) == some true } }

def houdini (prof : Profile) (X : Cert) (cL : Code) (DL : Dom32) (eL : Addr32)
    (cR : Code) (DR : Dom32) (eR : Addr32) : Nat → Cert
  | 0 => X
  | n + 1 =>
    if X.cuts.all (·.facts.isEmpty) then X else
    let Y := houdini1 prof X cL DL eL cR DR eR
    if Y.cuts.map (·.facts.length) == X.cuts.map (·.facts.length) then Y
    else houdini prof Y cL DL eL cR DR eR n

def minimize (prof : Profile) (X : Cert) (cL : Code) (DL : Dom32) (eL : Addr32)
    (cR : Code) (DR : Dom32) (eR : Addr32) : Cert := Id.run do
  let ok := fun (Z : Cert) => checkI prof cL DL eL cR DR eR Z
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
  for f in Y.pre.reverse do
    let Z := { Y with pre := Y.pre.erase f }
    if ok Z then Y := Z
  return Y

/-! ## Refutation certificates for the kernel -/

unsafe def refutationsImpl (prof : Profile) (cL : Code) (DL : Dom32) (eL : Addr32)
    (cR : Code) (DR : Dom32) (eR : Addr32) (X : Cert) :
    Bool × List (List (Tm × Bool)) := unsafeBaseIO do
  let r ← IO.mkRef ([] : List (List (Tm × Bool)))
  let ok := Rel.Gen.checkWith (isa prof) (decArithWith (recordRefutation r)) keepRegs
    cL DL (eL.zeroExtend 64) cR DR (eR.zeroExtend 64) X
  if ok then
    let ls ← r.get
    pure (true, ls)
  else
    let ls ← r.get
    pure (false, ls)

@[implemented_by refutationsImpl]
opaque refutations (prof : Profile) (cL : Code) (DL : Dom32) (eL : Addr32)
    (cR : Code) (DR : Dom32) (eR : Addr32) (X : Cert) : Bool × List (List (Tm × Bool))

def withTable (prof : Profile) (cL : Code) (DL : Dom32) (eL : Addr32)
    (cR : Code) (DR : Dom32) (eR : Addr32) (X : Cert) : Cert :=
  let ls := subsumeRefs ((refutations prof cL DL eL cR DR eR X).2.map shrinkRef)
  let tbl := ls.filterMap proveRef
  { X with table := orderByUse tbl
             (fun ref => Rel.Gen.checkWith (isa prof) (decArithWith ref) keepRegs
               cL DL (eL.zeroExtend 64) cR DR (eR.zeroExtend 64) X),
           search := false }

/-- The invariants of the cuts of `X0` from samples, non-inductive facts dropped. -/
def propose (prof : Profile) (cL : Code) (DL : Dom32) (eL : Addr32)
    (cR : Code) (DR : Dom32) (eR : Addr32) (X0 : Cert) : Cert :=
  let ss := samples prof X0 cL DL eL cR DR eR 3 24
  let cuts1 := X0.cuts.zipIdx.map fun (C, i) =>
    let (rL, rR, sL, sR, vars, bR, ints) := invOf prof X0.zone (ss.filter (·.cut == i))
    { C with vars := vars, regsL := rL, regsR := rR, slotsL := sL, slotsR := sR, baseR := bR,
             facts := candFacts ints X0.pre
               (((rL ++ rR).filter fun (q : NoCompiler.Reg × Tm) => q.2 != .var q.1.val).map (·.2) ++
                 (sL ++ sR).map (·.2.2)) }
  houdini prof { X0 with cuts := cuts1 } cL DL eL cR DR eR 8

/-- Propose a certificate for an ARMv7E-M / Thumb-2 pair; `pre` is kept as given. -/
def infer (prof : Profile) (cL : Code) (DL : Dom32) (eL : Addr32)
    (cR : Code) (DR : Dom32) (eR : Addr32) (outs : List NoCompiler.Reg)
    (zone : Nat) (pre : List Tm) (table : Bool := true) : Cert × Bool := Id.run do
  let withTable := fun (X : Cert) =>
    if table then withTable prof cL DL eL cR DR eR X else X
  let lL := loopCands cL DL
  let lR := loopCands cR DR
  let base : Cert := { outs := outs, zone := zone, pre := pre }
  if lL.isEmpty && lR.isEmpty then
    if checkI prof cL DL eL cR DR eR base then
      return (withTable base, true)
    return (base, false)
  let ratios : List (Nat × Nat) := [(1, 1), (2, 1), (1, 2)]
  let mut last := base
  let tries := (ratios.flatMap fun r => (cutChoices (lL.zip lR)).map fun c => (c, r)).take 24
  for (choice, (kL, kR)) in tries do
    let cuts0 : List Cut := choice.zipIdx.map fun ((pL, pR), i) =>
      { pcL := pL, pcR := pR, kL := kL, kR := kR, mem := i + 1 }
    let X2 := propose prof cL DL eL cR DR eR { base with cuts := cuts0 }
    last := X2
    if checkI prof cL DL eL cR DR eR X2 then
      let X3 := if table then minimize prof X2 cL DL eL cR DR eR else X2
      if check prof cL DL eL cR DR eR X3 then return (withTable X3, true)
      if check prof cL DL eL cR DR eR X2 then return (withTable X2, true)
  return (last, false)

/-- Why the checker rejects: the failing pairs of path ends, in words. -/
def explain (prof : Profile) (cL : Code) (DL : Dom32) (eL : Addr32)
    (cR : Code) (DR : Dom32) (eR : Addr32) (X : Cert) : List String := Id.run do
  let mut out : List String := []
  for C in X.cuts do
    if !C.wf then out := out ++ [s!"cut {showPc (some C.pcL)}~{showPc (some C.pcR)}: ill-formed (variables below 32 or hv terms)"]
  let starts := ("entry", entrySide (eL.zeroExtend 64), X.rightEntry (eR.zeroExtend 64),
      factsPath X.pre, true, true, ([] : List (Nat × Tm))) ::
    X.cuts.map fun C => (s!"cut {showPc (some C.pcL)}~{showPc (some C.pcR)}",
      cutSide false C.pcLo C.regsL C.slotsL C.mem, cutSide true (some C.pcR) C.regsR C.slotsR C.rightMemory,
      factsPath C.facts, C.stepL, C.stepR, C.carry)
  let dec := decArith
  for (nm, σL, σR, P, sl, sr, cr) in starts do
    match Rel.Gen.sideRun (isa prof) (Rel.Gen.cfgL (isa prof) dec X cL DL) X.fuel sl σL P with
    | none => out := out ++ [s!"{nm}: left exploration failed (unsupported instruction, unknown flags, jump out of the function, or fuel)"]
    | some outsL =>
      for oL in outsL do
        match Rel.Gen.sideRun (isa prof) (Rel.Gen.cfgR (isa prof) dec X cR DR) X.fuel sr σR oL.2 with
        | none => out := out ++ [s!"{nm}: right exploration failed after left end {showPc oL.1.pc}"]
        | some outsR =>
          for oR in outsR do
            if !Rel.Gen.checkPair (isa prof) dec keepRegs X cr oL.1 oR.1 oR.2 then
              let what := match oL.1.pc, oR.1.pc with
                | none, none =>
                  let bad := (X.outs ++ keepRegs).filter fun (r : NoCompiler.Reg) =>
                    !eqUnder dec 4 oR.2 (Rel.Gen.get oL.1 r) (Rel.Gen.get oR.1 r)
                  let mem := Rel.Gen.memEq (isa prof) (eqUnder dec 4 oR.2) (some X.zone) oL.1.mem oR.1.mem
                  let terms := bad.map fun (r : NoCompiler.Reg) =>
                    s!"r{r.val}: left {tmLean (norm (simpP dec oR.2 (Rel.Gen.get oL.1 r)))} right {tmLean (norm (simpP dec oR.2 (Rel.Gen.get oR.1 r)))}"
                  s!"both return; differing result registers {bad.map (fun (r : NoCompiler.Reg) => r.val)}; memory equal: {mem}; {"; ".intercalate terms}; path {listLean (fun (q : Tm × Bool) => s!"{tmLean q.1}={q.2}") oR.2}"
                | some _, some _ =>
                  match X.cuts.find? (fun (C : Cut) => some C.pcL == oL.1.pc && some C.pcR == oR.1.pc) with
                  | none => "the two sides stop at points that are not a cut pair"
                  | some C =>
                    let θ := Rel.Gen.pin C cr oL.1 oR.1
                    let bl := C.regsL.filter fun (q : NoCompiler.Reg × Tm) => !eqUnder dec 4 oR.2 (substUsing θ (C.memories oL.1 oR.1) q.2) (Rel.Gen.get oL.1 q.1)
                    let br := C.regsR.filter fun (q : NoCompiler.Reg × Tm) => !eqUnder dec 4 oR.2 (substUsing θ (C.memories oL.1 oR.1) q.2) (Rel.Gen.get oR.1 q.1)
                    let bf := C.facts.filter fun (f : Tm) => dec oR.2 (norm (substUsing θ (C.memories oL.1 oR.1) f)) != some true
                    s!"invariant fails: left regs {bl.map (fun (q : NoCompiler.Reg × Tm) => q.1.val)}, right regs {br.map (fun (q : NoCompiler.Reg × Tm) => q.1.val)}, facts {bf.length}"
                | _, _ => "one side returns while the other reaches a cut"
              out := out ++ [s!"{nm}: left end {showPc oL.1.pc}, right end {showPc oR.1.pc}: {what}"]
  return out

end NoCompiler.Armv7em.Rel
