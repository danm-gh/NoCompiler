import NoCompiler.Rel.Checker.Soundness

/-!
# The path checker's check, part by part

Lemmas that split one check of the path checker (`checkWith`, so `checkV` and `checkVH`) into
parts the kernel checks one at a time: the segments; in a segment, each path of the left side,
then each path of the right side under its conditions; at a return, the observations one register
at a time; a register's comparison (`eqUnder`) at the condition of an `ite` it splits on. Each
lemma is the definition read backwards: the checker is unchanged, and a check proved from its
parts is the same `= true` (`checkVH_soundU` etc. apply as before). `nocompiler_kernel` uses them
when one kernel check of the whole would not fit in memory.

The parts name the paths by position (`List.getD … i noPath`), so a part is a closed term the
kernel evaluates without the list being written out.
-/
namespace NoCompiler.Rel

/-- `eqUnder`'s direct comparisons (before it splits at an `ite`): `nocompiler_kernel` with
    `nocompiler.split` evaluates it to choose between one kernel check and `eqUnder_of_ite`. -/
def eqUnderDirect (dec : Path → Tm → Option Bool) (P : Path) (a b : Tm) : Bool :=
  norm a == norm b ||
    let a' := norm (simpP dec P a)
    let b' := norm (simpP dec P b)
    a' == b' || dec P (norm (.br .beq a' b')) == some true

/-- The condition `eqUnder` splits on. -/
def eqUnderCond (dec : Path → Tm → Option Bool) (P : Path) (a b : Tm) : Option Tm :=
  iteCond (norm (simpP dec P a)) <|> iteCond (norm (simpP dec P b))

/-- `eqUnder` at an `ite`: both sides of its condition. -/
theorem eqUnder_of_ite {dec : Path → Tm → Option Bool} {n : Nat} {P : Path} {a b c : Tm}
    (hc : eqUnderCond dec P a b = some c)
    (h1 : eqUnder dec n (((litOf (norm c)).1, (litOf (norm c)).2) :: P) a b = true)
    (h2 : eqUnder dec n (((litOf (norm c)).1, !(litOf (norm c)).2) :: P) a b = true) :
    eqUnder dec (n + 1) P a b = true := by
  simp only [eqUnderCond] at hc
  simp only [eqUnder, hc, h1, h2, Bool.and_self, Bool.or_true]

/-- A list's `all` from its elements by position. -/
theorem all_of_getD {α : Type} (L : List α) (f : α → Bool) (d : α) (n : Nat)
    (hn : L.length = n) (h : ∀ i < n, f (L.getD i d) = true) : L.all f = true := by
  rw [List.all_eq_true]
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have := h i (hn ▸ hi)
  simpa only [List.getD, List.getElem?_eq_getElem hi, Option.getD_some] using this

/-- `∀ i < 0`: nothing to show. -/
theorem forall_lt_zero (p : Nat → Prop) : ∀ i < 0, p i := fun _ h => absurd h (Nat.not_lt_zero _)

/-- `∀ i < n + 1` from `p 0` and the rest shifted. -/
theorem forall_lt_succ (p : Nat → Prop) (n : Nat) (h0 : p 0) (h : ∀ i < n, p (i + 1)) :
    ∀ i < n + 1, p i
  | 0, _ => h0
  | i + 1, hi => h i (Nat.lt_of_succ_lt_succ hi)

namespace Gen

section
variable {Img DomT : Type} (I : Isa Img DomT) (dec : Path → Tm → Option Bool)

/-- The position default (never used: the parts name positions below the length). -/
def noPath : Side × Path := (entrySide 0, [])

/-- A segment's right half for one left path end: every right path under its conditions, each
    pair checked (`checkSegWith`'s inner function). -/
def segRight (checks : SegmentChecks) (extend : Side → Side → Path → Path) (X : Cert)
    (cR : Img) (DR : DomT) (stR : Bool) (cr : List (Nat × Tm)) (σR : Side) (oL : Side × Path) :
    Bool :=
  match sideRun I (cfgR I dec X cR DR) X.fuel stR σR oL.2 with
  | none => false
  | some outsR => outsR.all fun oR => checkPairUsing I dec checks X cr oL.1 oR.1 (extend oL.1 oR.1 oR.2)

/-- A segment from its left paths, by position. -/
theorem checkSegWith_of_parts {checks : SegmentChecks} {extend : Side → Side → Path → Path}
    {X : Cert} {cL : Img} {DL : DomT} {cR : Img} {DR : DomT} {stL stR : Bool}
    {cr : List (Nat × Tm)} {σL σR : Side} {P : Path} (n : Nat)
    (hs : sideRun I (cfgL I dec X cL DL) X.fuel stL σL P =
      some ((sideRun I (cfgL I dec X cL DL) X.fuel stL σL P).getD []))
    (hn : ((sideRun I (cfgL I dec X cL DL) X.fuel stL σL P).getD []).length = n)
    (h : ∀ i < n, segRight I dec checks extend X cR DR stR cr σR
      (((sideRun I (cfgL I dec X cL DL) X.fuel stL σL P).getD []).getD i noPath) = true) :
    checkSegWith I dec checks extend X cL DL cR DR stL stR cr σL σR P = true := by
  unfold checkSegWith
  rw [hs]
  exact all_of_getD _ _ noPath n hn h

/-- One left path end from the right paths, by position. -/
theorem segRight_of_parts {checks : SegmentChecks} {extend : Side → Side → Path → Path}
    {X : Cert} {cR : Img} {DR : DomT} {stR : Bool} {cr : List (Nat × Tm)} {σR : Side}
    {oL : Side × Path} (n : Nat)
    (hs : sideRun I (cfgR I dec X cR DR) X.fuel stR σR oL.2 =
      some ((sideRun I (cfgR I dec X cR DR) X.fuel stR σR oL.2).getD []))
    (hn : ((sideRun I (cfgR I dec X cR DR) X.fuel stR σR oL.2).getD []).length = n)
    (h : ∀ i < n, (fun oR : Side × Path =>
      checkPairUsing I dec checks X cr oL.1 oR.1 (extend oL.1 oR.1 oR.2))
        (((sideRun I (cfgR I dec X cR DR) X.fuel stR σR oL.2).getD []).getD i noPath) = true) :
    segRight I dec checks extend X cR DR stR cr σR oL = true := by
  unfold segRight
  rw [hs]
  exact all_of_getD _ _ noPath n hn h

/-- Two returning path ends under the default checks: the frame, each compared register (by
    position), the memories. -/
theorem checkPair_final_of_parts {keep : List Reg} {X : Cert} {cr : List (Nat × Tm)}
    {σL σR : Side} {P : Path} (n : Nat) (hL : σL.pc = none) (hR : σR.pc = none)
    (h1 : I.cutOk σL σR = true) (hn : (X.outs ++ keep).length = n)
    (h2 : ∀ i < n, eqUnder dec 4 P (get σL ((X.outs ++ keep).getD i 0))
      (get σR ((X.outs ++ keep).getD i 0)) = true)
    (h3 : checkFinalMemory I dec X σL.mem σR.mem P = true) :
    checkPairUsing I dec (defaultChecks I dec keep X) X cr σL σR P = true := by
  unfold checkPairUsing
  rw [hL, hR]
  simp only [defaultChecks, h1, h3, Bool.true_and, Bool.and_true]
  exact all_of_getD _ _ 0 n hn h2

end

end Gen

/-- `checkWith` from its parts: the zone, the cuts' form, the entry segment, the cuts'
    segments. -/
theorem checkWith_of_parts {dec : Path → Tm → Option Bool} {cL : Code} {DL : Dom} {eL : Word}
    {cR : Code} {DR : Dom} {eR : Word} {X : Cert}
    (hz : (X.zoneOk && (X.entryZone == 0 || Lowered.isa.sp == 2)) = true)
    (hw : X.cuts.all (fun C => C.wf && C.keepsEntryMemories X) = true)
    (he : Gen.checkSegWith Lowered.isa (decLem X.lemmas dec) (Gen.defaultChecks Lowered.isa (decLem X.lemmas dec) [] X)
      (fun _ _ path => path) X cL DL cR DR true true [] (entrySide eL) (X.rightEntryZ eR)
      (factsPath X.pre) = true)
    (hc : X.cuts.all (fun C => Gen.checkSegWith Lowered.isa (decLem X.lemmas dec)
      (Gen.defaultChecks Lowered.isa (decLem X.lemmas dec) [] X) (fun _ _ path => path) X cL DL cR DR C.stepL
      C.stepR C.carry (cutSide false C.pcLo C.regsL C.slotsL C.mem)
      (cutSide true (some C.pcR) C.regsR C.slotsR C.rightMemory)
      (factsPath (C.facts ++ Cut.uniFacts C))) = true) :
    checkWith dec cL DL eL cR DR eR X = true := by
  unfold checkWith Gen.checkWithZoneChecks Gen.checkWithChecks
  rw [hz, hw, he, hc]
  rfl

/-- `checkVH` from its parts (`checkWith_of_parts`). -/
theorem checkVH_of_parts {cL : Code} {DL : Dom} {eL : Word} {cR : Code} {DR : Dom} {eR : Word}
    {X : Cert} {hs : HandRefs}
    (h : checkWith (decH hs (refutesV X.table)) cL DL eL cR DR eR X = true) :
    checkVH cL DL eL cR DR eR X hs = true := h

/-- `checkV` from its parts (`checkWith_of_parts`). -/
theorem checkV_of_parts {cL : Code} {DL : Dom} {eL : Word} {cR : Code} {DR : Dom} {eR : Word}
    {X : Cert} (h : checkWith (decArithWith (refutesV X.table)) cL DL eL cR DR eR X = true) :
    checkV cL DL eL cR DR eR X = true := h

end NoCompiler.Rel
