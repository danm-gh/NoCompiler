import NoCompiler.Armv7em.Sem
import NoCompiler.Armv7em.BranchTransfer
import NoCompiler.Generic.Affine
import NoCompiler.Typed.CheckBase
import NoCompiler.Core.Rank

/-
The Lean kernel-checkable typed assembly checker for ARMv7E-M / Thumb-2.

Reuses `NoCompiler.Typed` (`IExpr`, `Constr`, `Sig`, `Loop`, `Query.decide`) and
`NoCompiler.Core.Rank` (`Span`, `rank`, `RankLt`) while handling:
* Mixed-width 16-bit / 32-bit Thumb-2 instruction offsets (`Fn.offsets`)
* 32-bit modular arithmetic (`HasInt32`, `mod 2^32`) and 32-bit memory regions
* Explicit `Profile` gating (`.base` vs `.dsp`; `.fp` and `.system` rejected)
* Static `IT` block tracking (`Ty.it`) with flag-suppression and taken/skipped path checking
* AAPCS32 (`r4..r11, sp`, 8-byte SP alignment at calls, Thumb bit 0 in `lr` and `blx` targets)
* Stack frames (`push`, `pop`, `pop {..., pc}`, `str`/`ldr` pre/post/offset, `ldrd`/`strd`)
* Loop invariants and termination measures (`Core.Rank`)

Not trusted: `Sound.lean` proves `Fn.check_sound` and `Prog.check_sound`.
-/
namespace NoCompiler.Armv7em
open NoCompiler.Typed

/-- 32-bit NZCV relation: the flags of `a - b` (`sub = true`, from `subs`/`cmp`) or `a + b`
    (`sub = false`, from `adds`/`cmn`) in 32-bit arithmetic. -/
structure Flags32 where
  sub : Bool
  a : IExpr
  b : IExpr
  deriving DecidableEq, Repr

/-- Abstract state at a program point. -/
structure Ty where
  regs : List (Reg4 × IExpr)
  facts : List Constr := []
  flags : Option Flags32 := none
  it : BitVec 8 := 0#8
  /-- 4-byte aligned stack slots at `sp₀ + c` (`-stack ≤ c < 0`, `4 ∣ c`) holding `int32(e)`. -/
  slots4 : List (Int × IExpr) := []
  deriving DecidableEq, Repr

namespace Ty
def reg (S : Ty) (r : Reg4) : Option IExpr := S.regs.lookup r

def setReg (S : Ty) (r : Reg4) (e : IExpr) : Ty :=
  { S with regs := (r, e) :: S.regs.filter (fun p => p.1 != r) }

def dropReg (S : Ty) (r : Reg4) : Ty :=
  { S with regs := S.regs.filter (fun p => p.1 != r) }

def addFacts (S : Ty) (ps : List Constr) : Ty :=
  { S with facts := ps ++ S.facts }

def setSlot4 (S : Ty) (off : Int) (e : IExpr) : Ty :=
  -- Drop any slot overlapping [off, off + 4)
  { S with slots4 := (off, e) :: S.slots4.filter (fun p => p.1 + 4 ≤ off || off + 4 ≤ p.1) }

def killSlots (S : Ty) (lo hi : Int) : Ty :=
  { S with slots4 := S.slots4.filter (fun p => p.1 + 4 ≤ lo || hi ≤ p.1) }

def clearSlots (S : Ty) : Ty := { S with slots4 := [] }

def getSlot4 (S : Ty) (off : Int) : Option IExpr := S.slots4.lookup off

def flagsMaxVar : Option Flags32 → Nat
  | none => 0
  | some fl => max fl.a.maxVar fl.b.maxVar

def maxVar (S : Ty) : Nat :=
  max (S.regs.foldr (fun p m => max p.2.maxVar m) 0)
    (max (S.facts.foldr (fun p m => max p.maxVar m) 0)
      (max (flagsMaxVar S.flags)
        (S.slots4.foldr (fun p m => max p.2.maxVar m) 0)))
end Ty

namespace Lower

/-- Physical registers with a symbolic type. The pipeline PC is supplied separately. -/
def typedReg (S : Ty) : Reg → Option IExpr
  | some r => if r = Reg4.pc then none else S.reg r
  | none => none

def affine (S : Ty) (pc : Addr32) (e : Shared.VExp 32 Reg) : Option IExpr :=
  match Generic.Known.eval (fun _ => none) pc (fun _ => none) e with
  | some x => some (.lit (Int.ofNat x.toNat))
  | none => Generic.Affine.eval (fun x => .lit x.toInt) (typedReg S) (.lit (Int.ofNat pc.toNat)) e

end Lower

/-- Check `a ≡ b (mod 2^32)`. -/
def eqMod32 (a b : IExpr) : Constr := .dvd (2 ^ 32) (a.sub b)

/-- A 32-bit unsigned range constraint `0 ≤ e < 2^32`. -/
def inU32 (e : IExpr) : List Constr := [.le (.lit 0) e, .lt e (.lit (2 ^ 32))]

/-- Entailment `hyps ⊢ goal` via `Typed.Query.decide` with a fast syntactic equality shortcut. -/
def ent (hyps : List Constr) (goal : Constr) : Bool :=
  match goal with
  | .tt => true
  | .eq a b => if IExpr.same a b then true else ({ hyps, goal } : Query).decide
  | .dvd _ e => if IExpr.same e (.lit 0) then true else ({ hyps, goal } : Query).decide
  | _ =>
    if hyps.any (· == goal) then true
    else ({ hyps, goal } : Query).decide

/-- The variables mentioned by a capability. -/
def capVars (c : Cap) : List Var :=
  c.guard.vars ++ match c.kind with
    | .bytes b => b.base.vars ++ b.len.vars ++ b.fields.flatMap (·.ty.vars)
    | .token _ => []

/-- A verified ARMv7E-M function record (not trusted: checked against decoded ELF `Code`). -/
structure Fn where
  sig : Typed.Sig
  entry : Addr32
  /-- Cumulative byte offsets `[0, off_1, ..., byteSize]` of each instruction (length = size + 1). -/
  offsets : List Nat
  /-- Entry variables for `preservedRegs` (`r4..r11, sp`) and `lr`. -/
  regVar : List (Reg4 × Var)
  loops : List Typed.Loop := []
  /-- Known callees in the image: `(evenEntry, sig)`. -/
  callees : List (Addr32 × Typed.Sig) := []
  fresh : Var
  types : List (Nat × Ty)
  deriving DecidableEq, Repr

namespace Fn

def size (f : Fn) : Nat := f.offsets.length - 1

def offOf (f : Fn) (k : Nat) : Nat := f.offsets.getD k 0

def byteSize (f : Fn) : Nat := f.offOf f.size

def pcOf (f : Fn) (k : Nat) : Addr32 := f.entry + BitVec.ofNat 32 (f.offOf k)

def indexOfPc (f : Fn) (tgt : Addr32) : Option Nat :=
  (List.range f.size).find? fun k => f.pcOf k == tgt

def tyAt (f : Fn) (k : Nat) : Option Ty := f.types.lookup k

def spVar (f : Fn) : Option Var := f.regVar.lookup Reg4.sp
def lrVar (f : Fn) : Option Var := f.regVar.lookup Reg4.lr

def spExpr (f : Fn) : Option IExpr := f.spVar.map IExpr.var
def lrExpr (f : Fn) : Option IExpr := f.lrVar.map IExpr.var

def protectedVars (f : Fn) : List Var :=
  f.sig.params ++ f.regVar.map (·.2)

/-- Capability validity facts that hold throughout the function (for unconditional borrowed byte
    capabilities). -/
def capFacts (f : Fn) : List Constr :=
  f.sig.borrow.flatMap fun b =>
    match b.cap.kind with
    | .bytes bc =>
      if b.cap.guard == .tt then
        [.le (.lit 0) bc.base, .le (.lit 0) bc.len, .le (bc.base.add bc.len) (.lit (2 ^ 32))]
      else []
    | .token _ => []

/-- Base facts that always hold from `Entry` and `Sig32.Pre`:
    `stack ≤ sp₀ < 2^32`, `8 ∣ sp₀`, `0 ≤ lr₀ < 2^32`, and unconditional borrow bounds. -/
def baseFacts (f : Fn) : List Constr :=
  let spF := match f.spExpr with
    | some sp => [.le (.lit (Int.ofNat f.sig.stack)) sp, .lt sp (.lit (2 ^ 32)), .dvd 8 sp]
    | none => []
  let lrF := match f.lrExpr with
    | some lr => [.le (.lit 0) lr, .lt lr (.lit (2 ^ 32))]
    | none => []
  spF ++ lrF ++ f.capFacts

def hypsOf (f : Fn) (S : Ty) : List Constr := S.facts ++ f.baseFacts

/-- Signature restrictions for Milestone 1 Lean checker: `borrow` of `.bytes` capabilities with no
    `take`/`give`/tokens/fields (all checked explicitly, fail-closed). -/
def sigOk (σ : Typed.Sig) : Bool :=
  !σ.isPartial &&
  σ.take.isEmpty && σ.give.isEmpty &&
  σ.borrow.all (fun b =>
    b.outFields.isEmpty &&
    match b.cap.kind with
    | .bytes bc => bc.fields.isEmpty && !bc.heap && b.cap.guard == .tt
    | .token _ => false) &&
  σ.inRegs.all (fun p => p.1.val < 14) &&
  σ.outRegs.all (fun p => p.1.val < 15) &&
  σ.outRegs.all (fun p => p.2.vars.all (fun v => v ∈ σ.params || v ∈ σ.outVars)) &&
  σ.post.vars.all (fun v => v ∈ σ.params || v ∈ σ.outVars) &&
  σ.inRegs.all (fun p => p.2.vars.all (fun v => v ∈ σ.params)) &&
  σ.pre.vars.all (fun v => v ∈ σ.params) &&
  σ.borrow.all (fun b => (capVars b.cap).all (fun v => v ∈ σ.params))

/-- Check that `offsets` starts at 0 and advances by 2 or 4 at each step. -/
def offsetsOk : List Nat → Bool
  | [] => false
  | [_] => true
  | a :: b :: rest => (b == a + 2 || b == a + 4) && offsetsOk (b :: rest)

def loopsOrdered : List Typed.Loop → Bool
  | [] => true
  | L :: rest =>
    rest.all (fun L' => decide (L.head < L'.head ∧ (L.last < L'.head ∨ L'.last ≤ L.last))) &&
      loopsOrdered rest

/-- Every annotated state outside an IT block has `it = 0#8`
    (`!inITBlock → S.it = 0#8`). Part of `structOk`, so `Fn.check` acceptance implies it. -/
def itTypesWf (f : Fn) : Bool :=
  f.types.all fun p => (p.2.it.toNat &&& 0xF) != 0 || p.2.it == 0#8

/-- Check all structural invariants of `Fn`. -/
def structOk (f : Fn) : Bool :=
  let needRegs := Reg4.lr :: preservedRegs
  let rvars := f.regVar.map (·.2)
  sigOk f.sig &&
  !f.entry.getLsbD 0 &&
  f.offsets.length ≥ 2 &&
  f.offsets.head? == some 0 &&
  offsetsOk f.offsets &&
  decide (f.entry.toNat + f.byteSize < 0xF0000000) &&
  needRegs.all (fun r => (f.regVar.lookup r).isSome) &&
  f.regVar.all (fun p => p.1 != Reg4.pc) &&
  f.types.all (fun p => p.2.regs.all (fun q => q.1 != Reg4.pc)) &&
  rvars.Nodup &&
  f.sig.params.Nodup &&
  rvars.all (fun v => v ∉ f.sig.params && v < f.fresh) &&
  f.sig.params.all (fun v => v < f.fresh) &&
  f.sig.outVars.all (fun v => v ∉ f.protectedVars && v < f.fresh) &&
  f.loops.all (fun L =>
    decide (L.head ≤ L.last ∧ L.last < f.size) &&
    L.vars.all (fun v => v < f.fresh) &&
    L.meas.vars.all (fun v => v < f.fresh)) &&
  loopsOrdered f.loops &&
  f.callees.all (fun p => !p.1.getLsbD 0 && decide (p.1.toNat < 0xF0000000) &&
    sigOk p.2 && p.2.params.Nodup && p.2.outVars.Nodup &&
    p.2.outVars.all (fun v => v ∉ p.2.params)) &&
  f.itTypesWf

/-- Loops as `Core.Span`s. -/
def spans (f : Fn) : List (Core.Span Val) :=
  f.loops.map fun L => { head := L.head, last := L.last, meas := fun ι => L.meas.eval ι }

/-- Entry abstract state built directly from `f.sig`. -/
def entryTy (f : Fn) : Ty :=
  let keptRegs : List (Reg4 × IExpr) := f.regVar.map fun (r, v) => (r, .var v)
  let inRegs : List (Reg4 × IExpr) := f.sig.inRegs.map fun (r, e) => (regOfTyped r, e)
  -- `inRegs` come before `keptRegs` only if they don't overwrite sp/lr; keptRegs have entry vars
  -- Wait: if an `in` clause types a preserved reg, both facts hold via `facts`!
  let extraFacts : List Constr :=
    f.sig.inRegs.filterMap fun (r, e) =>
      let r4 := regOfTyped r
      match f.regVar.lookup r4 with
      | some v => some (eqMod32 (.var v) e)
      | none => none
  let baseRegs := keptRegs ++ inRegs.filter (fun p => (f.regVar.lookup p.1).isNone)
  { regs := baseRegs, facts := f.sig.pre :: extraFacts, flags := none, it := 0#8, slots4 := [] }

/-! ## Subtyping and edges -/

/-- Infer substitution `θ` for target variables from matching registers and stack slots. -/
def inferSubst (f : Fn) (S S' : Ty) : Subst :=
  let prot := f.protectedVars
  let fromRegs := S'.regs.filterMap fun (r, e') =>
    match e'.asVar, S.reg r with
    | some x, some e => if x ∉ prot then some (x, e) else none
    | _, _ => none
  let fromSlots := S'.slots4.filterMap fun (c, e') =>
    match e'.asVar, S.getSlot4 c with
    | some x, some e => if x ∉ prot then some (x, e) else none
    | _, _ => none
  let fromFlags :=
    match S'.flags, S.flags with
    | some fl', some fl =>
      if fl'.sub == fl.sub then
        (match fl'.a.asVar with | some x => if x ∉ prot then [(x, fl.a)] else [] | none => []) ++
        (match fl'.b.asVar with | some x => if x ∉ prot then [(x, fl.b)] else [] | none => [])
      else []
    | _, _ => []
  -- Deduplicate by variable (first binding wins)
  (fromRegs ++ fromSlots ++ fromFlags).foldl
    (fun acc p => if acc.any (fun q => q.1 == p.1) then acc else acc ++ [p]) []

/-- Check that `S` entails `θ(S')` (subtyping `S ≤_θ S'`). -/
def sub (f : Fn) (S S' : Ty) (θ : Subst) : Bool :=
  let H := f.hypsOf S
  let prot := f.protectedVars
  θ.all (fun p => p.1 ∉ prot) &&
  S.it == S'.it &&
  S'.regs.all (fun (r, e') =>
    match S.reg r with
    | some e => ent H (eqMod32 e (e'.subst θ))
    | none => false) &&
  S'.slots4.all (fun (c, e') =>
    match S.getSlot4 c with
    | some e => ent H (eqMod32 e (e'.subst θ))
    | none => false) &&
  (match S'.flags with
   | none => true
   | some fl' =>
     match S.flags with
     | none => false
     | some fl =>
       fl.sub == fl'.sub &&
       ent H (eqMod32 fl.a (fl'.a.subst θ)) &&
       ent H (eqMod32 fl.b (fl'.b.subst θ))) &&
  S'.facts.all (fun p => ent H (p.subst θ))

/-- Check an edge from point `k` with state `S` to target point `k'`. -/
def edgeOk (f : Fn) (k k' : Nat) (S : Ty) : Bool :=
  if k' ≥ f.size then false
  else match f.tyAt k' with
  | none => false
  | some S' =>
    let θ := f.inferSubst S S'
    if !f.sub S S' θ then false
    else
      let H := f.hypsOf S
      if k < k' then
        -- Forward edge: must not change measure of any loop containing both `k` and `k'`
        f.loops.all fun L =>
          if L.head ≤ k && k ≤ L.last && L.head ≤ k' && k' ≤ L.last then
            ent H (.eq (L.meas.subst θ) L.meas)
          else true
      else
        -- Back edge: must target head of a loop containing `k`, measure ≥ 0 and strictly decreases,
        -- and preserves measures of strictly enclosing loops (`L'.head < L.head`)
        match f.loops.find? (fun L => L.head == k' && L.head ≤ k && k ≤ L.last) with
        | none => false
        | some L =>
          ent H (.le (.lit 0) L.meas) &&
          ent H (.lt (L.meas.subst θ) L.meas) &&
          f.loops.all fun L' =>
            if L'.head < L.head && L'.head ≤ k && k ≤ L'.last then
              ent H (.eq (L'.meas.subst θ) L'.meas)
            else true

/-! ## Memory access checking (stack slots and borrowed capabilities) -/

/-- Check if `ea` is a constant offset `c` from `sp₀` (`ea = sp₀ + c`) inside `[-stack, 0)` with
    `align ∣ c` and `c + width ≤ 0`. Returns `some c` if proved. -/
def stackOffset? (f : Fn) (S : Ty) (ea : IExpr) (width align : Nat) : Option Int :=
  match f.spExpr with
  | none => none
  | some sp =>
    let diff := (ea.sub sp).toLin
    if diff.t.isEmpty then
      let c := diff.c
      if -(Int.ofNat f.sig.stack) ≤ c && c + Int.ofNat width ≤ 0 && c % Int.ofNat align == 0 then
        some c
      else none
    else none

/-- Check if `[ea, ea + width)` is covered by some borrowed capability (writable if `needWrite`),
    and naturally aligned to `align`. -/
def capCovers (f : Fn) (S : Ty) (ea : IExpr) (width align : Nat) (needWrite : Bool) : Bool :=
  let H := f.hypsOf S
  let alignedOk := align ≤ 1 || ent H (.dvd align ea)
  if !alignedOk then false
  else f.sig.borrow.any fun b =>
    match b.cap.kind with
    | .bytes bc =>
      (!needWrite || bc.mode == .rw) &&
      ent H (.le bc.base ea) &&
      ent H (.le (ea.add (.lit (Int.ofNat width))) (bc.base.add bc.len))
    | .token _ => false

/-- Check if `[ea, ea + width)` lies within the stack region `[sp₀ - stack, sp₀)` and is aligned. -/
def stackCovers (f : Fn) (S : Ty) (ea : IExpr) (width align : Nat) : Bool :=
  match f.spExpr with
  | none => false
  | some sp =>
    let H := f.hypsOf S
    let alignedOk := align ≤ 1 || ent H (.dvd align ea)
    alignedOk &&
    ent H (.le (sp.sub (.lit (Int.ofNat f.sig.stack))) ea) &&
    ent H (.le (ea.add (.lit (Int.ofNat width))) sp)

/-- Check memory access permission + alignment for `[ea, ea + width)`. -/
def memAccessOk (f : Fn) (S : Ty) (ea : IExpr) (width align : Nat) (needWrite : Bool) : Bool :=
  f.stackCovers S ea width align || f.capCovers S ea width align needWrite

/-- Update tracked stack slots after a checked store. -/
def storeUpdate (f : Fn) (S : Ty) (ea : IExpr) (width align : Nat) (value : Option IExpr) : Ty :=
  if f.capCovers S ea width align true then S
  else
    match f.stackOffset? S ea width align with
    | some c =>
      if width == 4 && c % 4 == 0 then
        match value with
        | some v => S.setSlot4 c v
        | none => S.killSlots c (c + 4)
      else S.killSlots c (c + Int.ofNat width)
    | none => S.clearSlots

/-- Check a symbolic store address and update the affected slot facts. -/
def storeAt (f : Fn) (S : Ty) (ea : IExpr) (width align : Nat) (value : Option IExpr) : Option Ty :=
  if !f.memAccessOk S ea width align true then none
  else some (f.storeUpdate S ea width align value)

/-- The typed store primitive consumes one access, then updates slot facts for that access. -/
def storeTransfer (f : Fn) (S : Ty) (pc : Addr32) (acc : Shared.Access)
    (addr value : Shared.VExp 32 Lower.Reg) : Option Ty := do
  let ea ← Lower.affine S pc addr
  f.storeAt S ea acc.bytes acc.align (Lower.affine S pc value)

/-! ## Condition facts from `Flags32` -/

/-- Exact arithmetic fact implied when `cond` holds (or fails) on `Flags32`.
    Returns `some φ` only when `φ` is proved sound for 32-bit `AddWithCarry`. -/
def condFact (H : List Constr) (fl : Flags32) (cond : Cond) (taken : Bool) : Option Constr :=
  let c := if taken then cond else cond ^^^ 1#4
  if fl.sub then
    let u32a := ent H (.le (.lit 0) fl.a) && ent H (.lt fl.a (.lit (2 ^ 32)))
    let u32b := ent H (.le (.lit 0) fl.b) && ent H (.lt fl.b (.lit (2 ^ 32)))
    match c.toNat with
    | 0x0 => -- EQ: a ≡ b (mod 2^32)
      some (if u32a && u32b then .eq fl.a fl.b else eqMod32 fl.a fl.b)
    | 0x1 => -- NE: a ≠ b (mod 2^32)
      some (if u32a && u32b then .not (.eq fl.a fl.b) else .not (eqMod32 fl.a fl.b))
    | 0x2 => -- HS/CS: a ≥_u b
      if u32a && u32b then some (.le fl.b fl.a) else none
    | 0x3 => -- LO/CC: a <_u b
      if u32a && u32b then some (.lt fl.a fl.b) else none
    | 0x8 => -- HI: a >_u b
      if u32a && u32b then some (.lt fl.b fl.a) else none
    | 0x9 => -- LS: a ≤_u b
      if u32a && u32b then some (.le fl.a fl.b) else none
    | _ => none
  else none

/-! ## Return and call checking -/

/-- Check AAPCS32 return obligation from state `S` (after `pc` is confirmed to be `returnPc lr₀`
    and `it == 0`). -/
def retOk (f : Fn) (S : Ty) : Bool :=
  let H := f.hypsOf S
  let preservedOk := preservedRegs.all fun r =>
    match S.reg r, f.regVar.lookup r with
    | some e, some v => ent H (eqMod32 e (.var v))
    | _, _ => false
  if !preservedOk then false
  else
    -- Instantiate outVars from outRegs
    let θout : Subst :=
      f.sig.outRegs.filterMap fun (r, e') =>
        match e'.asVar, S.reg (regOfTyped r) with
        | some x, some e => if x ∈ f.sig.outVars then some (x, e) else none
        | _, _ => none
    let outRegsOk := f.sig.outRegs.all fun (r, e') =>
      match S.reg (regOfTyped r) with
      | some e => ent H (eqMod32 e (e'.subst θout))
      | none => false
    outRegsOk && ent H (f.sig.post.subst θout)

/-- Compute post-call state when calling callee `σg` from state `S` (with next IT state `nextIt`). -/
def applyCall (f : Fn) (S : Ty) (σg : Typed.Sig) (nextIt : BitVec 8) : Option Ty :=
  if nextIt != 0#8 then none
  else
  let H := f.hypsOf S
  -- 1. Check AAPCS32 8-byte SP alignment and that callee stack fits inside caller's stack budget
  let spOk := match S.reg Reg4.sp, f.spExpr with
    | some curSp, some sp0 =>
      ent H (.dvd 8 curSp) &&
      ent H (.le (sp0.sub (.lit (Int.ofNat f.sig.stack))) (curSp.sub (.lit (Int.ofNat σg.stack)))) &&
      ent H (.le curSp sp0)
    | _, _ => false
  if !spOk then none
  else
    -- 2. Infer instantiation θ for callee parameters from callee's `inRegs`
    let θ : Subst :=
      σg.inRegs.filterMap (fun (r, e') =>
        match e'.asVar, S.reg (regOfTyped r) with
        | some x, some e => if x ∈ σg.params then some (x, e) else none
        | _, _ => none)
      |>.foldl (fun acc p => if acc.any (fun q => q.1 == p.1) then acc else acc ++ [p]) []
    let allParamsBound := σg.params.all fun x => (θ.lookup x).isSome
    let inRegsOk := σg.inRegs.all fun (r, e') =>
      match S.reg (regOfTyped r) with
      | some e => ent H (eqMod32 e (e'.subst θ))
      | none => false
    let preOk := ent H (σg.pre.subst θ)
    -- 3. Check every callee borrow capability is covered by a caller borrow capability (with matching mode)
    let capsOk := σg.borrow.all fun bg =>
      match bg.cap.kind with
      | .bytes bcg =>
        let baseG := bcg.base.subst θ
        let lenG := bcg.len.subst θ
        ent H (.le (.lit 0) baseG) &&
        ent H (.le (.lit 0) lenG) &&
        ent H (.le (baseG.add lenG) (.lit (2 ^ 32))) &&
        f.sig.borrow.any fun bf =>
          match bf.cap.kind with
          | .bytes bcf =>
            (bcg.mode == .ro || bcf.mode == .rw) &&
            ent H (.le bcf.base baseG) &&
            ent H (.le (baseG.add lenG) (bcf.base.add bcf.len))
          | .token _ => false
      | .token _ => false
    -- 3b. Pairwise separation for callee rw borrows (disjoint byte ranges when ≥ 2 borrows)
    let sepOk := (σg.borrow.zipIdx).all fun (bi, i) =>
      match bi.cap.kind with
      | .bytes bci =>
        if bci.mode != .rw then true
        else (σg.borrow.zipIdx).all fun (bj, j) =>
          if i == j then true
          else match bj.cap.kind with
          | .bytes bcj =>
            let bi0 := bci.base.subst θ; let li0 := bci.len.subst θ
            let bj0 := bcj.base.subst θ; let lj0 := bcj.len.subst θ
            ent H (.le (bi0.add li0) bj0) || ent H (.le (bj0.add lj0) bi0)
          | .token _ => false
      | .token _ => false
    if !(allParamsBound && inRegsOk && preOk && capsOk && sepOk) then none
    else
      -- 4. Build post-call state: preservedRegs kept, caller-saved (r0..r3, r12, lr) clobbered,
      -- stack slots below current sp killed (callee stack lies in [curSp - σg.stack, curSp)),
      -- stack slots at or above curSp are preserved by callee's Frame!
      let x0 := max f.fresh (S.maxVar + 1)
      let θout : Subst :=
        σg.outVars.zipIdx.map fun (v, i) => (v, .var (x0 + i))
      let θfull := θout ++ θ
      let preservedOnly := S.regs.filter fun p => p.1 ∈ preservedRegs
      let outRegsNew : List (Reg4 × IExpr) :=
        σg.outRegs.map fun (r, e) => (regOfTyped r, e.subst θfull)
      let mergedRegs :=
        outRegsNew ++ preservedOnly.filter (fun p => outRegsNew.all (fun q => q.1 != p.1))
      -- Keep only stack slots proved ≥ curSp (strictly above callee's stack region)
      let keptSlots := match S.reg Reg4.sp, f.spExpr with
        | some curSp, some sp0 =>
          S.slots4.filter fun (c, _) => ent H (.le curSp (sp0.add (.lit c)))
        | _, _ => []
      let outFacts := [σg.post.subst θfull]
      some {
        regs := mergedRegs
        facts := outFacts ++ S.facts
        flags := none
        it := nextIt
        slots4 := keptSlots
      }

/-! ## Single-instruction abstract step -/

/-- Helper: write fresh unknown 32-bit value `[0, b)` to `rd`. -/
def writeFresh (S : Ty) (rd : Reg4) (x : Var) (b : Nat) : Ty :=
  (S.setReg rd (.var x)).addFacts [.le (.lit 0) (.var x), .lt (.var x) (.lit (Int.ofNat b))]

/-- Helper: shift expression by constant `lsl` if small, else fresh u32. -/
def evalShiftExpr (e : IExpr) (sh : ShiftType) (amt : Nat) : Option IExpr :=
  match sh with
  | .lsl => if amt < 32 then some (e.smul (Int.ofNat (2 ^ amt))) else some (.lit 0)
  | _ => if amt == 0 then some e else none

/-- Transfer a register write using an affine value when available and a fresh word otherwise. -/
def assignTransfer (f : Fn) (S : Ty) (pc : Addr32) (dest : Reg4)
    (value : Shared.VExp 32 Lower.Reg) : Option Ty :=
  if dest = Reg4.pc then none
  else some (match Lower.affine S pc value with
    | some x => S.setReg dest x
    | none => Fn.writeFresh S dest (max f.fresh (S.maxVar + 1)) (2 ^ 32))

theorem assignTransfer_lit (f : Fn) (S : Ty) (pc : Addr32) (dest : Reg4) (word : Word32) :
    f.assignTransfer S pc dest (.lit word) =
      if dest = Reg4.pc then none else some (S.setReg dest (.lit (Int.ofNat word.toNat))) := rfl

theorem assignTransfer_literalAddress (f : Fn) (S : Ty) (pc : Addr32) (dest : Reg4) (imm : Int) :
    f.assignTransfer S pc dest (Lower.literalAddress imm) =
      if dest = Reg4.pc then none else some (S.setReg dest (.lit
        (Int.ofNat ((alignDown4 (pc + 4#32) + BitVec.ofInt 32 imm).toNat)))) := rfl

/-- A capability-covered load introduces a fresh symbolic value with its width bound. -/
def loadTransfer (f : Fn) (S : Ty) (pc : Addr32) (dest : Reg4) (acc : Shared.Access)
    (addr : Shared.VExp 32 Lower.Reg) : Option Ty := do
  let ea ← Lower.affine S pc addr
  if dest = Reg4.pc ∨ dest = Reg4.sp then none
  else if !f.capCovers S ea acc.bytes acc.align false then none
  else
    let bound := if acc.signed then 2 ^ 32 else 2 ^ (8 * acc.bytes)
    some (Fn.writeFresh S dest (max f.fresh (S.maxVar + 1)) bound)

theorem loadTransfer_literal (f : Fn) (S : Ty) (pc : Addr32) (dest : Reg4)
    (acc : Shared.Access) (imm : Int) :
    f.loadTransfer S pc dest acc (Lower.literalAddress imm) =
      if dest = Reg4.pc ∨ dest = Reg4.sp then none
      else if !f.capCovers S (.lit (Int.ofNat
        ((alignDown4 (pc + 4#32) + BitVec.ofInt 32 imm).toNat))) acc.bytes acc.align false then none
      else some (Fn.writeFresh S dest (max f.fresh (S.maxVar + 1))
        (if acc.signed then 2 ^ 32 else 2 ^ (8 * acc.bytes))) := rfl

/-- Typed facts, the current program counter, and the one known lowering temporary. -/
structure ValueFlow where
  ty : Ty
  pc : Addr32
  scratch : Word32 := 0

namespace ValueFlow

def reg (q : ValueFlow) : Lower.Reg → Option Word32
  | none => some q.scratch
  | some _ => none

def flag : Shared.FlagBit → Option Bool := fun _ => none

def test (q : ValueFlow) (c : Shared.CExp 32 Lower.Reg) : Option Bool :=
  Generic.Known.cond q.reg q.pc flag c

def step (f : Fn) (q : ValueFlow) : Lower.Op → Option ValueFlow
  | .setReg (some dest) e =>
    (f.assignTransfer q.ty q.pc dest e).map fun ty => { q with ty }
  | .setReg none e =>
    (Generic.Known.eval q.reg q.pc flag e).map fun scratch => { q with scratch }
  | .setPc e =>
    (Generic.Known.eval q.reg q.pc flag e).map fun pc => { q with pc }
  | .setFlags _ => some { q with ty := { q.ty with flags := none } }
  | .guard c => if q.test c = some true then some q else none
  | .opaque .itActive [none] [] =>
    some { q with scratch := if q.ty.it.toNat &&& 15 = 0 then 0 else 1 }
  | .opaque .advanceIT [] [] =>
    some { q with ty := { q.ty with it := Lower.Flow.advance q.ty.it } }
  | _ => none

def transfer (f : Fn) : Generic.Transfer 32 Lower.Reg Lower.Opaque ValueFlow where
  step := step f
  assume q c taken := if q.test c = some (!taken) then none else some q

def check (f : Fn) (S : Ty) (pc : Addr32) (ops : List Lower.Op) (post : ValueFlow → Bool) : Bool :=
  (transfer f).check ops ⟨S, pc, 0⟩ post

end ValueFlow

def checkWriteValue (f : Fn) (k : Nat) (S : Ty) (rd : Reg4) (value : Shared.VExp 32 Lower.Reg)
    (sf sup : Bool) (carry : Option Bool) (width : Nat) : Bool :=
  ValueFlow.check f S (f.pcOf k) (Lower.writeValueBody rd value sf sup carry width)
    (fun q => q.pc == f.pcOf (k + 1) && f.edgeOk k (k + 1) q.ty)

/-- Check that executing `i` (assumed NOT skipped by IT) from state `S` at index `k` satisfies all
    memory permissions, profile constraints, and target edge / return obligations. -/
def stepBody (f : Fn) (k : Nat) (S : Ty) (i : Instr) : Bool :=
  let inIT := (S.it.toNat &&& 0xF) != 0
  let nextIt := if inIT then State.itAdvance S.it else 0#8
  let effFlags (sf sup : Bool) : Bool := sf && !(sup && inIT)
  let H := f.hypsOf S
  let x0 := max f.fresh (S.maxVar + 1)
  let goNext (S' : Ty) : Bool := f.edgeOk k (k + 1) { S' with it := nextIt }
  let setFlagsOpt (S' : Ty) (sf sup : Bool) (fl? : Option Flags32) : Ty :=
    if effFlags sf sup then { S' with flags := fl? } else S'
  match i with
  | .nop width =>
    Lower.Flow.checkNop width (f.pcOf k) S.it fun q =>
      q.pc == f.pcOf (k + 1) && f.edgeOk k (k + 1) { S with it := q.it }
  | .it firstCond mask =>
    Lower.checkTaken (.it firstCond mask) (f.pcOf k) S.it fun q =>
      q.pc == f.pcOf (k + 1) && f.edgeOk k (k + 1) { S with it := q.it }
  | .movImm rd imm sf sup carry width =>
    f.checkWriteValue k S rd (.lit imm) sf sup carry width
  | .movt rd imm16 =>
    if rd == Reg4.pc || rd == Reg4.sp then false
    else match S.reg rd with
      | some ⟨c, []⟩ =>
        if 0 ≤ c ∧ c < 2 ^ 32 then
          let res : Word32 := imm16 ++ (BitVec.ofNat 32 c.toNat).extractLsb' 0 16
          goNext (S.setReg rd (.lit (Int.ofNat res.toNat)))
        else goNext (writeFresh S rd x0 (2 ^ 32))
      | _ => goNext (writeFresh S rd x0 (2 ^ 32))
  | .movReg rd rm sf _ =>
    if rd == Reg4.pc then false
    else match S.reg rm with
    | some e =>
      let S1 := S.setReg rd e
      goNext (if sf then { S1 with flags := none } else S1)
    | none =>
      let S1 := writeFresh S rd x0 (2 ^ 32)
      goNext (if sf then { S1 with flags := none } else S1)
  | .mvnImm rd imm sf carry =>
    f.checkWriteValue k S rd (.lit (~~~imm)) sf false carry 4
  | .mvnReg rd _ _ _ sf sup _ =>
    if rd == Reg4.pc then false
    else goNext (setFlagsOpt (writeFresh S rd x0 (2 ^ 32)) sf sup none)
  | .adr rd imm _ =>
    (f.assignTransfer S (f.pcOf k) rd (Lower.literalAddress imm)).any goNext
  | .addImm rd rn imm sf sup _ =>
    if rd == Reg4.pc then false
    else
      let immE := IExpr.lit (Int.ofNat imm.toNat)
      match S.reg rn with
      | some a =>
        let S1 := S.setReg rd (a.add immE)
        goNext (setFlagsOpt S1 sf sup (some { sub := false, a := a, b := immE }))
      | none =>
        goNext (setFlagsOpt (writeFresh S rd x0 (2 ^ 32)) sf sup none)
  | .subImm rd rn imm sf sup _ =>
    if rd == Reg4.pc then false
    else
      let immE := IExpr.lit (Int.ofNat imm.toNat)
      match S.reg rn with
      | some a =>
        let S1 := S.setReg rd (a.sub immE)
        goNext (setFlagsOpt S1 sf sup (some { sub := true, a := a, b := immE }))
      | none =>
        goNext (setFlagsOpt (writeFresh S rd x0 (2 ^ 32)) sf sup none)
  | .rsbImm rd rn imm sf sup _ =>
    if rd == Reg4.pc then false
    else
      let immE := IExpr.lit (Int.ofNat imm.toNat)
      match S.reg rn with
      | some a =>
        let S1 := S.setReg rd (immE.sub a)
        goNext (setFlagsOpt S1 sf sup (some { sub := true, a := immE, b := a }))
      | none =>
        goNext (setFlagsOpt (writeFresh S rd x0 (2 ^ 32)) sf sup none)
  | .addReg rd rn rm sh amt sf sup _ =>
    if rd == Reg4.pc then false
    else match S.reg rn, (S.reg rm).bind (fun e => evalShiftExpr e sh amt) with
    | some a, some b =>
      let S1 := S.setReg rd (a.add b)
      goNext (setFlagsOpt S1 sf sup (some { sub := false, a := a, b := b }))
    | _, _ =>
      goNext (setFlagsOpt (writeFresh S rd x0 (2 ^ 32)) sf sup none)
  | .subReg rd rn rm sh amt sf sup _ =>
    if rd == Reg4.pc then false
    else match S.reg rn, (S.reg rm).bind (fun e => evalShiftExpr e sh amt) with
    | some a, some b =>
      let S1 := S.setReg rd (a.sub b)
      goNext (setFlagsOpt S1 sf sup (some { sub := true, a := a, b := b }))
    | _, _ =>
      goNext (setFlagsOpt (writeFresh S rd x0 (2 ^ 32)) sf sup none)
  | .rsbReg rd rn rm sh amt sf =>
    if rd == Reg4.pc then false
    else match S.reg rn, (S.reg rm).bind (fun e => evalShiftExpr e sh amt) with
    | some a, some b =>
      let S1 := S.setReg rd (b.sub a)
      goNext (if sf then { S1 with flags := some { sub := true, a := b, b := a } } else S1)
    | _, _ =>
      goNext (if sf then { writeFresh S rd x0 (2 ^ 32) with flags := none } else writeFresh S rd x0 (2 ^ 32))
  | .adcReg rd _ _ _ _ sf sup _ | .sbcReg rd _ _ _ _ sf sup _ =>
    if rd == Reg4.pc then false
    else goNext (setFlagsOpt (writeFresh S rd x0 (2 ^ 32)) sf sup none)
  | .cmpImm rn imm _ =>
    let fl? := (S.reg rn).map fun a => { sub := true, a := a, b := .lit (Int.ofNat imm.toNat) }
    goNext { S with flags := fl? }
  | .cmnImm rn imm =>
    let fl? := (S.reg rn).map fun a => { sub := false, a := a, b := .lit (Int.ofNat imm.toNat) }
    goNext { S with flags := fl? }
  | .cmpReg rn rm sh amt _ =>
    let fl? := match S.reg rn, (S.reg rm).bind (fun e => evalShiftExpr e sh amt) with
      | some a, some b => some { sub := true, a := a, b := b }
      | _, _ => none
    goNext { S with flags := fl? }
  | .cmnReg rn rm sh amt _ =>
    let fl? := match S.reg rn, (S.reg rm).bind (fun e => evalShiftExpr e sh amt) with
      | some a, some b => some { sub := false, a := a, b := b }
      | _, _ => none
    goNext { S with flags := fl? }
  | .tstImm .. | .tstReg .. =>
    goNext { S with flags := none }
  | .logImm _ rd _ _ sf _ =>
    if rd == Reg4.pc then false
    else goNext (if sf then { writeFresh S rd x0 (2 ^ 32) with flags := none } else writeFresh S rd x0 (2 ^ 32))
  | .logReg _ rd _ _ _ _ sf sup _ =>
    if rd == Reg4.pc then false
    else goNext (setFlagsOpt (writeFresh S rd x0 (2 ^ 32)) sf sup none)
  | .shiftImm sh rd rm amt sf sup _ =>
    if rd == Reg4.pc then false
    else match (S.reg rm).bind (fun e => evalShiftExpr e sh amt) with
    | some e => goNext (setFlagsOpt (S.setReg rd e) sf sup none)
    | none => goNext (setFlagsOpt (writeFresh S rd x0 (2 ^ 32)) sf sup none)
  | .shiftReg _ rd _ _ sf sup _ =>
    if rd == Reg4.pc then false
    else goNext (setFlagsOpt (writeFresh S rd x0 (2 ^ 32)) sf sup none)
  | .extend signed half rd _ _ _ =>
    if rd == Reg4.pc then false
    else
      let bound := if signed then 2 ^ 32 else if half then 2 ^ 16 else 2 ^ 8
      goNext (writeFresh S rd x0 bound)
  | .bfx _ rd _ lsb wm1 =>
    if rd == Reg4.pc || lsb + wm1 + 1 > 32 then false
    else goNext (writeFresh S rd x0 (2 ^ 32))
  | .bfc rd lsb msb | .bfi rd _ lsb msb =>
    if rd == Reg4.pc || msb < lsb || msb ≥ 32 then false
    else goNext (writeFresh S rd x0 (2 ^ 32))
  | .sat signed rd _ satBits _ _ =>
    if rd == Reg4.pc then false
    else
      let bound := if !signed && satBits ≤ 31 then 2 ^ satBits else 2 ^ 32
      goNext (writeFresh S rd x0 bound)
  | .clz rd _ =>
    if rd == Reg4.pc then false
    else goNext (writeFresh S rd x0 33)
  | .rev _ rd _ _ =>
    if rd == Reg4.pc then false
    else goNext (writeFresh S rd x0 (2 ^ 32))
  | .mul rd _ _ sf sup _ =>
    if rd == Reg4.pc then false
    else goNext (setFlagsOpt (writeFresh S rd x0 (2 ^ 32)) sf sup none)
  | .mla rd _ _ _ | .mls rd _ _ _ =>
    if rd == Reg4.pc then false
    else goNext (writeFresh S rd x0 (2 ^ 32))
  | .umull rdLo rdHi _ _ | .smull rdLo rdHi _ _ | .umlal rdLo rdHi _ _ | .smlal rdLo rdHi _ _ =>
    if rdLo == Reg4.pc || rdHi == Reg4.pc || rdLo == rdHi then false
    else
      let S1 := writeFresh S rdLo x0 (2 ^ 32)
      goNext (writeFresh S1 rdHi (x0 + 1) (2 ^ 32))
  | .div _ rd _ rm =>
    if rd == Reg4.pc then false
    else match S.reg rm with
    | some d =>
      if ent H (.not (eqMod32 d (.lit 0))) then goNext (writeFresh S rd x0 (2 ^ 32))
      else false
    | none => false
  -- DSP instructions (profile-gated before reaching stepExecuted)
  | .smlaxy rd .. | .smulxy rd .. | .smuad rd .. | .smlad rd ..
  | .qaddsub _ _ rd .. | .padd16 _ _ rd .. =>
    if rd == Reg4.pc then false
    else goNext (writeFresh S rd x0 (2 ^ 32))
  -- Single load
  | .ldr w signed rt rn mode _ =>
    if rt == Reg4.pc then false
    else
      let eaWb? : Option (IExpr × Option IExpr) :=
        match S.reg rn, mode with
        | some b, .off imm => some (b.add (.lit imm), none)
        | some b, .pre imm => some (b.add (.lit imm), some (b.add (.lit imm)))
        | some b, .post imm => some (b, some (b.add (.lit imm)))
        | some b, .reg rm sh =>
          (S.reg rm).map fun m => (b.add (m.smul (Int.ofNat (2 ^ sh))), none)
        | none, _ => none
      match eaWb? with
      | none => false
      | some (ea, wb) =>
        if !f.memAccessOk S ea w.bytes w.bytes false then false
        else
          let S1 := match wb with
            | some a => if rn == Reg4.pc then S else S.setReg rn a
            | none => S
          let S2 :=
            if w == .w then
              match f.stackOffset? S ea 4 4 with
              | some c =>
                match S.getSlot4 c with
                | some ev => S1.setReg rt ev
                | none => writeFresh S1 rt x0 (2 ^ 32)
              | none => writeFresh S1 rt x0 (2 ^ 32)
            else
              let bound := if signed then 2 ^ 32 else 2 ^ (8 * w.bytes)
              writeFresh S1 rt x0 bound
          goNext S2
  -- Single store
  | .str w rt rn mode _ =>
    if rt == Reg4.pc then false
    else
      let eaWb? : Option (IExpr × Option IExpr) :=
        match S.reg rn, mode with
        | some b, .off imm => some (b.add (.lit imm), none)
        | some b, .pre imm => some (b.add (.lit imm), some (b.add (.lit imm)))
        | some b, .post imm => some (b, some (b.add (.lit imm)))
        | some b, .reg rm sh =>
          (S.reg rm).map fun m => (b.add (m.smul (Int.ofNat (2 ^ sh))), none)
        | none, _ => none
      match eaWb? with
      | none => false
      | some (ea, wb) =>
        match f.storeAt S ea w.bytes w.bytes (S.reg rt) with
        | none => false
        | some S1 =>
          let S2 := match wb with
            | some a => if rn == Reg4.pc then S1 else S1.setReg rn a
            | none => S1
          goNext S2
  | .ldrLit w signed rt imm _ =>
    (f.loadTransfer S (f.pcOf k) rt ⟨w.bytes, w.bytes, signed⟩ (Lower.literalAddress imm)).any goNext
  | .ldrd rt rt2 rn mode =>
    if rt == Reg4.pc || rt2 == Reg4.pc || rt == rt2 then false
    else
      let eaWb? : Option (IExpr × Option IExpr) :=
        match S.reg rn, mode with
        | some b, .off imm => some (b.add (.lit imm), none)
        | some b, .pre imm => some (b.add (.lit imm), some (b.add (.lit imm)))
        | some b, .post imm => some (b, some (b.add (.lit imm)))
        | none, _ => none
      match eaWb? with
      | none => false
      | some (ea, wb) =>
        if !f.memAccessOk S ea 8 4 false then false
        else
          let S1 := match wb with
            | some a => if rn == Reg4.pc then S else S.setReg rn a
            | none => S
          let S2 := match f.stackOffset? S ea 8 4 with
            | some c =>
              let sA := match S.getSlot4 c with
                | some e1 => S1.setReg rt e1
                | none => writeFresh S1 rt x0 (2 ^ 32)
              match S.getSlot4 (c + 4) with
              | some e2 => sA.setReg rt2 e2
              | none => writeFresh sA rt2 (x0 + 1) (2 ^ 32)
            | none => writeFresh (writeFresh S1 rt x0 (2 ^ 32)) rt2 (x0 + 1) (2 ^ 32)
          goNext S2
  | .strd rt rt2 rn mode =>
    if rt == Reg4.pc || rt2 == Reg4.pc then false
    else
      let eaWb? : Option (IExpr × Option IExpr) :=
        match S.reg rn, mode with
        | some b, .off imm => some (b.add (.lit imm), none)
        | some b, .pre imm => some (b.add (.lit imm), some (b.add (.lit imm)))
        | some b, .post imm => some (b, some (b.add (.lit imm)))
        | none, _ => none
      match eaWb? with
      | none => false
      | some (ea, wb) =>
        if !f.memAccessOk S ea 8 4 true then false
        else
          let S1 :=
            if f.capCovers S ea 8 4 true then S
            else
              match f.stackOffset? S ea 8 4 with
              | some c =>
                let sA := match S.reg rt with
                  | some v1 => S.setSlot4 c v1
                  | none => S.killSlots c (c + 4)
                match S.reg rt2 with
                | some v2 => sA.setSlot4 (c + 4) v2
                | none => sA.killSlots (c + 4) (c + 8)
              | none => S.clearSlots
          let S2 := match wb with
            | some a => if rn == Reg4.pc then S1 else S1.setReg rn a
            | none => S1
          goNext S2
  | .push rl _ =>
    if rl.getLsbD 13 || rl.getLsbD 15 then false
    else
      let regs := regListIndices rl
      let n := 4 * regs.length
      match S.reg Reg4.sp with
      | none => false
      | some spCur =>
        let newSp := spCur.sub (.lit (Int.ofNat n))
        if !f.stackCovers S newSp n 4 then false
        else
          let S1 := match f.stackOffset? S newSp n 4 with
            | some c0 =>
              regs.zipIdx.foldl (fun (st : Ty) (r, j) =>
                let off := c0 + Int.ofNat (4 * j)
                match S.reg r with
                | some v => st.setSlot4 off v
                | none => st.killSlots off (off + 4)) S
            | none => S.clearSlots
          goNext (S1.setReg Reg4.sp newSp)
  | .pop rl _ =>
    if rl.getLsbD 13 then false
    else
      let regs := regListIndices rl
      let n := 4 * regs.length
      match S.reg Reg4.sp with
      | none => false
      | some spCur =>
        if !f.stackCovers S spCur n 4 then false
        else
          let newSp := spCur.add (.lit (Int.ofNat n))
          let c0? := f.stackOffset? S spCur n 4
          let (S1, pcSlot?) := regs.zipIdx.foldl (fun (st, pcE) (r, j) =>
            let val? := c0?.bind (fun c0 => S.getSlot4 (c0 + Int.ofNat (4 * j)))
            if r == Reg4.pc then (st, val?)
            else match val? with
              | some ev => (st.setReg r ev, pcE)
              | none => (writeFresh st r (x0 + j) (2 ^ 32), pcE)) (S, none)
          let S2 := S1.setReg Reg4.sp newSp
          if rl.getLsbD 15 then
            -- Interworking return via `pop {..., pc}`: must match `lr₀` and clear IT state
            if nextIt != 0#8 then false
            else match pcSlot?, f.lrExpr with
            | some pcE, some lr0 => ent H (eqMod32 pcE lr0) && f.retOk S2
            | _, _ => false
          else goNext S2
  | .ldm rn rl wb _ =>
    if rn == Reg4.pc || rl.getLsbD 15 then false
    else
      let regs := regListIndices rl
      let n := 4 * regs.length
      match S.reg rn with
      | none => false
      | some base =>
        if !f.memAccessOk S base n 4 false then false
        else
          let S1 := regs.zipIdx.foldl (fun st (r, j) => writeFresh st r (x0 + j) (2 ^ 32)) S
          let S2 := if wb && !rl.getLsbD rn.val then S1.setReg rn (base.add (.lit (Int.ofNat n))) else S1
          goNext S2
  | .stm rn rl wb _ =>
    if rn == Reg4.pc || rl.getLsbD 15 then false
    else
      let regs := regListIndices rl
      let n := 4 * regs.length
      match S.reg rn with
      | none => false
      | some base =>
        if !f.memAccessOk S base n 4 true then false
        else
          let S1 := if f.capCovers S base n 4 true then S else S.clearSlots
          let S2 := if wb then S1.setReg rn (base.add (.lit (Int.ofNat n))) else S1
          goNext S2
  | .b imm width =>
    Lower.checkBranch imm width (f.pcOf k) S.it fun q =>
      match f.indexOfPc q.pc with
      | some k' => f.edgeOk k k' { S with it := q.it }
      | none => false
  | .bCond cond imm width =>
    if inIT then false
    else
      let takenFact := S.flags.bind fun fl => condFact H fl cond true
      let fallFact := S.flags.bind fun fl => condFact H fl cond false
      let St := match takenFact with | some p => S.addFacts [p] | none => S
      let Sf := match fallFact with | some p => S.addFacts [p] | none => S
      let takenOk :=
        if ent (f.hypsOf St) .ff then true
        else
          Lower.checkConditional cond imm width (f.pcOf k) true fun q =>
            match f.indexOfPc q.pc with
            | some k' => f.edgeOk k k' { St with it := q.it }
            | none => false
      let fallOk :=
        if ent (f.hypsOf Sf) .ff then true
        else
          Lower.checkConditional cond imm width (f.pcOf k) false fun q =>
            q.pc == f.pcOf (k + 1) && f.edgeOk k (k + 1) { Sf with it := q.it }
      takenOk && fallOk
  | .cbz nz rn imm =>
    if inIT then false
    else
      let (fT, fF) := match S.reg rn with
        | some e =>
          let u32 := ent H (.le (.lit 0) e) && ent H (.lt e (.lit (2 ^ 32)))
          let eq0 := if u32 then Constr.eq e (.lit 0) else eqMod32 e (.lit 0)
          if nz then (some (.not eq0), some eq0) else (some eq0, some (.not eq0))
        | none => (none, none)
      let St := match fT with | some p => S.addFacts [p] | none => S
      let Sf := match fF with | some p => S.addFacts [p] | none => S
      let takenOk :=
        if ent (f.hypsOf St) .ff then true
        else
          Lower.checkCompareBranch nz rn imm (f.pcOf k) true fun q =>
            match f.indexOfPc q.pc with
            | some k' => f.edgeOk k k' { St with it := q.it }
            | none => false
      let fallOk :=
        if ent (f.hypsOf Sf) .ff then true
        else
          Lower.checkCompareBranch nz rn imm (f.pcOf k) false fun q =>
            q.pc == f.pcOf (k + 1) && f.edgeOk k (k + 1) { Sf with it := q.it }
      takenOk && fallOk
  | .bl imm =>
    let tgt := (f.pcOf k + 4#32) + BitVec.ofInt 32 imm
    match f.callees.lookup tgt with
    | none => false
    | some σg =>
      match f.applyCall S σg nextIt with
      | some S' => f.edgeOk k (k + 1) S'
      | none => false
  | .blx rm =>
    -- Indirect Thumb function-pointer call: `rm` must equal `tgt ||| 1` for a verified callee `tgt`
    match S.reg rm with
    | none => false
    | some re =>
      match f.callees.find? (fun p => ent H (eqMod32 re (.lit (Int.ofNat (p.1.toNat + 1))))) with
      | none => false
      | some (_, σg) =>
        match f.applyCall S σg nextIt with
        | some S' => f.edgeOk k (k + 1) S'
        | none => false
  | .bx rm =>
    if nextIt != 0#8 then false
    else match S.reg rm, f.lrExpr with
    | some re, some lr0 => ent H (eqMod32 re lr0) && f.retOk S
    | _, _ => false
  | .fpUnsupported _ | .sysUnsupported _ _ => false

/-- The checker side of `spWriteGuard`: an instruction that writes SP must write a value the
    solver shows to be a multiple of 4 (SP bits [1:0] are always 0; the model has no step
    otherwise). A value loaded from memory is not known, so `LDR` to SP is refused. -/
def spGuard (f : Fn) (S : Ty) (i : Instr) : Bool :=
  let al (e : IExpr) : Bool := ent (f.hypsOf S) (.dvd 4 e)
  let wbAl (rn : Reg4) (mode : AddrMode) : Bool :=
    rn != Reg4.sp ||
      match S.reg rn, mode with
      | _, .off _ | _, .reg .. => true
      | some b, .pre imm | some b, .post imm => al (b.add (.lit imm))
      | none, _ => false
  match i with
  | .addImm rd rn imm .. =>
    rd != Reg4.sp || (S.reg rn).any fun a => al (a.add (.lit (Int.ofNat imm.toNat)))
  | .subImm rd rn imm .. =>
    rd != Reg4.sp || (S.reg rn).any fun a => al (a.sub (.lit (Int.ofNat imm.toNat)))
  | .addReg rd rn rm sh amt .. =>
    rd != Reg4.sp ||
      match S.reg rn, (S.reg rm).bind (fun e => evalShiftExpr e sh amt) with
      | some a, some b => al (a.add b)
      | _, _ => false
  | .movReg rd rm .. => rd != Reg4.sp || (S.reg rm).any al
  | .ldr _ _ rt rn mode _ => rt != Reg4.sp && wbAl rn mode
  | .str _ _ rn mode _ => wbAl rn mode
  | .ldrLit _ _ rt _ _ => rt != Reg4.sp
  | _ => true

/-- `stepBody` with the SP alignment check. -/
def stepExecuted (f : Fn) (k : Nat) (S : Ty) (i : Instr) : Bool :=
  f.spGuard S i && f.stepBody k S i

/-- Check instruction `k` of `f` against the decoded code image `c` under profile `prof`. -/
def instrOk (prof : Profile) (f : Fn) (c : Code) (k : Nat) : Bool :=
  match f.tyAt k, c.instr (f.pcOf k) with
  | some S, some i =>
    if (Lower.lowerFor prof i).isNone then false
    else if f.offOf (k + 1) != f.offOf k + i.width then false
    else
      let inIT := (S.it.toNat &&& 0xF) != 0
      let itIllegal :=
        match i with
        | .it .. => inIT
        | .cbz .. => inIT
        | .movReg _ _ true 2 => inIT
        | .bCond .. => inIT
        | _ => inIT && i.isBranch && ((S.it.toNat &&& 0xF) != 0b1000)
      if itIllegal then false
      else if !inIT then
        f.stepExecuted k S i
      else
        -- Inside an IT block: check both taken (executed) and not-taken (skipped) paths!
        let cond := BitVec.ofNat 4 (S.it.toNat >>> 4)
        let nextIt := State.itAdvance S.it
        let H := f.hypsOf S
        let takenFact := S.flags.bind fun fl => condFact H fl cond true
        let skipFact := S.flags.bind fun fl => condFact H fl cond false
        let St := match takenFact with | some p => S.addFacts [p] | none => S
        let Ss := match skipFact with | some p => S.addFacts [p] | none => S
        let takenOk := ent (f.hypsOf St) .ff || f.stepExecuted k St i
        let skipOk := ent (f.hypsOf Ss) .ff || f.edgeOk k (k + 1) { Ss with it := nextIt }
        takenOk && skipOk
  | _, _ => false

/-- Check the entire function `f` against decoded image `c` under profile `prof`. -/
def check (prof : Profile) (f : Fn) (c : Code) : Bool :=
  f.structOk &&
  (match f.tyAt 0 with
   | some S0 => f.sub (f.entryTy) S0 (f.inferSubst (f.entryTy) S0)
   | none => false) &&
  (List.range f.size).all (f.instrOk prof c)

end Fn

/-! ## Multi-function program checking (`Prog.check`) -/

abbrev Lib := List (Addr32 × Typed.Sig × Dom32)

def Fn.domIn (f : Fn) (L : Lib) : Dom32 :=
  (f.entry, f.byteSize) :: f.callees.flatMap fun p =>
    match L.lookup p.1 with
    | some (_, Dg) => Dg
    | none => []

def Fn.apartFrom (f : Fn) (Dg : Dom32) : Bool :=
  Dg.all fun r =>
    decide (f.byteSize ≤ (r.1 - f.entry).toNat ∧ r.2 ≤ (f.entry - r.1).toNat)

def Fn.callsOk (f : Fn) (L : Lib) : Bool :=
  f.callees.all fun p =>
    match L.lookup p.1 with
    | some (σ, Dg) => decide (σ = p.2) && f.apartFrom Dg
    | none => false

namespace Prog
def lib (L : Lib) : List Fn → Lib
  | [] => L
  | f :: fs => lib ((f.entry, f.sig, f.domIn L) :: L) fs

def check (prof : Profile) (c : Code) (L : Lib) : List Fn → Bool
  | [] => true
  | f :: fs => f.check prof c && f.callsOk L && check prof c ((f.entry, f.sig, f.domIn L) :: L) fs
end Prog

end NoCompiler.Armv7em
