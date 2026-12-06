import NoCompiler.ISA.RV64.Lower
import NoCompiler.Generic.Transfer

/-!
Calls, tail calls and returns of the RV64 typed checker through the shared lowering (M6d).

`jal ra`, `jalr ra`, `jalr zero` (tail calls and `ret`) are checked by interpreting their lowered
micro-operations (`NoCompiler/RV64/Lower.lean`) with `Generic.Transfer` on a small abstract
state: the instruction's pc, what the lowering's temporary holds, whether `ra` was written
with the return address, and where the pc went. The step's execution, its permissions and its
successor (`(s.setReg ra (pc + 4)).setPc t` with `t` one of the checked targets) come from the
lowering's correspondence (`Typed/Sound/Link.lean`, `Generic.Transfer.checkInstruction_sound`);
the call rule itself (`Fn.callAt`, `Fn.tailAt`, `Fn.ret`) is applied to the target, as before.
-/
namespace NoCompiler.Typed.Link

open NoCompiler.Shared

abbrev LReg := RV64.Lower.Reg

/-- The possible values of a jump target: one of finitely many words, or the entry's return
    address. -/
inductive Tgt
  | words (ws : List Word)
  | entryRa
  deriving DecidableEq

/-- Every word of a target is a multiple of 4 (the entry's return address is, by `Entry`). -/
def Tgt.aligned : Tgt → Bool
  | .words ws => ws.all fun w => decide (NoCompiler.aligned w 4)
  | .entryRa => true

/-- The abstract state of a call, tail call or return. -/
structure LQ where
  /-- The instruction's pc. -/
  pc : Word
  /-- What the lowering's temporary holds (`none`: 0). -/
  tmp : Option Tgt := none
  /-- `ra` holds `pc + 4`. -/
  linked : Bool := false
  /-- Where the pc went (`none`: still `pc`). -/
  jump : Option Tgt := none

/-- The register and offset of a register jump target `(rs + off) & ~1` (`Lower.lower`'s `jalr`). -/
def regJump : VExp 64 LReg → Option (Reg × BitVec 12)
  | .bin .and (.bin .add (.reg (some rs)) (.lit c)) (.lit m) =>
    if m = ~~~1 ∧ (c.setWidth 12).signExtend 64 = c then some (rs, c.setWidth 12) else none
  | _ => none

def known (q : LQ) (e : VExp 64 LReg) : Option Word :=
  Generic.Known.eval (fun _ => none) q.pc (fun _ => none) e

/-- The temporary: the jump target before the pc changes, cleared after. -/
def tmpStep (tgt : Reg → BitVec 12 → Option Tgt) (q : LQ) (e : VExp 64 LReg) : Option LQ :=
  if q.jump.isNone then
    if q.tmp.isNone && !q.linked then
      (regJump e).bind fun p => (tgt p.1 p.2).map fun t => { q with tmp := some t }
    else none
  else if e = .lit 0 then some { q with tmp := none } else none

def guardStep (q : LQ) (c : CExp 64 LReg) : Option LQ :=
  if c = RV64.Lower.aligned4 (.reg none) then
    if q.tmp.any Tgt.aligned then some q else none
  else if q.jump.isNone && Generic.Known.cond (fun _ => none) q.pc (fun _ => none) c = some true then
    some q
  else none

def linkStep (q : LQ) (r : Reg) (e : VExp 64 LReg) : Option LQ :=
  if r = 1 ∧ q.linked = false ∧ q.jump.isNone ∧ known q e = some (q.pc + 4) then
    some { q with linked := true }
  else none

def pcStep (q : LQ) (e : VExp 64 LReg) : Option LQ :=
  if q.jump.isNone then
    if e = .reg none then q.tmp.map fun t => { q with jump := some t }
    else (known q e).map fun t => { q with jump := some (.words [t]) }
  else none

def step (tgt : Reg → BitVec 12 → Option Tgt) (q : LQ) : RV64.Lower.Op → Option LQ
  | .setReg none e => tmpStep tgt q e
  | .setReg (some r) e => linkStep q r e
  | .guard c => guardStep q c
  | .setPc e => pcStep q e
  | _ => none

def transfer (tgt : Reg → BitVec 12 → Option Tgt) : Generic.Transfer 64 LReg RV64.Lower.Opaque LQ where
  step := step tgt
  assume q _ _ := some q

/-- The lowered run of `i` at `pc` ends with the temporary cleared, in a state `post` accepts.
    `tgt rs off` gives the possible values of the register jump target `(rs + off) & ~1`. -/
def flow (tgt : Reg → BitVec 12 → Option Tgt) (i : Instr) (pc : Word) (post : LQ → Bool) : Bool :=
  RV64.Lower.isa.checkTransfer i fun ops =>
    (transfer tgt).check ops { pc } fun q => q.tmp.isNone && post q

/-- No register jump. -/
def noTgt : Reg → BitVec 12 → Option Tgt := fun _ _ => none

/-- `ret` (`jalr zero, 0(ra)`): the target is the entry's return address. -/
def retTgt : Reg → BitVec 12 → Option Tgt := fun rs off =>
  if rs = 1 ∧ off = 0 then some .entryRa else none

end NoCompiler.Typed.Link
