import NoCompiler.A64.Rel.Main
import NoCompiler.Rel.Dag

/-!
# A shared-graph checker for straight-line AArch64 code

The AArch64 counterpart of `Rel/Dag.lean` (RISC-V). The tree terms of the general checker copy a
value into every use; in field arithmetic (each partial product feeds several sums, each carry
the next column) they grow so that the kernel cannot evaluate the check. Here a value is a
linear form `c + Σ kᵢ·xᵢ` modulo 2^64 over *atoms*, entries of a table built during the run (an
operation over linear forms of earlier atoms). Equal computations get equal linear forms.

Kernel-friendly: no hashing in the check. The atom an operation needs is looked up by a *hint*
(the index where an earlier run found it, `DAGCert.hints`, untrusted): the hint is used only if
the table holds that atom there, else the atom is appended. Commutative operations write their
operands in a fixed structural order (`Lin.lt'`).

The carry flag is tracked as a 0/1 word (`adds` sets it to the carry atom of its operands, `adc`
and `cinc` read it); the other flags are not, so a conditional branch fails the check.
Memory: each side's stores, latest first; a load reads the latest store at the same address and
width (8 bytes, or 1 for `ldrb` after `strb`), goes past a store it provably misses (a constant
distance, or two declared regions the precondition says are disjoint), else reads the entry
memory (an atom both sides share). At the return, every store footprint outside the stack zone
is read on both sides and the two reads must agree.

Calls into the image (`bl`) are followed (the callee is part of the domain), and so are forward
jumps (`b`); a loop runs out of fuel. `dagA_sound` (A64/Rel/DagSound.lean) proves
`A64.Rel.PartialEquiv`; its per-instruction part is the general checker's symbolic step
(`sym_sound`): a side here agrees in value with a tree side there.
-/
namespace NoCompiler.A64.Rel.Dag
open NoCompiler NoCompiler.Rel Arm64
open NoCompiler.Rel.Dag (Lin insT sumT carryW wrOf)

/-- A region: register (31 is sp), offset, length, writable (`Rel/Dag.lean`'s `Region`). -/
abbrev DRegion := NoCompiler.Rel.Dag.Region

/-! ## Atoms on an AArch64 entry state -/

/-- `Rel/Dag.lean`'s atoms and the overflow of a sum: `ovf is` is `⌊Σ xᵢ / 2^64⌋` (natural
    numbers) of the atoms `is` (a sorted multiset), so that the carries of a sum taken in any
    order meet (the carry of `x + y`, two sums of atoms, is `ovf (x ∪ y) − ovf x − ovf y`). -/
inductive Atom where
  | entry (r : Nat)
  | init (op : LdOp) (a : Lin)
  | carry (x y : Lin)
  | rop (op : ROp) (x y : Lin)
  | rwop (op : RWOp) (x y : Lin)
  | uop (op : UOp) (x : Lin)
  | sh (op : ShOp) (x : Lin) (n : Nat)
  | shw (op : ShWOp) (x : Lin) (n : Nat)
  | ovf (is : List Nat)
  deriving DecidableEq, Repr, Inhabited

def Atom.refs : Atom → List Nat
  | .entry _ => []
  | .init _ a => a.refs
  | .carry x y | .rop _ x y | .rwop _ x y => x.refs ++ y.refs
  | .uop _ x | .sh _ x _ | .shw _ x _ => x.refs
  | .ovf is => is

/-- The natural sum of the values `v i`. -/
def natSum (v : Nat → Word) : List Nat → Nat
  | [] => 0
  | i :: r => (v i).toNat + natSum v r

/-- An atom's value: `entry r` is register `r` at the entry (31 is sp), `init` a load from the
    entry memory `m`. -/
def aeval (e : Nat → Word) (m : Mem) (v : Nat → Word) : Atom → Word
  | .entry r => e r
  | .init op a => loadVal op m (a.eval v)
  | .carry x y => carryW (x.eval v) (y.eval v)
  | .rop op x y => evalR op (x.eval v) (y.eval v)
  | .rwop op x y => evalRW op (x.eval v) (y.eval v)
  | .uop op x => evalU op (x.eval v)
  | .sh op x n => evalSh op (x.eval v) n
  | .shw op x n => evalShW op (x.eval v) n
  | .ovf is => BitVec.ofNat 64 (natSum v is / 2 ^ 64)

/-- The values of the atoms of a table. -/
def avals (e : Nat → Word) (m : Mem) (T : Array Atom) (i : Nat) : Word :=
  if h : i < T.size then aeval e m (fun j => if j < i then avals e m T j else 0) T[i] else 0
termination_by i

/-- A structural order on linear forms (commutative operations are written one way). -/
def lpairLt : List (Nat × Word) → List (Nat × Word) → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | (i, k) :: r, (j, l) :: q =>
    if i < j then true else if j < i then false
    else if k.toNat < l.toNat then true else if l.toNat < k.toNat then false else lpairLt r q

def linLt (x y : Lin) : Bool :=
  if x.c.toNat < y.c.toNat then true else if y.c.toNat < x.c.toNat then false else lpairLt x.t y.t

/-! ## The table, looked up by hints -/

/-- The largest word. -/
def top : Nat := 2 ^ 64 - 1

/-- A bound (as a natural number) of a linear form whose atoms are bounded by `B`: the sum, when
    it does not wrap. -/
def linUb (B : Array Nat) (x : Lin) : Nat :=
  let s := x.c.toNat + (x.t.map fun p => p.2.toNat * B.getD p.1 top).sum
  if s < 2 ^ 64 then s else top

/-- A bound of an atom's value, from its operands' bounds (`B`). -/
def atomUb (B : Array Nat) : Atom → Nat
  | .carry _ _ => 1
  | .init .lbu _ => 255
  | .ovf is => (is.map fun i => B.getD i top).sum / 2 ^ 64
  | .rop .and x y => min (linUb B x) (linUb B y)
  | .rop .mulhu x y => min top (linUb B x * linUb B y / 2 ^ 64)
  | .rop .mul x y => if linUb B x * linUb B y < 2 ^ 64 then linUb B x * linUb B y else top
  | .sh .srli x n => linUb B x / 2 ^ n
  | _ => top

structure DS where
  tab : Array Atom := #[]
  /-- A bound of each atom's value (`atomUb` of the earlier bounds, re-checked at the end). -/
  bnd : Array Nat := #[]
  /-- Where each lookup's atom is (untrusted; recorded by a run with `gen`). -/
  hints : List Nat := []
  /-- Record the lookups (`used`) instead of following hints (finding atoms by search). -/
  gen : Bool := false
  used : Array Nat := #[]

/-- Append an atom (and its bound). -/
def DS.push (ds : DS) (a : Atom) : DS := { ds with tab := ds.tab.push a, bnd := ds.bnd.push (atomUb ds.bnd a) }

def intern (ds : DS) (a : Atom) : DS × Nat :=
  match ds.hints with
  | h :: hs =>
    if ds.tab[h]? = some a then ({ ds with hints := hs }, h)
    else ({ ds.push a with hints := hs }, ds.tab.size)
  | [] =>
    if ds.gen then
      match ds.tab.findIdx? (· == a) with
      | some i =>
        if ds.tab[i]? = some a then ({ ds with used := ds.used.push i }, i)
        else ({ ds.push a with used := ds.used.push ds.tab.size }, ds.tab.size)
      | none => ({ ds.push a with used := ds.used.push ds.tab.size }, ds.tab.size)
    else (ds.push a, ds.tab.size)

def mkAtom (ds : DS) (a : Atom) : DS × Lin :=
  let (ds', i) := intern ds a
  (ds', Lin.atom i)

def commutes (op : ROp) : Bool :=
  match op with
  | .mul | .mulhu | .mulh | .and | .or | .xor => true
  | _ => false

/-- `x op y` with `x`, `y` in a fixed order (for commutative operations). -/
def ordered (op : ROp) (x y : Lin) : Atom := if linLt y x then .rop op y x else .rop op x y

/-- `m` keeps the low bits of every number up to `u`. -/
def keeps (m : Word) (u : Nat) : Bool :=
  let k := Nat.log2 u + 1
  decide (u < 2 ^ 64) && m.toNat % 2 ^ k == 2 ^ k - 1

/-- A register-register operation: constants folded, `add`/`sub`/multiplication by a constant
    linear, `and`/`or`/`xor` with 0 or −1 simplified, else an atom. -/
def dRop (ds : DS) (op : ROp) (x y : Lin) : DS × Lin :=
  if x.isConst && y.isConst then (ds, .const (evalR op x.c y.c)) else
  match op with
  | .add => (ds, x.add y)
  | .sub => (ds, x.sub y)
  | .mul =>
    if y.isConst then (ds, x.scale y.c) else if x.isConst then (ds, y.scale x.c)
    else mkAtom ds (ordered .mul x y)
  | .and =>
    if y == .const (-1) then (ds, x) else if x == .const (-1) then (ds, y)
    -- a mask that keeps every bit the operand's bound allows
    else if y.isConst && keeps y.c (linUb ds.bnd x) then (ds, x)
    else if y == .const 0 || x == .const 0 then (ds, .const 0)
    else mkAtom ds (ordered .and x y)
  | .or =>
    if y == .const 0 then (ds, x) else if x == .const 0 then (ds, y)
    else mkAtom ds (ordered .or x y)
  | .xor =>
    if y == .const 0 then (ds, x) else if x == .const 0 then (ds, y)
    else if y == .const (-1) then (ds, (Lin.const (-1)).sub x)
    else if x == .const (-1) then (ds, (Lin.const (-1)).sub y)
    else mkAtom ds (ordered .xor x y)
  | op => mkAtom ds (if commutes op then ordered op x y else .rop op x y)

/-- A shift by a constant: `slli` is a multiplication. -/
def dSh (ds : DS) (op : ShOp) (x : Lin) (n : Nat) : DS × Lin :=
  if x.isConst then (ds, .const (evalSh op x.c n)) else
  match op with
  | .slli => (ds, x.scale (BitVec.twoPow 64 n))
  | op => if n = 0 ∧ (op = .srli ∨ op = .srai) then (ds, x) else mkAtom ds (.sh op x n)

/-- A sum of atoms (coefficients 1, no constant): its atoms. -/
def unitSum (x : Lin) : Option (List Nat) :=
  if x.c = 0 ∧ x.t.all (fun p => p.2 == 1) then some x.refs else none

/-- Insertion into a sorted list (duplicates kept). -/
def insSort (i : Nat) : List Nat → List Nat
  | [] => [i]
  | j :: r => if i ≤ j then i :: j :: r else j :: insSort i r

/-- The overflow of a sum of the atoms `is` (sorted): 0 for at most one atom. -/
def dOvf (ds : DS) (is : List Nat) : DS × Lin :=
  match is with
  | [] | [_] => (ds, .const 0)
  | is => mkAtom ds (.ovf is)

/-- The carry out of `x + y` (0 or 1): for two sums of atoms, the difference of overflows. -/
def dCarry (ds : DS) (x y : Lin) : DS × Lin :=
  if x.isConst && y.isConst then (ds, .const (carryW x.c y.c)) else
  match unitSum x, unitSum y with
  | some ix, some iy =>
    let (d1, oxy) := dOvf ds ((ix ++ iy).foldr insSort [])
    let (d2, ox) := dOvf d1 ix
    let (d3, oy) := dOvf d2 iy
    (d3, (oxy.sub ox).sub oy)
  | _, _ => mkAtom ds (if linLt y x then .carry y x else .carry x y)

/-! ## Memory -/

/-- The address `a` as `entry r + k`. -/
def baseOf (T : Array Atom) (a : Lin) : Option (Nat × Word) :=
  match a.t with
  | [(i, k)] =>
    if k = 1 then
      match T[i]? with
      | some (.entry r) => some (r, a.c)
      | _ => none
    else none
  | _ => none

def regionOf (R : List DRegion) (r : Nat) (k : Word) (n : Nat) : Option Nat :=
  R.findIdx? fun (r', off, len, _) => r' == r && decide ((k - off).toNat + n ≤ len)

/-- The `n` bytes at `a` miss the `w` bytes at `b`. -/
def misses (T : Array Atom) (R : List DRegion) (a : Lin) (n : Nat) (b : Lin) (w : Nat) : Bool :=
  (a.t == b.t && (List.range n).all fun i => decide (w ≤ ((a.c - b.c).toNat + i) % 2 ^ 64)) ||
    match baseOf T a, baseOf T b with
    | some (ra, ka), some (rb, kb) =>
      match regionOf R ra ka n, regionOf R rb kb w with
      | some i, some j => i != j && (wrOf R i || wrOf R j)
      | _, _ => false
    | _, _ => false

/-- A load of `op` (`ld` or `lbu`) at `a` through the stores (latest first). -/
def dLoad (ds : DS) (R : List DRegion) (op : LdOp) (a : Lin) : List (Lin × Nat × Lin) → Option (DS × Lin)
  | [] => some (mkAtom ds (.init op a))
  | (b, w, x) :: rest =>
    if a == b && w == 8 && op == .ld then some (ds, x)
    else if a == b && w == 1 && op == .lbu then some (dRop ds .and x (.const 0xff))
    else if misses ds.tab R a op.width b w then dLoad ds R op a rest
    else none

/-- What the `w` bytes at `a` hold: `some (some x)` the latest store there (exactly), `some none`
    the entry memory (every store misses them), `none` unknown. -/
def readFoot (T : Array Atom) (R : List DRegion) (a : Lin) (w : Nat) :
    List (Lin × Nat × Lin) → Option (Option Lin)
  | [] => some none
  | (b, w', x) :: rest =>
    if a == b && w == w' then some (some x)
    else if misses T R a w b w' then readFoot T R a w rest
    else none

/-! ## Running one side -/

structure ASide where
  /-- x0 to x30 and sp (31). -/
  regs : Nat → Lin
  /-- The carry flag as a 0/1 word, when known. -/
  carry : Option Lin := none
  stores : List (Lin × Nat × Lin) := []

def ASide.get (σ : ASide) : Arm64.Reg → Lin
  | .gpr i => if i.toNat < 31 then σ.regs i.toNat else .const 0
  | .sp => σ.regs 31
  | .xzr => .const 0

def ASide.set (σ : ASide) : Arm64.Reg → Lin → ASide
  | .gpr i, x => if i.toNat < 31 then { σ with regs := fun q => if q = i.toNat then x else σ.regs q } else σ
  | .sp, x => { σ with regs := fun q => if q = 31 then x else σ.regs q }
  | .xzr, _ => σ

/-- A shifted register operand at 64 bits (`shiftT .W64`). -/
def dShift (ds : DS) (x : Lin) : ShiftType → Nat → DS × Lin
  | .LSL, amt => dSh ds .slli x (amt % 64)
  | .LSR, amt => dSh ds .srli x (amt % 64)
  | .ASR, amt => dSh ds .srai x (amt % 64)
  | .ROR, amt => dSh ds .rori x (amt % 64)

/-- The effective address and the write-back (`addrT`), at 64 bits; register offsets shifted
    left only (`LSL`/`UXTX`/`SXTX`). -/
def dAddr (ds : DS) (σ : ASide) : AddrMode → Option (DS × Lin × Option (Arm64.Reg × Lin))
  | .Offset b off => some (ds, (σ.get b).add (.const off), none)
  | .UnscaledOffset b off => some (ds, (σ.get b).add (.const off), none)
  | .PreIndex b off =>
    let ea := (σ.get b).add (.const off)
    some (ds, ea, some (b, ea))
  | .PostIndex b off => some (ds, σ.get b, some (b, (σ.get b).add (.const off)))
  | .RegOffset b ix ext amt =>
    match ext with
    | .UXTX | .SXTX =>
      let (ds', y) := dSh ds .slli (σ.get ix) amt
      some (ds', (σ.get b).add y, none)
    | _ => none

def dWb (σ : ASide) : Option (Arm64.Reg × Lin) → ASide
  | some (b, x) => σ.set b x
  | none => σ

/-- The load of a register at a width: 64-bit `ldr x`, and `ldrb w` (zero-extended). -/
def ldOpOf : RegWidth → MemWidth → Bool → Option LdOp
  | .W64, .X64, false => some .ld
  | .W32, .B8, false => some .lbu
  | _, _, _ => none

/-- `add`/`sub` and the carry of `adds`/`subs` (`subs`: no borrow, `1 − [x <u y]`). -/
def dAddSub (ds : DS) (σ : ASide) (op : AddSubOp) (rd : Arm64.Reg) (x y : Lin) : DS × ASide :=
  match op with
  | .ADD => (ds, σ.set rd (x.add y))
  | .SUB => (ds, σ.set rd (x.sub y))
  | .ADDS =>
    let (ds', c) := dCarry ds x y
    (ds', { σ.set rd (x.add y) with carry := some c })
  | .SUBS =>
    let (ds', b) := dRop ds .sltu x y
    (ds', { σ.set rd (x.sub y) with carry := some ((Lin.const 1).sub b) })

/-- The logical operations at 64 bits (`logicT`); `ands`/`bics` clear the carry. -/
def dLogic (ds : DS) (σ : ASide) (op : LogicalOp) (rd : Arm64.Reg) (x y : Lin) : DS × ASide :=
  let ny := (Lin.const (-1)).sub y
  let (ds', r) := match op with
    | .AND | .ANDS => dRop ds .and x y
    | .BIC | .BICS => dRop ds .and x ny
    | .ORR => dRop ds .or x y
    | .ORN => dRop ds .or x ny
    | .EOR => dRop ds .xor x y
    | .EON => dRop ds .xor x ny
  match op with
  | .ANDS | .BICS => (ds', { σ.set rd r with carry := some (.const 0) })
  | _ => (ds', σ.set rd r)

/-- One instruction other than a control transfer: the new table and side. -/
def dStep (ds : DS) (R : List DRegion) (pc : Word) (σ : ASide) : Arm64.Instr → Option (DS × ASide)
  | .nop => some (ds, σ)
  | .adr page rd off =>
    some (ds, σ.set rd (.const ((if page then pc &&& 0xfffffffffffff000#64 else pc) + off)))
  | .addSubImm .W64 op rd rn imm sh =>
    some (dAddSub ds σ op rd (σ.get rn)
      (.const (if sh then (imm.zeroExtend 64) <<< 12 else imm.zeroExtend 64)))
  | .addSubShift .W64 op rd rn rm st amt =>
    let (ds1, y) := dShift ds (σ.get rm) st amt
    some (dAddSub ds1 σ op rd (σ.get rn) y)
  | .addSubCarry .W64 op rd rn rm =>
    match σ.carry, op with
    | some c, .ADD => some (ds, σ.set rd (((σ.get rn).add (σ.get rm)).add c))
    | some c, .SUB =>
      some (ds, σ.set rd (((σ.get rn).add ((Lin.const (-1)).sub (σ.get rm))).add c))
    | _, _ => none
  | .logicalImm .W64 op rd rn mask => some (dLogic ds σ op rd (σ.get rn) (.const mask))
  | .logicalShift .W64 op rd rn rm st amt =>
    let (ds1, y) := dShift ds (σ.get rm) st amt
    some (dLogic ds1 σ op rd (σ.get rn) y)
  | .moveWide .W64 .MOVZ rd imm hw => some (ds, σ.set rd (.const ((imm.zeroExtend 64) <<< hw)))
  | .moveWide .W64 .MOVN rd imm hw => some (ds, σ.set rd (.const (~~~((imm.zeroExtend 64) <<< hw))))
  | .moveWide .W64 .MOVK rd imm hw =>
    let x := σ.get rd
    if x.isConst then
      some (ds, σ.set rd (.const ((x.c &&& ~~~(0xffff#64 <<< hw)) ||| ((imm.zeroExtend 64) <<< hw))))
    else none
  | .moveWide .W32 .MOVZ rd imm hw =>
    some (ds, σ.set rd (.const ((((imm.zeroExtend 64) <<< hw).setWidth 32).setWidth 64)))
  | .moveWide .W32 .MOVN rd imm hw =>
    some (ds, σ.set rd (.const (((~~~((imm.zeroExtend 64) <<< hw)).setWidth 32).setWidth 64)))
  | .bitfield .W64 op rd rn immr imms =>
    let src := σ.get rn
    let r := immr % 64
    let s := imms % 64
    if op == .UBFM && s + 1 == 64 then some (let (d, x) := dSh ds .srli src r; (d, σ.set rd x))
    else if op == .SBFM && s + 1 == 64 then some (let (d, x) := dSh ds .srai src r; (d, σ.set rd x))
    else if op == .UBFM && r > s && s + 1 == r then
      some (let (d, x) := dSh ds .slli src (64 - r); (d, σ.set rd x))
    else if op == .UBFM && s ≥ r then
      let fieldMask : Word := BitVec.ofNat 64 (Nat.shiftLeft 1 (s - r + 1) - 1)
      let (d1, x1) := dSh ds .srli src r
      let (d2, x2) := dRop d1 .and x1 (.const fieldMask)
      some (d2, σ.set rd x2)
    else if op == .UBFM then
      let lowMask : Word := BitVec.ofNat 64 (Nat.shiftLeft 1 (s + 1) - 1)
      let (d1, x1) := dRop ds .and src (.const lowMask)
      let (d2, x2) := dSh d1 .slli x1 (64 - r)
      some (d2, σ.set rd x2)
    else none
  | .extr .W64 rd rn rm lsb =>
    let k := lsb % 64
    if k = 0 then some (ds, σ.set rd (σ.get rm))
    else if rn = rm then some (let (d, x) := dSh ds .rori (σ.get rn) k; (d, σ.set rd x))
    else
      let (d1, a) := dSh ds .srli (σ.get rm) k
      let (d2, b) := dSh d1 .slli (σ.get rn) (64 - k)
      let (d3, x) := dRop d2 .or a b
      some (d3, σ.set rd x)
  | .condSelect .W64 .CSINC rd rn rm cond =>
    -- `cinc rd, rn, cs|cc`: rn plus the carry (or its complement)
    match σ.carry with
    | some c =>
      if rn = rm then
        match cond with
        | .CC => some (ds, σ.set rd ((σ.get rn).add c))
        | .CS => some (ds, σ.set rd (((σ.get rn).add (.const 1)).sub c))
        | _ => none
      else none
    | none => none
  | .dataProc3 .W64 op rd rn rm ra =>
    let n := σ.get rn
    let m := σ.get rm
    let a := σ.get ra
    match op with
    | .MADD => some (let (d, p) := dRop ds .mul n m; (d, σ.set rd (a.add p)))
    | .MSUB => some (let (d, p) := dRop ds .mul n m; (d, σ.set rd (a.sub p)))
    | .UMULH => some (let (d, p) := dRop ds .mulhu n m; (d, σ.set rd p))
    | .SMULH => some (let (d, p) := dRop ds .mulh n m; (d, σ.set rd p))
    | _ => none
  | .ldr w sz signed rt addr =>
    match ldOpOf w sz signed, dAddr ds σ addr with
    | some op, some (ds1, ea, nb) =>
      match dLoad ds1 R op ea σ.stores with
      | some (ds2, x) => some (ds2, (dWb σ nb).set rt x)
      | none => none
    | _, _ => none
  | .str sz rt addr =>
    match sz with
    | .X64 | .B8 =>
      match dAddr ds σ addr with
      | some (ds1, ea, nb) => some (ds1, dWb { σ with stores := (ea, sz.bytes, σ.get rt) :: σ.stores } nb)
      | none => none
    | _ => none
  | .ldp .W64 false rt1 rt2 addr =>
    match dAddr ds σ addr with
    | some (ds1, ea, nb) =>
      match dLoad ds1 R .ld ea σ.stores with
      | some (ds2, x1) =>
        match dLoad ds2 R .ld (ea.add (.const 8)) σ.stores with
        | some (ds3, x2) => some (ds3, ((dWb σ nb).set rt1 x1).set rt2 x2)
        | none => none
      | none => none
    | none => none
  | .stp .W64 rt1 rt2 addr =>
    match dAddr ds σ addr with
    | some (ds1, ea, nb) =>
      some (ds1, dWb { σ with stores := (ea.add (.const 8), 8, σ.get rt2) :: (ea, 8, σ.get rt1) :: σ.stores } nb)
    | none => none
  | _ => none

/-- Where control goes after `i` at `pc` when it is a jump: `b`, `bl` (into the image), or a
    `ret`/`br` to a known address. `none`: not a jump. -/
def dJump (pc : Word) (σ : ASide) : Arm64.Instr → Option (ASide × Word)
  | .b off => some (σ, pc + off)
  | .bl off => some (σ.set Arm64.Reg.lr (.const (pc + 4)), pc + off)
  | .ret rn | .br rn => if (σ.get rn).isConst then some (σ, (σ.get rn).c) else none
  | _ => none

/-- `ret rn`/`br rn` to the entry's return address (atom `ira`). -/
def isRet (σ : ASide) (ira : Nat) : Arm64.Instr → Bool
  | .ret rn | .br rn => σ.get rn == Lin.atom ira
  | _ => false

def dRun (c : Code) (D : Dom) (R : List DRegion) (ira : Nat) :
    Nat → DS → ASide → Word → Option (DS × ASide)
  | 0, _, _, _ => none
  | n + 1, ds, σ, pc =>
    if D.mem pc then
      match A64.instrAt c pc with
      | none => none
      | some i =>
        if isRet σ ira i then some (ds, σ) else
        match dJump pc σ i with
        | some (σ', pc') => dRun c D R ira n ds σ' pc'
        | none =>
          match dStep ds R pc σ i with
          | some (ds', σ') => dRun c D R ira n ds' σ' (pc + 4)
          | none => none
    else none

/-! ## The check -/

structure DAGCert where
  outs : List Reg
  zone : Nat
  /-- Regions the precondition declares pairwise disjoint (buffers, the stack): register (31 is
      sp), offset, length, writable. -/
  regions : List DRegion
  fuel : Nat := 4096
  /-- The lookups' hints (untrusted). -/
  hints : List Nat := []

/-- Each atom refers to earlier ones only, and its bound is `atomUb` of the earlier bounds. -/
def wfTab (T : Array Atom) (B : Array Nat) : Bool :=
  T.size == B.size && (List.range T.size).all fun i =>
    (T[i]?.map fun a => a.refs.all (· < i) && B[i]? == some (atomUb B a)).getD false

/-- The entry side: register `r` is the atom `entry r`, table `entry 0 … entry 31`. -/
def entryTab : Array Atom := (List.range 32).toArray.map Atom.entry
def entryBnd : Array Nat := (List.range 32).toArray.map fun _ => top
def entrySide : ASide := { regs := fun r => if r < 32 then Lin.atom r else .const 0 }

/-- The stores outside the stack zone (the `zone` bytes below the entry sp). -/
def outside (T : Array Atom) (zone : Nat) (st : List (Lin × Nat × Lin)) : List (Lin × Nat × Lin) :=
  st.filter fun (a, w, _) =>
    match baseOf T a with
    | some (31, k) => !decide ((k + BitVec.ofNat 64 zone).toNat + w ≤ zone)
    | _ => true

/-- Every store footprint outside the zone holds the same on both sides. -/
def memAgree (T : Array Atom) (R : List DRegion) (zone : Nat) (stL stR : List (Lin × Nat × Lin)) : Bool :=
  (outside T zone stL ++ outside T zone stR).all fun (a, w, _) =>
    (w == 8 || w == 1) &&
      match readFoot T R a w stL, readFoot T R a w stR with
      | some x, some y => x == y
      | _, _ => false

def dagRunA (cL : Code) (DL : Dom) (eL : Word) (cR : Code) (DR : Dom) (eR : Word) (C : DAGCert)
    (gen : Bool) : Option (DS × ASide × ASide) := do
  let ds0 : DS := { tab := entryTab, bnd := entryBnd, hints := C.hints, gen := gen }
  let (ds1, σL) ← dRun cL DL C.regions 30 C.fuel ds0 entrySide eL
  let (ds2, σR) ← dRun cR DR C.regions 30 C.fuel ds1 entrySide eR
  pure (ds2, σL, σR)

def dagCheckA (cL : Code) (DL : Dom) (eL : Word) (cR : Code) (DR : Dom) (eR : Word) (C : DAGCert) : Bool :=
  match dagRunA cL DL eL cR DR eR C false with
  | none => false
  | some (ds, σL, σR) =>
    wfTab ds.tab ds.bnd &&
      (C.outs ++ preservedRegs).all (fun r => σL.regs r.val == σR.regs r.val) &&
      memAgree ds.tab C.regions C.zone σL.stores σR.stores

/-- The hints of a certificate: one search run's lookups (untrusted). -/
def hintsOf (cL : Code) (DL : Dom) (eL : Word) (cR : Code) (DR : Dom) (eR : Word) (C : DAGCert) : List Nat :=
  match dagRunA cL DL eL cR DR eR { C with hints := [] } true with
  | some (ds, _, _) => ds.used.toList
  | none => []

/-! ## The precondition -/

def inRegion (s : Arm64.State) (g : DRegion) (x : Word) : Prop :=
  (x - (Rel.Gen.regN (M := mach) s g.1 + g.2.1)).toNat < g.2.2.1

/-- The declared regions are disjoint on the entry state, pairwise among the pairs with a
    writable member. -/
def RegionsOk (R : List DRegion) (s : Arm64.State) : Prop :=
  ∀ i j (hi : i < R.length) (hj : j < R.length), i ≠ j → (R[i].2.2.2 || R[j].2.2.2) = true →
    ∀ x, inRegion s R[i] x → ¬ inRegion s R[j] x

end NoCompiler.A64.Rel.Dag
