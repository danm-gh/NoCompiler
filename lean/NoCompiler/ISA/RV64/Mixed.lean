import NoCompiler.Rel.Composition.CallProof

/-! An opt-in RV64 execution model for mixed-width integer instructions, floating-point memory
operations and bit transfers, the A extension's LR/SC/AMO, and an unspecified deterministic step
for the instructions it does not model (`Operation.unmodeled`, `unmodeledClass`). The existing
typed checker uses the base model. The modelling choices and their reasons are in
docs/implementation/isa/rv64.md. -/
namespace NoCompiler.Rel.RV64Mixed

/-- The read-modify-write operation of an AMO. -/
inductive AmoOp where
  | swap | add | xor | and | or | min | max | minu | maxu
  deriving DecidableEq, Repr

inductive Width where
  | compressed | ordinary
  deriving DecidableEq, Repr

inductive Operation where
  | integer (instr : Instr)
  | flw (fd rs1 : Reg) (off : BitVec 12)
  | fsw (rs1 fs2 : Reg) (off : BitVec 12)
  | fmvToFp (isDouble : Bool) (fd rs1 : Reg)
  | fmvFromFp (isDouble : Bool) (rd fs1 : Reg)
  | fld (fd rs1 : Reg) (off : BitVec 12)
  | fsd (rs1 fs2 : Reg) (off : BitVec 12)
  /-- `lr.w`/`lr.d`: a load that sets the reservation to its address. -/
  | lr (double : Bool) (rd rs1 : Reg)
  /-- `sc.w`/`sc.d`: store and write 0 to `rd` if the reservation is this address, else write 1;
      the reservation is cleared either way. -/
  | sc (double : Bool) (rd rs1 rs2 : Reg)
  /-- `amo<op>.w`/`.d`: read-modify-write; `rd` gets the old value. -/
  | amo (op : AmoOp) (double : Bool) (rd rs1 rs2 : Reg)
  /-- An instruction of `unmodeledClass` (floating-point arithmetic, FP CSR accesses, `fence`):
      one `unmodeledStep` on the registers and `fcsr`. -/
  | unmodeled (raw : Width × BitVec 32)
  deriving DecidableEq, Repr

def Width.bytes : Width → Word
  | .compressed => 2
  | .ordinary => 4

private def field (word low bits : Nat) : Nat := (word >>> low) % (2 ^ bits)
private def regField (word low : Nat) : Reg := ⟨field word low 5, Nat.mod_lt _ (by decide)⟩
private def shortReg (word low : Nat) : Reg := ⟨8 + field word low 3, by
  have h := Nat.mod_lt (word >>> low) (by decide : 0 < 2 ^ 3)
  unfold field
  omega⟩

private def decodeCompressed (w : Nat) : Option Operation := do
  let f := field w 13 3
  let rd := regField w 7
  let rs2 := regField w 2
  let bit := field w 12 1
  let imm6 : BitVec 12 := (BitVec.ofNat 6 (bit * 32 + field w 2 5)).signExtend 12
  let wideOff : BitVec 12 := BitVec.ofNat 12 (field w 10 3 * 8 + field w 5 2 * 64)
  let loadStack : BitVec 12 := BitVec.ofNat 12 (field w 2 3 * 64 + bit * 32 + field w 5 2 * 8)
  let storeStack : BitVec 12 := BitVec.ofNat 12 (field w 7 3 * 64 + field w 10 3 * 8)
  let wordOff : BitVec 12 := BitVec.ofNat 12 (field w 10 3 * 8 + field w 6 1 * 4 + field w 5 1 * 64)
  let wordStack : BitVec 12 := BitVec.ofNat 12 (field w 2 2 * 64 + bit * 32 + field w 4 3 * 4)
  let wordStoreStack : BitVec 12 := BitVec.ofNat 12 (field w 7 2 * 64 + field w 9 4 * 4)
  match w % 4, f with
  | 0, 0 =>
    let off := field w 7 4 * 64 + field w 11 2 * 16 + field w 5 1 * 8 + field w 6 1 * 4
    if off = 0 then none
    else some (.integer (.iop .addi (shortReg w 2) Reg.sp (BitVec.ofNat 12 off)))
  | 0, 1 => some (.fld (shortReg w 2) (shortReg w 7) wideOff)
  | 0, 2 => some (.integer (.load .lw (shortReg w 2) (shortReg w 7) wordOff))
  | 0, 3 => some (.integer (.load .ld (shortReg w 2) (shortReg w 7) wideOff))
  | 0, 5 => some (.fsd (shortReg w 7) (shortReg w 2) wideOff)
  | 0, 6 => some (.integer (.store .sw (shortReg w 7) (shortReg w 2) wordOff))
  | 0, 7 => some (.integer (.store .sd (shortReg w 7) (shortReg w 2) wideOff))
  | 1, 0 => some (.integer (.iop .addi rd rd imm6))
  | 1, 1 => if rd = 0 then none else some (.integer (.addiw rd rd imm6))
  | 1, 2 => some (.integer (.iop .addi rd 0 imm6))
  | 1, 3 =>
    let off : BitVec 10 := BitVec.ofNat 10 (bit * 512 + field w 3 2 * 128 +
      field w 5 1 * 64 + field w 2 1 * 32 + field w 6 1 * 16)
    if rd = Reg.sp ∧ off ≠ 0 then some (.integer (.iop .addi rd rd (off.signExtend 12)))
    else if rd ≠ 0 ∧ rd ≠ Reg.sp ∧ bit * 32 + field w 2 5 ≠ 0 then
      -- c.lui: `nzimm[17:12]`, sign-extended
      some (.integer (.lui rd ((BitVec.ofNat 6 (bit * 32 + field w 2 5)).signExtend 20)))
    else none
  | 1, 4 =>
    let r := shortReg w 7
    match field w 10 2 with
    | 0 => some (.integer (.shift .srli r r (imm6.setWidth 6)))
    | 1 => some (.integer (.shift .srai r r (imm6.setWidth 6)))
    | 2 => some (.integer (.iop .andi r r imm6))
    | _ =>
      if bit = 0 then
        let op : ROp := match field w 5 2 with
          | 0 => .sub
          | 1 => .xor
          | 2 => .or
          | _ => .and
        some (.integer (.rop op r r (shortReg w 2)))
      else match field w 5 2 with
        | 0 => some (.integer (.rwop .subw r r (shortReg w 2)))
        | 1 => some (.integer (.rwop .addw r r (shortReg w 2)))
        | _ => none
  | 1, 5 =>
    let off : BitVec 12 := BitVec.ofNat 12 (bit * 2048 + field w 8 1 * 1024 +
      field w 9 2 * 256 + field w 6 1 * 128 + field w 7 1 * 64 + field w 2 1 * 32 +
      field w 11 1 * 16 + field w 3 3 * 2)
    some (.integer (.jal 0 (off.signExtend 21)))
  | 1, 6 | 1, 7 =>
    let off : BitVec 9 := BitVec.ofNat 9 (bit * 256 + field w 5 2 * 64 +
      field w 2 1 * 32 + field w 10 2 * 8 + field w 3 2 * 2)
    some (.integer (.branch (if f = 6 then .beq else .bne) (shortReg w 7) 0 (off.signExtend 13)))
  | 2, 0 => some (.integer (.shift .slli rd rd (imm6.setWidth 6)))
  | 2, 1 => some (.fld rd Reg.sp loadStack)
  | 2, 2 => if rd = 0 then none else some (.integer (.load .lw rd Reg.sp wordStack))
  | 2, 3 => if rd = 0 then none else some (.integer (.load .ld rd Reg.sp loadStack))
  | 2, 4 =>
    if rs2 = 0 then
      if rd = 0 then none else some (.integer (.jalr (if bit = 0 then 0 else Reg.ra) rd 0))
    else some (.integer (.rop .add rd (if bit = 0 then 0 else rd) rs2))
  | 2, 5 => some (.fsd Reg.sp rs2 storeStack)
  | 2, 6 => some (.integer (.store .sw Reg.sp rs2 wordStoreStack))
  | 2, 7 => some (.integer (.store .sd Reg.sp rs2 storeStack))
  | _, _ => none

/-- A valid OP-FP (`0x53`) encoding for F or D other than the `fmv` transfers, which are
    modelled. `f7`, `rs2`, `f3` are its fields. Reserved encodings are not in the class: they
    raise illegal-instruction. -/
def fpValid (f7 rs2 f3 : Nat) : Bool :=
  let fmt := f7 % 4
  let rm := f3 != 5 && f3 != 6
  (fmt == 0 || fmt == 1) &&
  match f7 / 4 with
  | 0 | 1 | 2 | 3 => rm                                -- fadd, fsub, fmul, fdiv
  | 4 => f3 ≤ 2                                        -- fsgnj, fsgnjn, fsgnjx
  | 5 => f3 ≤ 1                                        -- fmin, fmax
  | 8 => rm && rs2 == 1 - fmt                          -- fcvt.s.d, fcvt.d.s
  | 11 => rm && rs2 == 0                               -- fsqrt
  | 20 => f3 ≤ 2                                       -- fle, flt, feq
  | 24 | 26 => rm && rs2 ≤ 3                           -- fcvt to and from integers
  | 28 => rs2 == 0 && f3 == 1                          -- fclass
  | _ => false

/-- The ordinary encodings run as `Operation.unmodeled`: F/D arithmetic, conversions,
    comparisons and classification (`fpValid`), the fused multiply-adds, `fence`, and the CSR
    instructions on `fflags` (1), `frm` (2) and `fcsr` (3). None of them accesses memory, changes
    the pc other than falling through, or reads anything but registers and `fcsr`. -/
def unmodeledClass (word : BitVec 32) : Bool :=
  let w := word.toNat
  let f3 := field w 12 3
  match w % 128 with
  | 83 => fpValid (field w 25 7) (field w 20 5) f3
  | 67 | 71 | 75 | 79 => field w 25 2 ≤ 1 && f3 != 5 && f3 != 6   -- fmadd, fmsub, fnmsub, fnmadd
  | 15 => f3 == 0                                                -- fence
  | 115 => f3 != 0 && f3 != 4 && 1 ≤ field w 20 12 && field w 20 12 ≤ 3
  | _ => false

def decodeAmo (word : BitVec 32) : Option Operation :=
  let w := word.toNat
  let rd := regField w 7
  let rs1 := regField w 15
  let rs2 := regField w 20
  let double := field w 12 3 == 3
  if field w 12 3 != 2 && !double then none else
  match field w 27 5 with
  | 2 => if rs2 = 0 then some (.lr double rd rs1) else none
  | 3 => some (.sc double rd rs1 rs2)
  | 1 => some (.amo .swap double rd rs1 rs2)
  | 0 => some (.amo .add double rd rs1 rs2)
  | 4 => some (.amo .xor double rd rs1 rs2)
  | 12 => some (.amo .and double rd rs1 rs2)
  | 8 => some (.amo .or double rd rs1 rs2)
  | 16 => some (.amo .min double rd rs1 rs2)
  | 20 => some (.amo .max double rd rs1 rs2)
  | 24 => some (.amo .minu double rd rs1 rs2)
  | 28 => some (.amo .maxu double rd rs1 rs2)
  | _ => none

def decodeOrdinary (word : BitVec 32) : Option Operation :=
  let w := word.toNat
  let funct3 := field w 12 3
  let rd := regField w 7
  let rs1 := regField w 15
  let rs2 := regField w 20
  let loadOff := BitVec.ofNat 12 (field w 20 12)
  let storeOff := BitVec.ofNat 12 (field w 25 7 * 32 + field w 7 5)
  match w % 128, funct3 with
  | 7, 2 => some (.flw rd rs1 loadOff)
  | 7, 3 => some (.fld rd rs1 loadOff)
  | 39, 2 => some (.fsw rs1 rs2 storeOff)
  | 39, 3 => some (.fsd rs1 rs2 storeOff)
  | 83, 0 =>
    if rs2 != 0 then
      if unmodeledClass word then some (.unmodeled (.ordinary, word)) else none
    else
    match field w 25 7 with
    | 112 => some (.fmvFromFp false rd rs1)
    | 113 => some (.fmvFromFp true rd rs1)
    | 120 => some (.fmvToFp false rd rs1)
    | 121 => some (.fmvToFp true rd rs1)
    | _ => if unmodeledClass word then some (.unmodeled (.ordinary, word)) else none
  | 47, _ => decodeAmo word
  | _, _ =>
    if unmodeledClass word then some (.unmodeled (.ordinary, word))
    else (NoCompiler.decode word).map .integer

/-- A file-backed contiguous executable range; byte bounds are checked before decoding. -/
structure Image where
  base : Word
  bytes : Array Byte

def Image.fetch (image : Image) (pc : Word) : Option (Width × BitVec 32) := do
  if !aligned pc 2 || pc < image.base then none else
    let i := (pc - image.base).toNat
    let a ← image.bytes[i]?
    let b ← image.bytes[i+1]?
    let low := a.toNat + 256 * b.toNat
    if low % 4 ≠ 3 then some (.compressed, BitVec.ofNat 32 low)
    else if low % 32 = 31 then none else
      let c ← image.bytes[i+2]?
      let d ← image.bytes[i+3]?
      some (.ordinary, BitVec.ofNat 32 (low + 65536 * c.toNat + 16777216 * d.toNat))

def Image.Binds (image : Image) (entries : List (Word × (Width × BitVec 32))) : Prop :=
  entries.all (fun (pc, raw) => decide (image.fetch pc = some raw)) = true

instance (image : Image) (entries : List (Word × (Width × BitVec 32))) :
    Decidable (image.Binds entries) :=
  inferInstanceAs (Decidable (_ = true))

theorem Image.Binds.fetch {image : Image} {entries : List (Word × (Width × BitVec 32))}
    {pc : Word} {raw : Width × BitVec 32} (binds : image.Binds entries)
    (entry : (pc, raw) ∈ entries) : image.fetch pc = some raw := by
  unfold Image.Binds at binds
  rw [List.all_eq_true] at binds
  exact of_decide_eq_true (binds _ entry)

def decodeFetched : Width × BitVec 32 → Option Operation
  | (.compressed, word) => decodeCompressed word.toNat
  | (.ordinary, word) => decodeOrdinary word

structure State where
  integer : NoCompiler.State
  fp : Reg → Word
  /-- The floating-point control and status register. Only `unmodeled` steps read or write it. -/
  fcsr : Word := 0
  /-- The LR reservation (one hart): the address of the last `lr`, cleared by `sc`. -/
  resv : Option Word := none

/-- The step of an `unmodeled` instruction on the integer registers (as `State.reg` reads them),
    the floating-point registers and `fcsr`. Deterministic, and nothing else about it is
    assumed (docs/implementation/isa/rv64.md). -/
opaque unmodeledStep (raw : Width × BitVec 32) (regs fp : Reg → Word) (fcsr : Word) :
    (Reg → Word) × (Reg → Word) × Word

/-- Integer branches and link registers use the real instruction length and IALIGN=16.
All other integer effects reuse the base model. -/
def execInteger (width : Width) (i : Instr) (s : NoCompiler.State) : Option NoCompiler.State :=
  let next := s.pc + width.bytes
  let jump (u : NoCompiler.State) (pc : Word) :=
    if aligned pc 2 then some (u.setPc pc) else none
  match i with
  | .jal rd off => jump (s.setReg rd next) (s.pc + off.signExtend 64)
  | .jalr rd rs1 off => jump (s.setReg rd next) ((s.reg rs1 + off.signExtend 64) &&& ~~~1)
  | .branch op rs1 rs2 off =>
    if evalBr op (s.reg rs1) (s.reg rs2) then jump s (s.pc + off.signExtend 64)
    else some (s.setPc next)
  | i => (NoCompiler.exec i s).map (·.setPc next)

/-- The mixed model agrees with every successful base integer instruction.
A base-aligned destination is also halfword aligned. -/
theorem ordinaryAgrees {s t : NoCompiler.State} {i : Instr}
    (run : NoCompiler.exec i s = some t) : execInteger .ordinary i s = some t := by
  cases i <;> simp only [NoCompiler.exec, jumpTo] at run <;>
    simp only [execInteger, Width.bytes, NoCompiler.exec]
  all_goals try (split at run <;> try contradiction)
  all_goals try (split at run <;> try contradiction)
  all_goals try contradiction
  all_goals try (cases run; rfl)
  all_goals try (simp_all)
  all_goals
    have half (a : Word) (h : aligned a 4) : aligned a 2 := by
      unfold aligned at *
      omega
    first | exact half _ (by assumption) | (subst t; rfl)

/-- The bytes an LR/SC/AMO accesses. -/
def amoBytes (double : Bool) : Nat := if double then 8 else 4

/-- The load of an LR/AMO: `lw` (sign-extended) or `ld`. -/
def amoLoad (double : Bool) : LdOp := if double then .ld else .lw

/-- The operand view of an AMO comparison: the value, or its low word sign-extended. -/
def amoS (double : Bool) (x : Word) : Word := if double then x else (x.setWidth 32).signExtend 64

/-- The operand view of an unsigned AMO comparison: the value, or its low word zero-extended. -/
def amoU (double : Bool) (x : Word) : Word := if double then x else (x.setWidth 32).setWidth 64

/-- The value an AMO stores (its low `amoBytes` bytes), from the loaded `old` and `rs2`'s `v`. -/
def amoVal (op : AmoOp) (double : Bool) (old v : Word) : Word :=
  match op with
  | .swap => v
  | .add => old + v
  | .xor => old ^^^ v
  | .and => old &&& v
  | .or => old ||| v
  | .min => if (amoS double old).slt (amoS double v) then old else v
  | .max => if (amoS double old).slt (amoS double v) then v else old
  | .minu => if (amoU double old).ult (amoU double v) then old else v
  | .maxu => if (amoU double old).ult (amoU double v) then v else old

def Allowed (P : Perm) (op : Operation) (s : State) : Prop :=
  match op with
  | .integer i => InstrOk P i s.integer
  | .flw _ rs1 off => P.canRead (ea s.integer rs1 off) 4
  | .fsw rs1 _ off => P.canWrite (ea s.integer rs1 off) 4
  | .fmvToFp .. | .fmvFromFp .. => True
  | .fld _ rs1 off => P.canRead (ea s.integer rs1 off) 8
  | .fsd rs1 _ off => P.canWrite (ea s.integer rs1 off) 8
  | .lr d _ rs1 => P.canRead (s.integer.reg rs1) (amoBytes d)
  | .sc d _ rs1 _ =>
    aligned (s.integer.reg rs1) (amoBytes d) → s.resv = some (s.integer.reg rs1) →
      P.canWrite (s.integer.reg rs1) (amoBytes d)
  | .amo _ d _ rs1 _ =>
    P.canRead (s.integer.reg rs1) (amoBytes d) ∧
      (aligned (s.integer.reg rs1) (amoBytes d) → P.canWrite (s.integer.reg rs1) (amoBytes d))
  | .unmodeled _ => True

theorem Allowed.mono {P Q : Perm} (h : P.le Q) {op : Operation} {s : State}
    (allowed : Allowed P op s) : Allowed Q op s := by
  cases op with
  | integer i => exact InstrOk.mono h allowed
  | flw | fld => exact Shared.Perm.canRead_mono h allowed
  | fsw | fsd => exact Shared.Perm.canWrite_mono h allowed
  | fmvToFp | fmvFromFp | unmodeled => trivial
  | lr => exact Shared.Perm.canRead_mono h allowed
  | sc => exact fun ha hr => Shared.Perm.canWrite_mono h (allowed ha hr)
  | amo => exact ⟨Shared.Perm.canRead_mono h allowed.1, fun ha => Shared.Perm.canWrite_mono h (allowed.2 ha)⟩

/-- A narrow value occupies the low word of an RV64D floating-point register. -/
def nanBox32 (value : BitVec 32) : Word := 0xffffffff00000000 ||| value.zeroExtend 64

def exec (width : Width) (op : Operation) (s : State) : Option State :=
  let pc := s.integer.pc + width.bytes
  match op with
  | .integer i => (execInteger width i s.integer).map fun t => {s with integer := t}
  | .flw rd rs1 off =>
    let a := ea s.integer rs1 off
    if aligned a 4 then
      let value := nanBox32 ((read32 s.integer.mem a).setWidth 32)
      some {s with integer := s.integer.setPc pc, fp := NoCompiler.State.upd s.fp rd value}
    else none
  | .fsw rs1 rs2 off =>
    let a := ea s.integer rs1 off
    if aligned a 4 then
      some {s with integer := (s.integer.setMem (writeLE s.integer.mem a (s.fp rs2).toNat 4)).setPc pc}
    else none
  | .fmvToFp d rd rs1 =>
    let value := s.integer.reg rs1
    let value := if d then value else nanBox32 (value.setWidth 32)
    some {s with integer := s.integer.setPc pc, fp := NoCompiler.State.upd s.fp rd value}
  | .fmvFromFp d rd rs1 =>
    let value := if d then s.fp rs1 else sext32 (s.fp rs1)
    some {s with integer := (s.integer.setReg rd value).setPc pc}
  | .fld rd rs1 off =>
    let a := ea s.integer rs1 off
    if aligned a 8 then some {s with integer := s.integer.setPc pc, fp := NoCompiler.State.upd s.fp rd (read64 s.integer.mem a)} else none
  | .fsd rs1 rs2 off =>
    let a := ea s.integer rs1 off
    if aligned a 8 then
      some {s with integer := (s.integer.setMem (writeLE s.integer.mem a (s.fp rs2).toNat 8)).setPc pc}
    else none
  | .lr d rd rs1 =>
    let a := s.integer.reg rs1
    if aligned a (amoBytes d) then
      some {s with integer := (s.integer.setReg rd (loadVal (amoLoad d) s.integer.mem a)).setPc pc,
                   resv := some a}
    else none
  | .sc d rd rs1 rs2 =>
    let a := s.integer.reg rs1
    if aligned a (amoBytes d) then
      if s.resv = some a then
        some {s with integer := ((s.integer.setMem (writeLE s.integer.mem a (s.integer.reg rs2).toNat
          (amoBytes d))).setReg rd 0).setPc pc, resv := none}
      else some {s with integer := (s.integer.setReg rd 1).setPc pc, resv := none}
    else none
  | .amo op d rd rs1 rs2 =>
    let a := s.integer.reg rs1
    if aligned a (amoBytes d) then
      let old := loadVal (amoLoad d) s.integer.mem a
      some {s with integer := ((s.integer.setMem (writeLE s.integer.mem a
        (amoVal op d old (s.integer.reg rs2)).toNat (amoBytes d))).setReg rd old).setPc pc}
    else none
  | .unmodeled raw =>
    let r := unmodeledStep raw s.integer.reg s.fp s.fcsr
    let regs : Reg → Word := fun x => if x = 0 then s.integer.regs 0 else r.1 x
    some { integer := { s.integer with regs := regs, pc := pc }, fp := r.2.1, fcsr := r.2.2,
           resv := s.resv }

inductive Step (image : Image) (P : Perm) : State → State → Prop
  | exec {s t : State} {raw : Width × BitVec 32} {op : Operation} :
      image.fetch s.integer.pc = some raw → decodeFetched raw = some op →
      s.integer.exit = none → Allowed P op s → exec raw.1 op s = some t → Step image P s t

theorem Step.mono {image : Image} {P Q : Perm} {s t : State}
    (h : P.le Q) (run : Step image P s t) : Step image Q s t := by
  cases run with
  | exec f d l a r => exact .exec f d l (a.mono h) r

theorem Step.deterministic {image : Image} {P Q : Perm} {s t u : State}
    (left : Step image P s t) (right : Step image Q s u) : t = u := by
  cases left with
  | exec f d _ _ r =>
    cases right with
    | exec f' d' _ _ r' =>
      cases Option.some.inj (f.symm.trans f')
      cases Option.some.inj (d.symm.trans d')
      exact Option.some.inj (r.symm.trans r')

abbrev Reach (image : Image) (P : Perm) (D : Dom) :=
  Core.Reach (Step image P) (fun s => D.mem s.integer.pc)

theorem step {image : Image} {P : Perm} {D : Dom} {s t : State}
    {raw : Width × BitVec 32} {op : Operation}
    (fetch : image.fetch s.integer.pc = some raw) (decode : decodeFetched raw = some op)
    (inside : D.mem s.integer.pc) (live : s.integer.exit = none)
    (allowed : Allowed P op s) (run : exec raw.1 op s = some t) :
    Reach image P D (· = t) s :=
  Core.Reach.one inside ⟨t, .exec fetch decode live allowed run⟩
    (fun _ other => other.deterministic (.exec fetch decode live allowed run))

theorem step_iff_of_same_fetch {L R : Image} {P : Perm} {s t : State}
    (same : L.fetch s.integer.pc = R.fetch s.integer.pc) : Step L P s t ↔ Step R P s t := by
  have go (a b : Image) (eq : a.fetch s.integer.pc = b.fetch s.integer.pc) (h : Step a P s t) :
      Step b P s t := by
    cases h with
    | exec f d l a r => exact .exec (eq ▸ f) d l a r
  exact ⟨go L R same, go R L same.symm⟩

/-- Thin `Core.CallTarget` adapter for mixed-width RV64 (`sp` 16-byte aligned, `ra` 2-byte aligned). -/
@[reducible] def rv64MixedTarget : Core.CallTarget where
  State := State
  Image := Image
  Perm := Perm
  Dom := Dom
  Word := Word
  Reg := Reg
  decWord := inferInstance
  step := Step
  inD := fun D s => D.mem s.integer.pc
  domSub := Shared.Dom.sub
  permLe := Shared.Perm.le
  pc := fun s => s.integer.pc
  live := fun s => s.integer.exit = none
  liveOk := fun s => s.integer.exit.isNone
  live_sound := Option.isNone_iff_eq_none.mp
  sp := fun s => s.integer.reg Reg.sp
  link := fun s => s.integer.reg Reg.ra
  reg := fun s r => s.integer.reg r
  abiOk := fun callee P stackBytes s =>
    NoCompiler.Rel.abi64Ok 16 2 callee P stackBytes (s.integer.reg Reg.sp) (s.integer.reg Reg.ra)
  AbiHolds := fun callee P stackBytes s =>
    NoCompiler.Rel.Abi64Holds 16 2 callee P stackBytes (s.integer.reg Reg.sp) (s.integer.reg Reg.ra)
  abi_sound := NoCompiler.Rel.abi64_sound
  loansOk := NoCompiler.Rel.checkLoans
  loans_sound := NoCompiler.Rel.checkLoans_sound
  inD_mono := fun sub h => sub _ h
  step_mono := fun le h => h.mono le
  step_restrict := fun le h h' => h'.deterministic (h.mono le) ▸ h

/-- Compose a mixed-width call with a callee that needs only a delegated
permission and a subdomain of the caller's code. -/
theorem reach_of_call {image : Image} {P PC : Perm} {caller callee : Dom}
    {entry returned post : State → Prop} {s : State}
    (transfer : Reach image P caller entry s)
    (inside : callee.sub caller) (permissions : PC.le P)
    (body : ∀ u, entry u → Core.Exec (Step image PC) (fun v => callee.mem v.integer.pc) returned u)
    (resume : ∀ u, ¬ callee.mem u.integer.pc → returned u → Reach image P caller post u) :
    Reach image P caller post s :=
  rv64MixedTarget.call transfer inside permissions body resume

/-- Checked mixed-width RV64 call composition carrying caller-side facts `extra`. -/
theorem checkedCallWith {image : Image} {P : Perm} {caller : Dom}
    {contract : Core.CallContract rv64MixedTarget} {extra returned post : State → Prop} {s : State}
    (transfer : Reach image P caller (fun u => contract.check P u = true ∧ extra u) s)
    (inside : contract.callee.sub caller)
    (body : ∀ u, contract.Holds P u → extra u →
      Core.Exec (Step image contract.loans) (fun v => contract.callee.mem v.integer.pc) returned u)
    (resume : ∀ u, ¬ contract.callee.mem u.integer.pc → returned u → Reach image P caller post u) :
    Reach image P caller post s :=
  rv64MixedTarget.checkedCallWith transfer inside body resume

/-- Checked mixed-width RV64 call composition through the shared `Core.CallContract` interface. -/
theorem checkedCall {image : Image} {P : Perm} {caller : Dom}
    {contract : Core.CallContract rv64MixedTarget} {returned post : State → Prop} {s : State}
    (transfer : Reach image P caller (fun u => contract.check P u = true) s)
    (inside : contract.callee.sub caller)
    (body : ∀ u, contract.Holds P u →
      Core.Exec (Step image contract.loans) (fun v => contract.callee.mem v.integer.pc) returned u)
    (resume : ∀ u, ¬ contract.callee.mem u.integer.pc → returned u → Reach image P caller post u) :
    Reach image P caller post s :=
  rv64MixedTarget.checkedCall transfer inside body resume

/-- Checked mixed-width RV64 call with a return contract (exit at the checked `ra`). -/
theorem checkedCallReturn {image : Image} {P : Perm} {caller : Dom}
    {contract : Core.CallContract rv64MixedTarget} {ra : Word}
    {extra : State → Prop} {returned : State → State → Prop} {post : State → Prop} {s : State}
    (ret : contract.returnAddr = some ra)
    (transfer : Reach image P caller (fun u => contract.check P u = true ∧ extra u) s)
    (inside : contract.callee.sub caller)
    (body : ∀ u, contract.Holds P u → extra u →
      Core.Exec (Step image contract.loans) (fun v => contract.callee.mem v.integer.pc)
        (fun v => v.integer.pc = ra ∧ returned u v) u)
    (resume : ∀ u v, contract.Holds P u → extra u → u.integer.reg Reg.ra = ra →
      v.integer.pc = ra → returned u v → Reach image P caller post v) :
    Reach image P caller post s :=
  rv64MixedTarget.checkedCallReturn ret transfer inside body resume

/-- Lift a mixed-width RV64 `Reach` proof from a slice image into a linked image matching fetch. -/
theorem liftImage {subImg fullImg : Image} {P : Perm} {subDom fullDom : Dom}
    {Q : State → Prop} {s : State}
    (incl : subDom.sub fullDom)
    (sameFetch : ∀ pc, subDom.mem pc → subImg.fetch pc = fullImg.fetch pc)
    (run : Reach subImg P subDom Q s) :
    Reach fullImg P fullDom Q s :=
  rv64MixedTarget.liftImage incl
    (fun u _ hd => step_iff_of_same_fetch (sameFetch u.integer.pc hd)) run

/-- Lift a mixed-width RV64 callee `Exec` proof from a slice image into a linked image. -/
theorem liftExec {subImg fullImg : Image} {P : Perm} {dom : Dom}
    {Q : State → Prop} {s : State}
    (sameFetch : ∀ pc, dom.mem pc → subImg.fetch pc = fullImg.fetch pc)
    (run : Core.Exec (Step subImg P) (fun v => dom.mem v.integer.pc) Q s) :
    Core.Exec (Step fullImg P) (fun v => dom.mem v.integer.pc) Q s :=
  rv64MixedTarget.liftExec
    (fun u _ hd => step_iff_of_same_fetch (sameFetch u.integer.pc hd)) run

/-- Lift an existing ordinary-instruction proof into a mixed-width range.
The caller supplies the actual ELF fetch and excludes instructions whose decode
changes in the mixed profile. The floating-point registers, `fcsr` and the reservation are
preserved. -/
theorem ordinaryStep {image : Image} {P : Perm} {D : Dom}
    {v : State} {t : NoCompiler.State} {word : BitVec 32} {i : Instr}
    (fetch : image.fetch v.integer.pc = some (.ordinary, word))
    (decode : decodeOrdinary word = some (.integer i)) (inside : D.mem v.integer.pc)
    (live : v.integer.exit = none) (allowed : InstrOk P i v.integer)
    (run : NoCompiler.exec i v.integer = some t) :
    Reach image P D (· = { v with integer := t }) v := by
  refine step (raw := (.ordinary, word)) (op := .integer i) fetch decode inside live allowed ?_
  simp [exec, ordinaryAgrees run]

end NoCompiler.Rel.RV64Mixed
