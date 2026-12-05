import NoCompiler.Rel.CallProof

/-! An opt-in RV64 execution model for mixed-width integer instructions and
floating-point memory operations and bit transfers. The existing typed checker uses the base model. -/
namespace NoCompiler.Rel.RV64Mixed

inductive Operation where
  | integer (instr : Instr)
  | flw (fd rs1 : Reg) (off : BitVec 12)
  | fsw (rs1 fs2 : Reg) (off : BitVec 12)
  | fmvToFp (isDouble : Bool) (fd rs1 : Reg)
  | fmvFromFp (isDouble : Bool) (rd fs1 : Reg)
  | fld (fd rs1 : Reg) (off : BitVec 12)
  | fsd (rs1 fs2 : Reg) (off : BitVec 12)
  deriving DecidableEq, Repr

inductive Width where
  | compressed | ordinary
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
  match w % 4, f with
  | 0, 0 =>
    let off := field w 7 4 * 64 + field w 11 2 * 16 + field w 5 1 * 8 + field w 6 1 * 4
    if off = 0 then none
    else some (.integer (.iop .addi (shortReg w 2) Reg.sp (BitVec.ofNat 12 off)))
  | 0, 1 => some (.fld (shortReg w 2) (shortReg w 7) wideOff)
  | 0, 3 => some (.integer (.load .ld (shortReg w 2) (shortReg w 7) wideOff))
  | 0, 5 => some (.fsd (shortReg w 7) (shortReg w 2) wideOff)
  | 0, 7 => some (.integer (.store .sd (shortReg w 7) (shortReg w 2) wideOff))
  | 1, 0 => some (.integer (.iop .addi rd rd imm6))
  | 1, 2 => some (.integer (.iop .addi rd 0 imm6))
  | 1, 3 =>
    let off : BitVec 10 := BitVec.ofNat 10 (bit * 512 + field w 3 2 * 128 +
      field w 5 1 * 64 + field w 2 1 * 32 + field w 6 1 * 16)
    if rd = Reg.sp ∧ off ≠ 0 then some (.integer (.iop .addi rd rd (off.signExtend 12)))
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
      else none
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
  | 2, 3 => if rd = 0 then none else some (.integer (.load .ld rd Reg.sp loadStack))
  | 2, 4 =>
    if rs2 = 0 then
      if rd = 0 then none else some (.integer (.jalr (if bit = 0 then 0 else Reg.ra) rd 0))
    else some (.integer (.rop .add rd (if bit = 0 then 0 else rd) rs2))
  | 2, 5 => some (.fsd Reg.sp rs2 storeStack)
  | 2, 7 => some (.integer (.store .sd Reg.sp rs2 storeStack))
  | _, _ => none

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
    if rs2 != 0 then none else
    match field w 25 7 with
    | 112 => some (.fmvFromFp false rd rs1)
    | 113 => some (.fmvFromFp true rd rs1)
    | 120 => some (.fmvToFp false rd rs1)
    | 121 => some (.fmvToFp true rd rs1)
    | _ => none
  | _, _ => (NoCompiler.decode word).map .integer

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

def Allowed (P : Perm) (op : Operation) (s : State) : Prop :=
  match op with
  | .integer i => InstrOk P i s.integer
  | .flw _ rs1 off => P.canRead (ea s.integer rs1 off) 4
  | .fsw rs1 _ off => P.canWrite (ea s.integer rs1 off) 4
  | .fmvToFp .. | .fmvFromFp .. => True
  | .fld _ rs1 off => P.canRead (ea s.integer rs1 off) 8
  | .fsd rs1 _ off => P.canWrite (ea s.integer rs1 off) 8

theorem Allowed.mono {P Q : Perm} (h : P.le Q) {op : Operation} {s : State}
    (allowed : Allowed P op s) : Allowed Q op s := by
  cases op with
  | integer i => exact InstrOk.mono h allowed
  | flw | fld => exact Shared.Perm.canRead_mono h allowed
  | fsw | fsd => exact Shared.Perm.canWrite_mono h allowed
  | fmvToFp | fmvFromFp => trivial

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
      some ⟨s.integer.setPc pc, NoCompiler.State.upd s.fp rd value⟩
    else none
  | .fsw rs1 rs2 off =>
    let a := ea s.integer rs1 off
    if aligned a 4 then
      some {s with integer := (s.integer.setMem (writeLE s.integer.mem a (s.fp rs2).toNat 4)).setPc pc}
    else none
  | .fmvToFp d rd rs1 =>
    let value := s.integer.reg rs1
    let value := if d then value else nanBox32 (value.setWidth 32)
    some ⟨s.integer.setPc pc, NoCompiler.State.upd s.fp rd value⟩
  | .fmvFromFp d rd rs1 =>
    let value := if d then s.fp rs1 else sext32 (s.fp rs1)
    some {s with integer := (s.integer.setReg rd value).setPc pc}
  | .fld rd rs1 off =>
    let a := ea s.integer rs1 off
    if aligned a 8 then some ⟨s.integer.setPc pc, NoCompiler.State.upd s.fp rd (read64 s.integer.mem a)⟩ else none
  | .fsd rs1 rs2 off =>
    let a := ea s.integer rs1 off
    if aligned a 8 then
      some {s with integer := (s.integer.setMem (writeLE s.integer.mem a (s.fp rs2).toNat 8)).setPc pc}
    else none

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
changes in the mixed profile. The floating registers are preserved. -/
theorem ordinaryStep {image : Image} {P : Perm} {D : Dom}
    {s t : NoCompiler.State} {fp : Reg → Word} {word : BitVec 32} {i : Instr}
    (fetch : image.fetch s.pc = some (.ordinary, word))
    (decode : decodeOrdinary word = some (.integer i)) (inside : D.mem s.pc)
    (live : s.exit = none) (allowed : InstrOk P i s) (run : NoCompiler.exec i s = some t) :
    Reach image P D (· = ⟨t, fp⟩) ⟨s, fp⟩ := by
  refine step (s := ⟨s, fp⟩) (t := ⟨t, fp⟩) (raw := (.ordinary, word))
    (op := .integer i) fetch decode inside live allowed ?_
  simp [exec, ordinaryAgrees run]

end NoCompiler.Rel.RV64Mixed
