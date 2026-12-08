import NoCompiler.ISA.Armv7EM.Rel.Main

namespace RelTests.Armv7emRelFlow
open NoCompiler NoCompiler.Armv7em
open NoCompiler.Armv7em.Rel

private def symbolic (p : Word) : NoCompiler.Rel.Side :=
  { pc := some p, regs := fun r => .var r, mem := .mvar 0 }

example : nopViaLowering .base 2 (symbolic 0xfffffffe) =
    .next (setIT { symbolic 0xfffffffe with pc := some 0 } 0) := rfl

example : nopViaLowering .withDsp 4 (symbolic 0xfffffffe) =
    .next (setIT { symbolic 0xfffffffe with pc := some 2 } 0) := rfl

example (prof : Profile) (σ : NoCompiler.Rel.Side) (pc : Word) (width : Nat)
    (hp : σ.pc = some pc) :
    nopViaLowering prof width σ =
      .next (setIT { σ with pc := some ((pc.truncate 32 + BitVec.ofNat 32 width).zeroExtend 64) }
        (if ((itOf σ).toNat &&& 0xF) != 0 then State.itAdvance (itOf σ) else itOf σ)) := by
  have hword :
      Generic.Rel.wordUsing (flowReg σ none) (σ.pc.map NoCompiler.Rel.Tm.lit) (flowFlag σ)
        (.bin .add .pc (.lit (BitVec.ofNat 32 width))) =
      some (.lit (pc + (BitVec.ofNat 32 width).zeroExtend 64)) := by
    rw [hp]
    rfl
  have hlow : (pc + (BitVec.ofNat 32 width).zeroExtend 64).truncate 32 =
      pc.truncate 32 + BitVec.ofNat 32 width := by
    rw [BitVec.truncate_eq_setWidth, BitVec.setWidth_add _ _ (by decide),
      BitVec.truncate_eq_setWidth]
    simp
  cases prof <;>
    simp only [nopViaLowering, Generic.Rel.sym, Lower.isa, Lower.lowerFor, Instr.feature,
      Profile.allowsFeature, ↓reduceIte, Lower.lower, Lower.fallthrough,
      Generic.Rel.Symbolic.run, Generic.Rel.Symbolic.runWithin, symbolicFlow, scratchStep, flowStep, flowJump, flowWord, hword, Option.bind_some, Option.map_some, hlow, itOf,
      Generic.Rel.Result.finish] <;> rfl


private def resultPc : NoCompiler.Rel.Res → Option Word
  | .next σ => σ.pc
  | _ => none

example : resultPc (takenViaLowering .base NoCompiler.Rel.Tm.ld (.b 2 2) true 3 (symbolic 0xfffffffc)) = some 2 :=
  by decide +kernel

example : resultPc (takenViaLowering .base NoCompiler.Rel.Tm.ld (.b (-4) 4) true 3 (symbolic 0x1000)) = some 0x1000 :=
  by decide +kernel

example : (match takenViaLowering .base NoCompiler.Rel.Tm.ld (.b 1 2) true 3 (symbolic 0x1000) with
    | .stuck => true | _ => false) = true :=
  by decide +kernel

-- The dispatcher preserves the legacy dead outcome for an odd branch target.
example : outsideSym .base (fun op m a => .ld op m a) 0x1000 0x1002 0
    (.b 1 2) (symbolic 0x1000) = .dead := rfl


private def resultReg (r : Reg4) : NoCompiler.Rel.Res → Option Word
  | .next σ => some ((σ.regs r.val).W NoCompiler.Rel.Env.zero)
  | _ => none

example : resultReg Reg4.r1 (takenViaLowering .base NoCompiler.Rel.Tm.ld (.adr Reg4.r1 (-4) 4) false 4
    (symbolic 0xfffffffc)) = some 0xfffffffc := by decide +kernel

example : resultPc (takenViaLowering .base NoCompiler.Rel.Tm.ld (.adr Reg4.r1 1 2) false 4
    (symbolic 0x1002)) = some 0x1004 := by decide +kernel


private def lastHalfword : NoCompiler.Rel.Env :=
  { NoCompiler.Rel.Env.zero with
    m := fun _ a => if a = 0xfffffffe then 0x34 else if a = 0xffffffff then 0x80 else 0 }

example : (match outsideSym .base NoCompiler.Rel.Tm.ld 0xfffffff8 0xfffffffc 0
    (.ldrLit .h true Reg4.r1 2 4) (symbolic 0xfffffff8) with
    | .next σ => some ((σ.regs 1).W lastHalfword)
    | _ => none) = some 0xffff8034 := by decide +kernel

-- A misaligned literal keeps the production checker's existing dead outcome.
example : (match outsideSym .base NoCompiler.Rel.Tm.ld 0xfffffff8 0xfffffffc 0
    (.ldrLit .h false Reg4.r1 1 4) (symbolic 0xfffffff8) with
    | .dead => true | _ => false) = true := by decide +kernel


private def operands : NoCompiler.Rel.Side :=
  { symbolic 0x1000 with
    regs := fun r => .lit (if r = 1 then 7 else if r = 2 then 3 else 0) }

private def dataResult (i : Armv7em.Instr) : Option Word :=
  resultReg Reg4.r0 (outsideSym .base NoCompiler.Rel.Tm.ld 0x1000
    (0x1000 + BitVec.ofNat 64 i.width) 0 i operands)

example : dataResult (.movImm Reg4.r0 99 false false none 4) = some 99 := by decide +kernel
example : dataResult (.movReg Reg4.r0 Reg4.r1 false 4) = some 7 := by decide +kernel
example : dataResult (.movReg Reg4.r0 Reg4.pc false 4) = some 0x1004 := by decide +kernel
example : dataResult (.movt Reg4.r0 0xabcd) = some 0xabcd0000 := by decide +kernel
example : dataResult (.mvnImm Reg4.r0 0 false none) = some 0xffffffff := by decide +kernel
example : dataResult (.addImm Reg4.r0 Reg4.r1 1 false false 4) = some 8 := by decide +kernel
example : dataResult (.subImm Reg4.r0 Reg4.r1 9 false false 4) = some 0xfffffffe := by decide +kernel
example : dataResult (.rsbImm Reg4.r0 Reg4.r1 3 false false 4) = some 0xfffffffc := by decide +kernel
example : dataResult (.mul Reg4.r0 Reg4.r1 Reg4.r2 false false 4) = some 21 := by decide +kernel
example : dataResult (.mla Reg4.r0 Reg4.r1 Reg4.r2 Reg4.r2) = some 24 := by decide +kernel
example : dataResult (.mls Reg4.r0 Reg4.r1 Reg4.r2 Reg4.r2) = some 0xffffffee := by decide +kernel


private def memoryOperands : NoCompiler.Rel.Side :=
  { symbolic 0x1000 with
    regs := fun r => .lit (if r = 1 then 0xfffffffc else if r = 2 then 0x12345678 else 0) }

private def storedByte (addr : Word) : Option NoCompiler.Byte :=
  match outsideSym .base NoCompiler.Rel.Tm.ld 0x1000 0x1002 0
      (.str .w Reg4.r2 Reg4.r1 (.off 4) 2) memoryOperands with
  | .next σ => some (σ.mem.M NoCompiler.Rel.Env.zero addr)
  | _ => none

example : storedByte 0 = some 0x78 := by decide +kernel
example : storedByte 3 = some 0x12 := by decide +kernel
example : storedByte 0xfffffffc = some 0 := by decide +kernel

example : (match outsideSym .base NoCompiler.Rel.Tm.ld 0x1000 0x1004 0
    (.ldr .h true Reg4.r1 Reg4.r1 (.pre 2) 4) memoryOperands with
    | .next σ => some ((σ.regs 1).W lastHalfword)
    | _ => none) = some 0xffff8034 := by decide +kernel


private def compareResult (nz : Bool) : NoCompiler.Rel.Res :=
  outsideSym .base NoCompiler.Rel.Tm.ld 0x1000 0x1002 0
    (.cbz nz Reg4.r1 6) (symbolic 0x1000)

private def selectedPc (v : Word) : NoCompiler.Rel.Res → Option Word
  | .fork test taken skipped =>
    let ρ := { NoCompiler.Rel.Env.zero with w := fun _ => v }
    if test.B ρ then taken.pc else skipped.pc
  | result => resultPc result

example : selectedPc 0 (compareResult false) = some 0x100a := by decide +kernel
example : selectedPc 3 (compareResult false) = some 0x1002 := by decide +kernel
example : selectedPc 0 (compareResult true) = some 0x1002 := by decide +kernel
example : selectedPc 3 (compareResult true) = some 0x100a := by decide +kernel


private def conditionInputs : NoCompiler.Rel.Side :=
  { symbolic 0x1000 with
    regs := fun r => if r = slotZ then .br .beq (.var 0) (.lit 0) else .var r }

private def branchOnZ : NoCompiler.Rel.Res :=
  outsideSym .base NoCompiler.Rel.Tm.ld 0x1000 0x1002 0
    (.bCond 0 6 2) conditionInputs

example : selectedPc 0 branchOnZ = some 0x100a := by decide +kernel
example : selectedPc 3 branchOnZ = some 0x1002 := by decide +kernel


private def exchange (σ : NoCompiler.Rel.Side) : NoCompiler.Rel.Res :=
  outsideSym .base NoCompiler.Rel.Tm.ld 0x1000 0x1002 0 (.bx Reg4.lr) σ

example : (match exchange (symbolic 0x1000) with
    | .next σ => σ.pc.isNone | _ => false) = true := by decide +kernel

example : resultPc (exchange { symbolic 0x1000 with regs := fun _ => .lit 0x2001 }) =
    some 0x2000 := by decide +kernel

example : (match exchange { symbolic 0x1000 with regs := fun _ => .lit 0x2000 } with
    | .dead => true | _ => false) = true := by decide +kernel


example : (match outsideSym .base NoCompiler.Rel.Tm.ld 0x1000 0x1002 0
    (.it 0 8) (symbolic 0x1000) with
    | .next σ => some (itOf σ)
    | _ => none) = some (8#8) := by decide +kernel

private def conditionalMove : NoCompiler.Rel.Res :=
  fullViaLowering .base NoCompiler.Rel.Tm.ld (.movImm Reg4.r0 7 false false none 4)
    (setIT conditionInputs 8)

private def selectedReg (v : Word) : NoCompiler.Rel.Res → Option Word
  | .fork test yes no =>
    let ρ := { NoCompiler.Rel.Env.zero with w := fun _ => v }
    some (((if test.B ρ then yes else no).regs 0).W ρ)
  | _ => none

example : selectedReg 0 conditionalMove = some 7 := by decide +kernel
example : selectedReg 3 conditionalMove = some 3 := by decide +kernel


private def resultFlag (slot : Nat) : NoCompiler.Rel.Res → Option Bool
  | .next σ => (flagT σ slot).map (·.B NoCompiler.Rel.Env.zero)
  | _ => none

private def testFlags : NoCompiler.Rel.Res :=
  outsideSym .base NoCompiler.Rel.Tm.ld 0x1000 0x1004 0
    (.tstImm Reg4.r1 0 (some true)) operands

example : resultFlag slotZ testFlags = some true := by decide +kernel
example : resultFlag slotC testFlags = some true := by decide +kernel

private def suppressedMove : NoCompiler.Rel.Res :=
  fullViaLowering .base NoCompiler.Rel.Tm.ld (.movImm Reg4.r0 0 true true none 2)
    (setIT (NoCompiler.Rel.Gen.set operands slotZ (.blit false)) 0x18)

example : resultReg Reg4.r0 suppressedMove = some 0 := by decide +kernel
example : resultFlag slotZ suppressedMove = some false := by decide +kernel


private def carryAdd : NoCompiler.Rel.Res :=
  outsideSym .base NoCompiler.Rel.Tm.ld 0x1000 0x1004 0
    (.addImm Reg4.r0 Reg4.r1 1 true false 4)
    (NoCompiler.Rel.Gen.set operands 1 (.lit 0xffffffff))

private def compareSeven (imm : Word32) : NoCompiler.Rel.Res :=
  outsideSym .base NoCompiler.Rel.Tm.ld 0x1000 0x1002 0 (.cmpImm Reg4.r1 imm 2) operands

example : resultReg Reg4.r0 carryAdd = some 0 := by decide +kernel
example : resultFlag slotC carryAdd = some true := by decide +kernel
example : resultFlag slotZ carryAdd = some true := by decide +kernel
example : resultFlag slotZ (compareSeven 7) = some true := by decide +kernel
example : resultFlag slotC (compareSeven 8) = some false := by decide +kernel
example : resultFlag slotN (compareSeven 8) = some true := by decide +kernel


example : dataResult (.shiftImm .lsl Reg4.r0 Reg4.r1 3 true false 2) = some 56 :=
  by decide +kernel
example : dataResult (.shiftImm .lsr Reg4.r0 Reg4.r1 32 true false 2) = some 0 :=
  by decide +kernel
example : dataResult (.shiftImm .ror Reg4.r0 Reg4.r2 1 true false 4) = some 0x80000001 :=
  by decide +kernel
example : dataResult (.addReg Reg4.r0 Reg4.r1 Reg4.r2 .lsl 2 true false 4) = some 19 :=
  by decide +kernel

private def negativeShift : NoCompiler.Rel.Res :=
  outsideSym .base NoCompiler.Rel.Tm.ld 0x1000 0x1002 0
    (.shiftImm .asr Reg4.r0 Reg4.r1 32 true false 2)
    (NoCompiler.Rel.Gen.set operands 1 (.lit 0x80000000))

example : resultReg Reg4.r0 negativeShift = some 0xffffffff := by decide +kernel
example : resultFlag slotC negativeShift = some true := by decide +kernel


private def blockOperands : NoCompiler.Rel.Side :=
  { symbolic 0x1000 with
    regs := fun r => .lit (if r = 1 then 0xfffffffc else if r = 2 then 0x44332211 else if r = 3 then 0x88776655 else 0) }

private def writeBlock : NoCompiler.Rel.Res :=
  outsideSym .base NoCompiler.Rel.Tm.ld 0x1000 0x1002 0 (.stm Reg4.r1 0x0c true 2) blockOperands

private def blockByte (addr : Word) : Option NoCompiler.Byte :=
  match writeBlock with
  | .next σ => some (σ.mem.M NoCompiler.Rel.Env.zero addr)
  | _ => none

example : resultReg Reg4.r1 writeBlock = some 4 := by decide +kernel
example : blockByte 0xfffffffc = some 0x11 := by decide +kernel
example : blockByte 0xffffffff = some 0x44 := by decide +kernel
example : blockByte 0 = some 0x55 := by decide +kernel
example : blockByte 3 = some 0x88 := by decide +kernel

private def readBlock : NoCompiler.Rel.Res :=
  outsideSym .base NoCompiler.Rel.Tm.ld 0x1000 0x1002 0 (.ldm Reg4.r1 0x0c true 2) blockOperands

example : resultReg Reg4.r1 readBlock = some 4 := by decide +kernel
example : (match readBlock with
    | .next σ => some ((σ.regs 2).W lastHalfword)
    | _ => none) = some 0x80340000 := by decide +kernel

private def writePair : NoCompiler.Rel.Res :=
  outsideSym .base NoCompiler.Rel.Tm.ld 0x1000 0x1004 0
    (.strd Reg4.r2 Reg4.r3 Reg4.r1 (.off 0)) blockOperands

example : (match writePair with
    | .next σ => some (σ.mem.M NoCompiler.Rel.Env.zero 0xffffffff,
                       σ.mem.M NoCompiler.Rel.Env.zero 0)
    | _ => none) = some (0x44, 0x55) := by decide +kernel

private def readPair : NoCompiler.Rel.Res :=
  outsideSym .base NoCompiler.Rel.Tm.ld 0x1000 0x1004 0
    (.ldrd Reg4.r1 Reg4.r2 Reg4.r1 (.post 8)) blockOperands

example : (match readPair with
    | .next σ => some ((σ.regs 1).W lastHalfword, (σ.regs 2).W lastHalfword)
    | _ => none) = some (0x80340000, 0) := by decide +kernel

private def returnStack : NoCompiler.Rel.Side :=
  NoCompiler.Rel.Gen.set blockOperands 13 (.lit 0xfffffffc)

private def literalTarget (target : Word) : LdOp → NoCompiler.Rel.Tm →
    NoCompiler.Rel.Tm → NoCompiler.Rel.Tm :=
  fun _ _ _ => .lit target

example : resultPc (fullViaLowering .base (literalTarget 0x2001) (.pop 0x8000 2) returnStack) =
    some 0x2000 := by decide +kernel

example : resultReg Reg4.sp
    (fullViaLowering .base (literalTarget 0x2001) (.pop 0x8000 2) returnStack) =
    some 0 := by decide +kernel

example : (match fullViaLowering .base (fun _ _ _ => .var 14)
    (.ldm Reg4.r1 0x8000 true 4) blockOperands with
    | .next σ => σ.pc.isNone
    | _ => false) = true := by decide +kernel

example : (match outsideSym .base (literalTarget 0x2000) 0x1000 0x1002 0
    (.pop 0x8000 2) returnStack with
    | .dead => true
    | _ => false) = true := by decide +kernel

private def conditionalLoad : NoCompiler.Rel.Res :=
  sym .base (⟨0x1000, #[0x6808]⟩ : Armv7em.Code) (literalTarget 0x12345678) 0x1000
    (setIT (NoCompiler.Rel.Gen.set conditionInputs 1 (.lit 0xfffffffc)) 8)

example : selectedReg 0 conditionalLoad = some 0x12345678 := by decide +kernel
example : selectedReg 3 conditionalLoad = some 3 := by decide +kernel

private def bitFields : NoCompiler.Rel.Side :=
  NoCompiler.Rel.Gen.set (NoCompiler.Rel.Gen.set operands 0 (.lit 0xcafebabe)) 1 (.lit 0xa5)

private def fieldResult (i : Armv7em.Instr) : Option Word :=
  resultReg Reg4.r0 (outsideSym .base NoCompiler.Rel.Tm.ld 0x1000 0x1004 0 i bitFields)

example : fieldResult (.bfc Reg4.r0 8 15) = some 0xcafe00be := by decide +kernel
example : fieldResult (.bfi Reg4.r0 Reg4.r1 8 15) = some 0xcafea5be := by decide +kernel
example : fieldResult (.bfx false Reg4.r0 Reg4.r1 4 3) = some 0xa := by decide +kernel
example : fieldResult (.bfx true Reg4.r0 Reg4.r1 4 3) = some 0xfffffffa := by decide +kernel

private def carryInputs : NoCompiler.Rel.Side :=
  NoCompiler.Rel.Gen.set operands slotC (.br .beq (.var 0) (.lit 0))

private def carryTransfer (i : Armv7em.Instr) : NoCompiler.Rel.Res :=
  outsideSym .base NoCompiler.Rel.Tm.ld 0x1000 0x1004 0 i carryInputs

private def adc := Armv7em.Instr.adcReg Reg4.r0 Reg4.r1 Reg4.r2 .lsl 0 true false 4
private def sbc := Armv7em.Instr.sbcReg Reg4.r0 Reg4.r1 Reg4.r2 .lsl 0 true false 4

example : selectedReg 0 (carryTransfer adc) = some 11 := by decide +kernel
example : selectedReg 1 (carryTransfer adc) = some 10 := by decide +kernel
example : selectedReg 0 (carryTransfer sbc) = some 4 := by decide +kernel
example : selectedReg 1 (carryTransfer sbc) = some 3 := by decide +kernel

private def writeStack : Armv7em.Instr :=
  .addImm Reg4.sp Reg4.sp 4 false false 2

private def storeStack : Armv7em.Instr :=
  .str .w Reg4.r2 Reg4.sp (.post 4) 4

example : resultReg Reg4.sp (fullViaLowering .base NoCompiler.Rel.Tm.ld writeStack returnStack) =
    some 0 := by decide +kernel

example : resultReg Reg4.sp (outsideSym .base NoCompiler.Rel.Tm.ld 0x1000 0x1004 0
    storeStack returnStack) = some 0 := by decide +kernel

example : (match outsideSym .base NoCompiler.Rel.Tm.ld 0x1000 0x1004 0
    storeStack returnStack with
    | .next σ => some (σ.mem.M NoCompiler.Rel.Env.zero 0xffffffff)
    | _ => none) = some 0x44 := by decide +kernel

private def registerShift (st : ShiftType) (value count : Word) : NoCompiler.Rel.Res :=
  let σ := NoCompiler.Rel.Gen.set (NoCompiler.Rel.Gen.set operands 1 (.lit value)) 2 (.lit count)
  outsideSym .base NoCompiler.Rel.Tm.ld 0x1000 0x1004 0
    (.shiftReg st Reg4.r0 Reg4.r1 Reg4.r2 true false 4) σ

example : resultReg Reg4.r0 (registerShift .lsr 0x80000000 0x101) = some 0x40000000 :=
  by decide +kernel
example : resultReg Reg4.r0 (registerShift .asr 0x80000000 255) = some 0xffffffff :=
  by decide +kernel
example : resultFlag slotC (registerShift .lsl 1 32) = some true := by decide +kernel
example : resultFlag slotC (registerShift .lsl 1 33) = some false := by decide +kernel

private def branchLinkWrap : NoCompiler.Rel.Res :=
  outsideSym .base NoCompiler.Rel.Tm.ld 0xfffffffc 0 0 (.bl 0x100) (symbolic 0xfffffffc)

example : resultPc branchLinkWrap = some 0x100 := by decide +kernel
example : resultReg Reg4.lr branchLinkWrap = some 1 := by decide +kernel

private def branchLinkAliased : NoCompiler.Rel.Res :=
  outsideSym .base NoCompiler.Rel.Tm.ld 0x1000 0x1002 0 (.blx Reg4.lr)
    (NoCompiler.Rel.Gen.set operands 14 (.lit 0x2001))

example : resultPc branchLinkAliased = some 0x2000 := by decide +kernel
example : resultReg Reg4.lr branchLinkAliased = some 0x1003 := by decide +kernel

private def itJump (encoding : Halfword) : NoCompiler.Rel.Res :=
  sym .base (⟨0x1000, #[encoding]⟩ : Armv7em.Code) NoCompiler.Rel.Tm.ld 0x1000
    (setIT conditionInputs 8)

example : selectedPc 0 (itJump 0xe002) = some 0x1008 := by decide +kernel
example : selectedPc 1 (itJump 0xe002) = some 0x1002 := by decide +kernel

example : (match itJump 0x4770 with
    | .fork test yes no =>
      let select (v : Word) := if test.B { NoCompiler.Rel.Env.zero with w := fun _ => v } then yes else no
      (select 0).pc.isNone && (select 1).pc == some 0x1002
    | _ => false) = true := by decide +kernel

private def symbolicArithmeticShift : NoCompiler.Rel.Res :=
  let σ := NoCompiler.Rel.Gen.set (NoCompiler.Rel.Gen.set operands 1 (.lit 0x80000000)) 2 (.var 2)
  outsideSym .base NoCompiler.Rel.Tm.ld 0x1000 0x1004 0
    (.shiftReg .asr Reg4.r0 Reg4.r1 Reg4.r2 true false 4) σ

example : selectedReg 0 symbolicArithmeticShift = some 0x80000000 := by decide +kernel
example : selectedReg 1 symbolicArithmeticShift = some 0xc0000000 := by decide +kernel
example : selectedReg 32 symbolicArithmeticShift = some 0xffffffff := by decide +kernel
example : selectedReg 257 symbolicArithmeticShift = some 0xc0000000 := by decide +kernel

private def shiftUnderIT : NoCompiler.Rel.Res :=
  sym .base (⟨0x1000, #[0x4088]⟩ : Armv7em.Code) NoCompiler.Rel.Tm.ld 0x1000
    (setIT (NoCompiler.Rel.Gen.set conditionInputs 0 (.lit 1)) 8)

private def itDataResult (guard operand : Word) : NoCompiler.Rel.Res → Option Word
  | .fork test yes no =>
    let env := { NoCompiler.Rel.Env.zero with w := fun r => if r = 0 then guard else operand }
    some (((if test.B env then yes else no).regs 0).W env)
  | _ => none

private def carryUnderIT : NoCompiler.Rel.Res :=
  let regs := NoCompiler.Rel.Gen.set (NoCompiler.Rel.Gen.set conditionInputs 0 (.lit 7)) 1 (.lit 3)
  let regs := NoCompiler.Rel.Gen.set regs slotC (.br .beq (.var 1) (.lit 0))
  sym .base (⟨0x1000, #[0x4148]⟩ : Armv7em.Code) NoCompiler.Rel.Tm.ld 0x1000 (setIT regs 8)

example : itDataResult 0 0 carryUnderIT = some 11 := by decide +kernel
example : itDataResult 0 1 carryUnderIT = some 10 := by decide +kernel
example : itDataResult 1 0 carryUnderIT = some 7 := by decide +kernel

private def fieldUnderIT : NoCompiler.Rel.Res :=
  sym .base (⟨0x1000, #[0xf341, 0x1003]⟩ : Armv7em.Code) NoCompiler.Rel.Tm.ld 0x1000
    (setIT (NoCompiler.Rel.Gen.set conditionInputs 0 (.lit 1)) 8)

example : itDataResult 0 0xa5 fieldUnderIT = some 0xfffffffa := by decide +kernel
example : itDataResult 0 0x25 fieldUnderIT = some 2 := by decide +kernel
example : itDataResult 1 0xa5 fieldUnderIT = some 1 := by decide +kernel

example : itDataResult 0 3 shiftUnderIT = some 8 := by decide +kernel
example : itDataResult 1 3 shiftUnderIT = some 1 := by decide +kernel

example : (joinFlow (.blit true) { side := symbolic 0x1000 } { side := symbolic 0x1002 }).isNone =
    true := by decide +kernel

example : (joinFlow (.blit true) { side := symbolic 0x1000 }
    { side := { symbolic 0x1000 with mem := .mvar 1 } }).isNone = true := by decide +kernel

example : outsideSym .base NoCompiler.Rel.Tm.ld 0x1000 0x1002 0
    (.cbz false Reg4.r0 1) conditionInputs = .stuck := rfl

example : outsideSym .base NoCompiler.Rel.Tm.ld 0x1000 0x1002 0
    (.bCond 0 1 2) conditionInputs = .stuck := rfl

private def extensionResult (signed half : Bool) (rot : Nat) : Option Word :=
  let σ := NoCompiler.Rel.Gen.set operands 1 (.lit 0xabcdef89)
  resultReg Reg4.r1 (outsideSym .base NoCompiler.Rel.Tm.ld 0x1000 0x1004 0
    (.extend signed half Reg4.r1 Reg4.r1 rot 4) σ)

example : extensionResult false false 0 = some 0x89 := by decide +kernel
example : extensionResult true false 0 = some 0xffffff89 := by decide +kernel
example : extensionResult false true 16 = some 0xabcd := by decide +kernel
example : extensionResult true true 16 = some 0xffffabcd := by decide +kernel

private def divide (signed : Bool) (lhs rhs : Word) : NoCompiler.Rel.Res :=
  let σ := NoCompiler.Rel.Gen.set (NoCompiler.Rel.Gen.set operands 1 (.lit lhs)) 2 (.lit rhs)
  outsideSym .base NoCompiler.Rel.Tm.ld 0x1000 0x1004 0 (.div signed Reg4.r0 Reg4.r1 Reg4.r2) σ

example : resultReg Reg4.r0 (divide false 39 4) = some 9 := by decide +kernel
example : resultReg Reg4.r0 (divide true 0xffffffec 3) = some 0xfffffffa := by decide +kernel
example : resultReg Reg4.r0 (divide true 0x80000000 0xffffffff) = some 0x80000000 :=
  by decide +kernel
example : (match divide false 39 0 with
    | .stuck => true
    | _ => false) = true := by decide +kernel

private def reverseBytes (kind : RevKind) : NoCompiler.Rel.Res :=
  let σ := NoCompiler.Rel.Gen.set operands 1 (.lit 0xabcdf688)
  let width := match kind with
    | .rbit => 4
    | _ => 2
  outsideSym .base NoCompiler.Rel.Tm.ld 0x1000 ((0x1000 : Word) + BitVec.ofNat 64 width) 0
    (.rev kind Reg4.r1 Reg4.r1 width) σ

example : resultReg Reg4.r1 (reverseBytes .rev) = some 0x88f6cdab := by decide +kernel
example : resultReg Reg4.r1 (reverseBytes .rev16) = some 0xcdab88f6 := by decide +kernel
example : resultReg Reg4.r1 (reverseBytes .revsh) = some 0xffff88f6 := by decide +kernel
example : resultReg Reg4.r1 (reverseBytes .rbit) = some 0x116fb3d5 := by decide +kernel

private def multiplyHalfwords (topLeft topRight : Bool) : NoCompiler.Rel.Res :=
  let σ := NoCompiler.Rel.Gen.set (NoCompiler.Rel.Gen.set operands 1 (.lit 0xfffd0002))
    2 (.lit 0x0004fffb)
  outsideSym .withDsp NoCompiler.Rel.Tm.ld 0x1000 0x1004 0
    (.smulxy Reg4.r1 Reg4.r1 Reg4.r2 topLeft topRight) σ

example : resultReg Reg4.r1 (multiplyHalfwords false false) = some 0xfffffff6 := by decide +kernel
example : resultReg Reg4.r1 (multiplyHalfwords false true) = some 8 := by decide +kernel
example : resultReg Reg4.r1 (multiplyHalfwords true false) = some 15 := by decide +kernel
example : resultReg Reg4.r1 (multiplyHalfwords true true) = some 0xfffffff4 := by decide +kernel

private def parallelHalfwords (signed sub : Bool) (left right : Word) : NoCompiler.Rel.Res :=
  let σ := NoCompiler.Rel.Gen.set (NoCompiler.Rel.Gen.set operands 1 (.lit left)) 2 (.lit right)
  outsideSym .withDsp NoCompiler.Rel.Tm.ld 0x1000 0x1004 0
    (.padd16 signed sub Reg4.r1 Reg4.r1 Reg4.r2) σ

example : resultReg Reg4.r1 (parallelHalfwords false false 0x0000ffff 0x00010001) =
    some 0x00010000 := by decide +kernel
example : resultReg Reg4.r1 (parallelHalfwords true true 0x00010000 0x00000001) =
    some 0x0001ffff := by decide +kernel

private def leadingZeros (value : NoCompiler.Rel.Tm) : NoCompiler.Rel.Res :=
  outsideSym .base NoCompiler.Rel.Tm.ld 0x1000 0x1004 0
    (.clz Reg4.r1 Reg4.r1) (NoCompiler.Rel.Gen.set operands 1 value)

example : resultReg Reg4.r1 (leadingZeros (.lit 0)) = some 32 := by decide +kernel
example : resultReg Reg4.r1 (leadingZeros (.lit 1)) = some 31 := by decide +kernel
example : resultReg Reg4.r1 (leadingZeros (.lit 0x08000000)) = some 4 := by decide +kernel
example : (match leadingZeros (.var 1) with
    | .fork _ zero _ => resultReg Reg4.r1 (.next zero) == some 32
    | _ => false) = true := by decide +kernel

private def conditionalLeadingZeros : NoCompiler.Rel.Res :=
  let σ := setIT conditionInputs 0x08
  let code : Armv7em.Code := ⟨0x1000, #[0xfab0, 0xf080]⟩
  sym .base code NoCompiler.Rel.Tm.ld 0x1000 σ

-- The outer IT branch remains exposed, with the CLZ zero split joined in its taken arm.
example : (match conditionalLeadingZeros with
    | .fork _ yes no => yes.pc == some 0x1004 && no.pc == some 0x1004
    | _ => false) = true := by decide +kernel

private def halfwordMultiplyAccumulate (acc : Word) : NoCompiler.Rel.Res :=
  let σ := NoCompiler.Rel.Gen.set operands 0 (.lit acc)
  outsideSym .withDsp NoCompiler.Rel.Tm.ld 0x1000 0x1004 0
    (.smlaxy Reg4.r0 Reg4.r1 Reg4.r2 Reg4.r0 false false) σ

example : resultReg Reg4.r0 (halfwordMultiplyAccumulate 4) = some 25 := by decide +kernel
example : resultReg Reg4.r0 (halfwordMultiplyAccumulate 0x7fffffff) =
    some 0x80000014 := by decide +kernel

private def dualHalfwords (accumulate exchange : Bool) : NoCompiler.Rel.Res :=
  let σ := NoCompiler.Rel.Gen.set (NoCompiler.Rel.Gen.set operands 1 (.lit 0x00020003))
    2 (.lit 0xfffc0005)
  let σ := NoCompiler.Rel.Gen.set σ 0 (.lit 9)
  let i := if accumulate then .smlad Reg4.r0 Reg4.r1 Reg4.r2 Reg4.r0 exchange
    else .smuad Reg4.r0 Reg4.r1 Reg4.r2 exchange
  outsideSym .withDsp NoCompiler.Rel.Tm.ld 0x1000 0x1004 0 i σ

example : resultReg Reg4.r0 (dualHalfwords false false) = some 7 := by decide +kernel
example : resultReg Reg4.r0 (dualHalfwords false true) = some 0xfffffffe := by decide +kernel
example : resultReg Reg4.r0 (dualHalfwords true false) = some 16 := by decide +kernel
example : resultReg Reg4.r0 (dualHalfwords true true) = some 7 := by decide +kernel

private def saturated (signed : Bool) (bits : Nat) (word : NoCompiler.Rel.Tm) : NoCompiler.Rel.Res :=
  let σ := NoCompiler.Rel.Gen.set operands 1 word
  outsideSym .base NoCompiler.Rel.Tm.ld 0x1000 0x1004 0
    (.sat signed Reg4.r1 Reg4.r1 bits .lsl 0) σ

example : resultReg Reg4.r1 (saturated true 8 (.lit 0x7fffffff)) = some 127 := by decide +kernel
example : resultReg Reg4.r1 (saturated true 8 (.lit 0xffffff00)) =
    some 0xffffff80 := by decide +kernel
example : resultReg Reg4.r1 (saturated false 3 (.lit 0xffffffff)) = some 0 := by decide +kernel
example : resultReg Reg4.r1 (saturated false 3 (.lit 7)) = some 7 := by decide +kernel
example : (match saturated false 3 (.var 1) with
    | .fork _ yes _ => resultReg Reg4.r1 (.next yes) == some 7
    | _ => false) = true := by decide +kernel

private def saturatedArithmetic (sub dbl : Bool) (left right : NoCompiler.Rel.Tm) :
    NoCompiler.Rel.Res :=
  let σ := NoCompiler.Rel.Gen.set (NoCompiler.Rel.Gen.set operands 1 left) 2 right
  outsideSym .withDsp NoCompiler.Rel.Tm.ld 0x1000 0x1004 0
    (.qaddsub sub dbl Reg4.r2 Reg4.r1 Reg4.r2) σ

example : resultReg Reg4.r2 (saturatedArithmetic false false (.lit 0x7fffffff) (.lit 1)) =
    some 0x7fffffff := by decide +kernel
example : resultReg Reg4.r2 (saturatedArithmetic false false (.lit 0x80000000) (.lit 0xffffffff)) =
    some 0x80000000 := by decide +kernel
example : resultReg Reg4.r2 (saturatedArithmetic true false (.lit 0x80000000) (.lit 1)) =
    some 0x80000000 := by decide +kernel
example : resultReg Reg4.r2 (saturatedArithmetic true true (.lit 0) (.lit 0x40000000)) =
    some 0x80000001 := by decide +kernel
example : resultReg Reg4.r2 (saturatedArithmetic false true (.lit 3) (.lit 0xc0000000)) =
    some 0x80000003 := by decide +kernel
example : (match saturatedArithmetic true true (.var 1) (.var 2) with
    | .fork _ yes no => yes.pc == some 0x1004 && no.pc == some 0x1004
    | _ => false) = true := by decide +kernel

example : (match nestedViaLowering .withDsp NoCompiler.Rel.Tm.ld
    (.qaddsub true true Reg4.r0 Reg4.r1 Reg4.r2) (setIT conditionInputs 8) with
    | .fork _ yes no => yes.pc == some 0x1004 && no.pc == some 0x1004
    | _ => false) = true := by decide +kernel

private def wideMultiply (signed accumulate : Bool) (lo hi : Word) : NoCompiler.Rel.Res :=
  let σ := NoCompiler.Rel.Gen.set (NoCompiler.Rel.Gen.set operands 0 (.lit lo)) 1 (.lit hi)
  let σ := NoCompiler.Rel.Gen.set σ 2 (.lit 2)
  let i := match signed, accumulate with
    | false, false => Instr.umull Reg4.r0 Reg4.r1 Reg4.r0 Reg4.r2
    | true, false => Instr.smull Reg4.r0 Reg4.r1 Reg4.r0 Reg4.r2
    | false, true => Instr.umlal Reg4.r0 Reg4.r1 Reg4.r0 Reg4.r2
    | true, true => Instr.smlal Reg4.r0 Reg4.r1 Reg4.r0 Reg4.r2
  outsideSym .base NoCompiler.Rel.Tm.ld 0x1000 0x1004 0 i σ

example : resultReg Reg4.r0 (wideMultiply false false 0xffffffff 0) = some 0xfffffffe ∧
    resultReg Reg4.r1 (wideMultiply false false 0xffffffff 0) = some 1 := by decide +kernel
example : resultReg Reg4.r0 (wideMultiply true false 0xffffffff 0) = some 0xfffffffe ∧
    resultReg Reg4.r1 (wideMultiply true false 0xffffffff 0) = some 0xffffffff := by decide +kernel
example : resultReg Reg4.r0 (wideMultiply false true 0xffffffff 3) = some 0xfffffffd ∧
    resultReg Reg4.r1 (wideMultiply false true 0xffffffff 3) = some 5 := by decide +kernel
example : resultReg Reg4.r0 (wideMultiply true true 0xffffffff 3) = some 0xfffffffd ∧
    resultReg Reg4.r1 (wideMultiply true true 0xffffffff 3) = some 3 := by decide +kernel

#print axioms NoCompiler.Generic.Rel.word_sound
#print axioms NoCompiler.Generic.Rel.condition_sound

#print axioms NoCompiler.Armv7em.Rel.check_sound
#print axioms NoCompiler.Armv7em.Rel.sym_sound
end RelTests.Armv7emRelFlow
