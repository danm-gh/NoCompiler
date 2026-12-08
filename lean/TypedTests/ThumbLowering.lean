import NoCompiler.ISA.Armv7EM.Typed.Checker

namespace TypedTests.ThumbLowering

open NoCompiler.Armv7em NoCompiler.Shared

private def entry : State :=
  { regs := fun _ => 0, pc := 0x1000#32, flagN := false, flagZ := false,
    flagC := false, flagV := false, flagQ := false, itState := 0x08#8, mem := fun _ => 0 }

private def nopRun := (Lower.lower (.nop 2)).map fun ops =>
  (MOp.run Lower.sem ops (Lower.view entry)).1.toOption.map fun s => (s.pc, s.aux.1)

example : nopRun = some (some (0x1002#32, 0#8)) := by decide +kernel

private def moveFlags (i : Instr) (s : State) :=
  (Lower.lower i).map fun ops =>
    (MOp.run Lower.sem ops (Lower.view s)).1.toOption.map
      fun (m : MState 32 Lower.Reg Lower.Aux) =>
        (m.reg (some Reg4.r0), m.flags.n, m.flags.z, m.flags.c)

private def lowHalf : State :=
  { entry with
    itState := 0
    regs := fun _ => 0xabcd5678#32
    flagC := true }

example : moveFlags (.movt Reg4.r0 0x1234) lowHalf =
    some (some (0x12345678#32, false, false, true)) := by decide +kernel

example : moveFlags (.movt Reg4.sp 0x1234) lowHalf = some none := by decide +kernel

example : moveFlags (.extend false false Reg4.r0 Reg4.r0 8 4) lowHalf =
    some (some (0x56#32, false, false, true)) := by decide +kernel

example : moveFlags (.extend true true Reg4.r0 Reg4.r0 8 4) lowHalf =
    some (some (0xffffcd56#32, false, false, true)) := by decide +kernel

example : moveFlags (.extend true true Reg4.r0 Reg4.r0 8 4) entry =
    some (some (0#32, false, false, false)) := by decide +kernel

example : NoCompiler.Generic.wordBound (.zext 8 (.reg Reg4.r0) : VExp 32 Reg4) = 256 := rfl

example : NoCompiler.Generic.wordBound (.zext 40 (.reg Reg4.r0) : VExp 32 Reg4) = 2 ^ 32 := rfl

example : moveFlags (.rev .rev Reg4.r0 Reg4.r0 2) lowHalf =
    some (some (0x7856cdab#32, false, false, true)) := by decide +kernel

example : moveFlags (.rev .rev16 Reg4.r0 Reg4.r0 2) lowHalf =
    some (some (0xcdab7856#32, false, false, true)) := by decide +kernel

example : moveFlags (.rev .revsh Reg4.r0 Reg4.r0 2) { lowHalf with regs := fun _ => 0xabcdf688 } =
    some (some (0xffff88f6#32, false, false, true)) := by decide +kernel

example : moveFlags (.rev .rbit Reg4.r0 Reg4.r0 4) { lowHalf with regs := fun _ => 1 } =
    some (some (0x80000000#32, false, false, true)) := by decide +kernel

example : moveFlags (.padd16 false false Reg4.r0 Reg4.r0 Reg4.r0)
    { lowHalf with itState := entry.itState } =
    some (some (0xabcd5678#32, false, false, true)) := by decide +kernel

example : moveFlags (.padd16 true false Reg4.r0 Reg4.r0 Reg4.r0) lowHalf =
    some (some (0x579aacf0#32, false, false, true)) := by decide +kernel

example : moveFlags (.clz Reg4.r0 Reg4.r0) { entry with itState := 0 } =
    some (some (32#32, false, false, false)) := by decide +kernel

example : moveFlags (.clz Reg4.r0 Reg4.r0) { lowHalf with regs := fun _ => 1 } =
    some (some (31#32, false, false, true)) := by decide +kernel

example : moveFlags (.clz Reg4.r0 Reg4.r0) lowHalf =
    some (some (0#32, false, false, true)) := by decide +kernel

private def halfAccumulate (acc : Word32) (q : Bool) :=
  let s := { lowHalf with
    flagQ := q
    regs := fun r => if r = Reg4.r0 then acc else if r = Reg4.r1 then 2 else 3 }
  (Lower.lower (.smlaxy Reg4.r0 Reg4.r1 Reg4.r2 Reg4.r0 false false)).map fun ops =>
    (MOp.run Lower.sem ops (Lower.view s)).1.toOption.map fun t => (t.reg (some Reg4.r0), t.flags.q)

example : halfAccumulate 4 false = some (some (10#32, false)) := by decide +kernel
example : halfAccumulate 4 true = some (some (10#32, true)) := by decide +kernel
example : halfAccumulate 0x7fffffff false = some (some (0x80000005#32, true)) := by decide +kernel

private def dualOverflow : Option (Option (Word32 × Bool)) :=
  let s := { lowHalf with regs := fun _ => 0x80008000 }
  (Lower.lower (.smuad Reg4.r0 Reg4.r0 Reg4.r0 false)).map fun ops =>
    (MOp.run Lower.sem ops (Lower.view s)).1.toOption.map fun t => (t.reg (some Reg4.r0), t.flags.q)

example : dualOverflow = some (some (0x80000000#32, true)) := by decide +kernel

private def saturateResult (signed : Bool) (bits : Nat) (word : Word32) :=
  let s := { lowHalf with regs := fun _ => word }
  (Lower.lower (.sat signed Reg4.r0 Reg4.r0 bits .lsl 0)).map fun ops =>
    (MOp.run Lower.sem ops (Lower.view s)).1.toOption.map fun t => (t.reg (some Reg4.r0), t.flags.q)

example : saturateResult true 8 0x7fffffff = some (some (127#32, true)) := by decide +kernel
example : saturateResult true 8 0xffffff00 = some (some (0xffffff80#32, true)) := by decide +kernel
example : saturateResult false 3 0xffffffff = some (some (0#32, true)) := by decide +kernel
example : saturateResult false 3 7 = some (some (7#32, false)) := by decide +kernel

example : moveFlags (.cmpImm Reg4.r0 0xabcd5678 2) lowHalf =
    some (some (0xabcd5678#32, false, true, true)) := by decide +kernel

example : moveFlags (.cmnImm Reg4.r0 0x5432a988) lowHalf =
    some (some (0xabcd5678#32, false, true, true)) := by decide +kernel

example : moveFlags (.tstImm Reg4.r0 0x80000000 (some false)) lowHalf =
    some (some (0xabcd5678#32, true, false, false)) := by decide +kernel

-- A destination that aliases an input is evaluated before the write.
example : moveFlags (.logImm .eor Reg4.r0 Reg4.r0 0xabcd5678 true (some false)) lowHalf =
    some (some (0#32, false, true, false)) := by decide +kernel

private def multiplyInput : State :=
  { entry with
    itState := 0
    regs := fun r => if r = Reg4.r0 then 2 else if r = Reg4.r1 then 3 else 11 }

example : moveFlags (.mul Reg4.r0 Reg4.r0 Reg4.r1 true false 2) multiplyInput =
    some (some (6#32, false, false, false)) := by decide +kernel

example : moveFlags (.mls Reg4.r0 Reg4.r0 Reg4.r1 Reg4.r2) multiplyInput =
    some (some (5#32, false, false, false)) := by decide +kernel

-- Shift amount 32 for LSR returns zero and carries the original sign bit.
example : moveFlags (.shiftImm .lsr Reg4.r0 Reg4.r0 32 true false 2) lowHalf =
    some (some (0#32, false, true, true)) := by decide +kernel

-- An arithmetic shift saturates the amount and preserves sign.
example : moveFlags (.shiftImm .asr Reg4.r0 Reg4.r0 60 true false 4) lowHalf =
    some (some (0xffffffff#32, true, false, true)) := by decide +kernel

-- ROR by a multiple of 32 uses the original high bit for carry.
example : moveFlags (.mvnReg Reg4.r0 Reg4.r0 .ror 32 true false 4) lowHalf =
    some (some (0x5432a987#32, false, false, true)) := by decide +kernel

example : moveFlags (.logReg .eor Reg4.r0 Reg4.r0 Reg4.r0 .lsl 32 true false 4) lowHalf =
    some (some (0xabcd5678#32, true, false, false)) := by decide +kernel

example : moveFlags (.movReg Reg4.r0 Reg4.r0 true 2) entry = some none := by decide +kernel

example : moveFlags (.movReg Reg4.sp Reg4.r1 false 2)
    { lowHalf with regs := fun _ => 3 } = some none := by decide +kernel

example : moveFlags (.movReg Reg4.r0 Reg4.pc false 2) lowHalf =
    some (some (0x1004#32, false, false, true)) := by decide +kernel

example : moveFlags (.bfx true Reg4.r0 Reg4.r0 16 7) lowHalf =
    some (some (0xffffffcd#32, false, false, true)) := by decide +kernel

example : moveFlags (.bfi Reg4.r0 Reg4.r0 8 15) lowHalf =
    some (some (0xabcd7878#32, false, false, true)) := by decide +kernel

example : moveFlags (.bfc Reg4.r0 10 7) lowHalf = some none := by decide +kernel

example : moveFlags (.addReg Reg4.sp Reg4.r0 Reg4.r1 .lsl 0 false false 2) multiplyInput =
    some none := by decide +kernel

example : moveFlags (.adcReg Reg4.r0 Reg4.r0 Reg4.r1 .lsl 0 true false 2)
    { multiplyInput with flagC := true } = some (some (6#32, false, false, false)) := by decide +kernel

example : moveFlags (.sbcReg Reg4.r0 Reg4.r0 Reg4.r1 .lsl 0 true false 2) multiplyInput =
    some (some (0xfffffffe#32, true, false, false)) := by decide +kernel

example : moveFlags (.div false Reg4.r0 Reg4.r1 Reg4.r2) multiplyInput =
    some (some (0#32, false, false, false)) := by decide +kernel

example : moveFlags (.div true Reg4.r0 Reg4.r1 Reg4.r2)
    { multiplyInput with regs := fun _ => 0 } = some none := by decide +kernel

private def saturatedAdd := Instr.qaddsub false false Reg4.r0 Reg4.r0 Reg4.r1

example : (Lower.isa .base).checkTransfer saturatedAdd (fun _ => true) = false := by decide +kernel

example : (Lower.isa .withDsp).checkTransfer saturatedAdd (fun _ => true) = true := by decide +kernel

private def saturationQ :=
  (Lower.lower saturatedAdd).map fun ops =>
    let s : State :=
      { entry with
        itState := 0
        regs := fun r => if r = Reg4.r0 then 0x7fffffff else 1 }
    (MOp.run Lower.sem ops (Lower.view s)).1.toOption.map
      (fun (m : MState 32 Lower.Reg Lower.Aux) => (m.reg (some Reg4.r0), m.flags.q))

example : saturationQ = some (some (0x7fffffff#32, true)) := by decide +kernel

private def signedProduct :=
  (Lower.lower (.smull Reg4.r0 Reg4.r1 Reg4.r0 Reg4.r1)).map fun ops =>
    let s : State :=
      { entry with
        itState := 0
        regs := fun r => if r = Reg4.r0 then 0xfffffffe else 3 }
    (MOp.run Lower.sem ops (Lower.view s)).1.toOption.map
      (fun (m : MState 32 Lower.Reg Lower.Aux) => (m.reg (some Reg4.r0), m.reg (some Reg4.r1)))

-- Both old operands are read before either aliased destination is written.
example : signedProduct = some (some (0xfffffffa#32, 0xffffffff#32)) := by decide +kernel

private def dynamicRorEntry : State :=
  { entry with
    itState := 0
    regs := fun r => if r = Reg4.r0 then 0x80000001 else 32 }

example : moveFlags (.shiftReg .ror Reg4.r0 Reg4.r0 Reg4.r1 true false 2) dynamicRorEntry =
    some (some (0x80000001#32, true, false, true)) := by decide +kernel

example : moveFlags (.shiftReg .lsl Reg4.r0 Reg4.r0 Reg4.r1 true false 2)
    { dynamicRorEntry with regs := fun r => if r = Reg4.r0 then 1 else 0x120 } =
      some (some (0#32, false, true, true)) := by decide +kernel

private def setNegative := Instr.movImm Reg4.r0 0x80000000#32 true true (some true) 2

example : moveFlags setNegative { entry with itState := 0 } =
    some (some (0x80000000#32, true, false, true)) := by decide +kernel

example : moveFlags setNegative { entry with flagZ := true } =
    some (some (0x80000000#32, false, true, false)) := by decide +kernel

example : moveFlags (.mvnImm Reg4.r0 0xffffffff#32 true (some true)) { entry with itState := 0 } =
    some (some (0#32, false, true, true)) := by decide +kernel

private def arithmeticFlags (i : Instr) (x : Word32) :=
  (Lower.lower i).map fun ops =>
    let s : State := { entry with itState := 0, regs := fun _ => x }
    (MOp.run Lower.sem ops (Lower.view s)).1.toOption.map
      fun (m : MState 32 Lower.Reg Lower.Aux) =>
        (m.reg (some Reg4.r0), m.flags.n, m.flags.z, m.flags.c, m.flags.v)

example : arithmeticFlags (.addImm Reg4.r0 Reg4.r0 1#32 true false 2) 0x7fffffff#32 =
    some (some (0x80000000#32, true, false, false, true)) := by decide +kernel

example : arithmeticFlags (.subImm Reg4.r0 Reg4.r0 1#32 true false 2) 0#32 =
    some (some (0xffffffff#32, true, false, false, false)) := by decide +kernel

example : arithmeticFlags (.rsbImm Reg4.r0 Reg4.r0 6#32 true false 2) 4#32 =
    some (some (2#32, false, false, true, false)) := by decide +kernel

-- An ADD to SP faults when its computed value is unaligned.
example : arithmeticFlags (.addImm Reg4.sp Reg4.sp 1#32 false false 2) 0#32 =
    some none := by decide +kernel

/-- On the layout already checked by `instrOk`, the lowered NOP has the previous edge verdict. -/
theorem nop_verdict (f : Fn) (k width : Nat) (S : Ty)
    (hw : f.offOf (k + 1) = f.offOf k + width) :
    f.stepBody k S (.nop width) =
      f.edgeOk k (k + 1)
        { S with it := if (S.it.toNat &&& 0xF) != 0 then State.itAdvance S.it else 0#8 } := by
  simp only [Fn.stepBody, Fn.linearTransfer, Bool.false_eq_true, ↓reduceIte]
  rw [Lower.Flow.checkNop_eq]
  have hp : f.pcOf k + BitVec.ofNat 32 width = f.pcOf (k + 1) := by
    simp [Fn.pcOf, hw, NoCompiler.Shared.add_ofNat_add]
  simp [hp]

private def run (i : Instr) (s : State) :=
  (Lower.lower i).map fun ops =>
    let (out, trace) := MOp.run Lower.sem ops (Lower.view s)
    (out.toOption.map MState.pc, trace)

example : run (.b 6 2) { entry with flagZ := true } = some (some 0x100a#32, []) := by
  decide +kernel

example : run (.b 6 2) entry = some (some 0x1002#32, []) := by decide +kernel

example : run (.b 1 2) { entry with itState := 0 } = some (none, []) := by decide +kernel

example : run (.bCond 0#4 6 2) { entry with itState := 0, flagZ := true } =
    some (some 0x100a#32, []) := by decide +kernel

-- An untaken branch does not evaluate its odd target's fault guard.
example : run (.bCond 0#4 1 2) { entry with itState := 0 } = some (some 0x1002#32, []) := by
  decide +kernel

example : run (.cbz false Reg4.r0 6) { entry with itState := 0 } =
    some (some 0x100a#32, []) := by decide +kernel

example : run (.cbz true Reg4.r0 6) { entry with itState := 0 } =
    some (some 0x1002#32, []) := by decide +kernel

private def branchTarget (q : Lower.Flow) : Bool := q.pc == 0x100a#32 && q.it == 0#8

example : Lower.checkBranch 6 2 0x1000#32 0#8 branchTarget = true := by decide +kernel
example : Lower.checkBranch 6 2 0x1000#32 0x08#8 branchTarget = true := by decide +kernel
example : Lower.checkBranch 6 2 0x1000#32 0x0c#8 (fun _ => true) = false := by decide +kernel
example : Lower.checkBranch 1 2 0x1000#32 0#8 (fun _ => true) = false := by decide +kernel

private def itTarget (q : Lower.Flow) : Bool := q.pc == 0x1002#32 && q.it == 0x08#8

example : Lower.checkTaken (.it 0#4 8#4) 0x1000#32 0#8 itTarget = true := by decide +kernel
example : Lower.checkTaken (.it 0#4 8#4) 0x1000#32 0x08#8 (fun _ => true) = false := by
  decide +kernel
example : Lower.checkTaken (.it 0#4 0#4) 0x1000#32 0#8 (fun _ => true) = false := by
  decide +kernel

private def adrResult :=
  (Lower.lower (.adr Reg4.r0 (-8) 2)).map fun ops =>
    (MOp.run Lower.sem ops (Lower.view { entry with pc := 2#32, itState := 0 })).1.toOption.map
      fun s => s.reg (some Reg4.r0)

example : adrResult = some (some 0xfffffffc#32) := by decide +kernel

private def store := Instr.str .w Reg4.r0 Reg4.r1 (.off 4) 2

example : run store { entry with itState := 0 } =
    some (some 0x1002#32, [.wr 4#32 4]) := by decide +kernel

example : run store entry = some (some 0x1002#32, []) := by decide +kernel

example : run (Instr.str .w Reg4.r0 Reg4.r1 (.off 1) 2) { entry with itState := 0 } =
    some (none, [.wr 1#32 4]) := by decide +kernel

private def storeWriteback (mode : AddrMode) :=
  (Lower.lower (.str .w Reg4.r0 Reg4.r1 mode 4)).map fun ops =>
    let s : State := { entry with itState := 0, regs := fun r => if r = Reg4.r1 then 0x2000#32 else 7#32 }
    let (out, trace) := MOp.run Lower.sem ops (Lower.view s)
    (out.toOption.map (fun (m : MState 32 Lower.Reg Lower.Aux) =>
      (m.reg (some Reg4.r1), m.mem 0x2004#32)), trace)

example : storeWriteback (.pre 4) = some (some (0x2004#32, 7#8), [.wr 0x2004#32 4]) := by
  decide +kernel

example : storeWriteback (.post 4) = some (some (0x2004#32, 0#8), [.wr 0x2000#32 4]) := by
  decide +kernel

example : storeWriteback (.reg Reg4.r0 2) =
    some (some (0x2000#32, 0#8), [.wr 0x201c#32 4]) := by decide +kernel

/-- With byte alignment satisfied, the invalid SP writeback still faults before any store. -/
example : run (.str .b Reg4.r0 Reg4.sp (.post 1) 4) { entry with itState := 0 } =
    some (none, []) := by decide +kernel

private def loadWriteback (mode : AddrMode) :=
  (Lower.lower (.ldr .h false Reg4.r1 Reg4.r1 mode 4)).map fun ops =>
    let s : State :=
      { entry with
        itState := 0
        regs := fun r => if r = Reg4.r1 then 0x2000#32 else 2#32
        mem := fun a => if a = 0x2004#32 then 0x80#8 else 0#8 }
    let (out, trace) := MOp.run Lower.sem ops (Lower.view s)
    (out.toOption.map (fun (m : MState 32 Lower.Reg Lower.Aux) => m.reg (some Reg4.r1)), trace)

example : loadWriteback (.pre 4) = some (some 0x80#32, [.rd 0x2004#32 2]) := by decide +kernel
example : loadWriteback (.post 4) = some (some 0#32, [.rd 0x2000#32 2]) := by decide +kernel
example : loadWriteback (.reg Reg4.r0 1) = some (some 0x80#32, [.rd 0x2004#32 2]) := by decide +kernel
example : run (.ldr .b false Reg4.r0 Reg4.sp (.post 1) 4) { entry with itState := 0 } =
    some (none, []) := by decide +kernel

private def signedLiteral :=
  (Lower.lower (.ldrLit .b true Reg4.r0 0 4)).map fun ops =>
    let s := { entry with itState := 0, mem := fun a => if a = 0x1004#32 then 0x80#8 else 0#8 }
    let (out, trace) := MOp.run Lower.sem ops (Lower.view s)
    (out.toOption.map (fun (m : MState 32 Lower.Reg Lower.Aux) => m.reg (some Reg4.r0)), trace)

example : signedLiteral = some (some 0xffffff80#32, [.rd 0x1004#32 1]) := by decide +kernel

private def literalImage : Code := ⟨0x1000#32, #[0x4800#16, 0x4770#16]⟩

private def literalFn (extent : Int) : Fn :=
  let regs : List (Reg4 × NoCompiler.Typed.Var) :=
    [(14, 0), (4, 1), (5, 2), (6, 3), (7, 4), (8, 5), (9, 6), (10, 7), (11, 8), (13, 9)]
  let start : Ty := { regs := regs.map fun (r, x) => (r, .var x) }
  let sig : NoCompiler.Typed.Sig :=
    { params := []
      inRegs := []
      borrow := [⟨⟨.tt, .bytes ⟨.lit 0x1004, .lit extent, .ro, false, []⟩⟩, []⟩] }
  { sig := sig
    entry := literalImage.base
    offsets := [0, 2, 4]
    regVar := regs
    fresh := 10
    types := [(0, start), (1, start)] }

private def clzImage : Code := ⟨0x1000#32, #[0xfab0#16, 0xf080#16, 0x4770#16]⟩

example : clzImage.instr clzImage.base = some (.clz Reg4.r0 Reg4.r0) := by decide +kernel

example : ({ literalFn 0 with offsets := [0, 4, 6] } : Fn).instrOk .base clzImage 0 =
    true := by decide +kernel

example :
    ((literalFn 4).assignTransfer { regs := [] } 0x1002 Reg4.r0 (Lower.literalAddress 8)).bind
      (fun S => S.reg Reg4.r0) = some (.lit 0x100c) := by decide +kernel

example :
    ((literalFn 4).assignTransfer { regs := [] } 0x1002 Reg4.pc (.lit 0)).isNone = true := by decide +kernel

example : (literalFn 4).check .base literalImage = true := by decide +kernel

-- Semantic negative: the load would read beyond the capability.
example : (literalFn 3).check .base literalImage = false := by decide +kernel

private def checkDivide (divisor : Int) : Bool :=
  let fn := { literalFn 4 with offsets := [0, 4, 6] }
  let ty := (fn.tyAt 0 |>.getD { regs := [] }).setReg Reg4.r1 (.lit divisor)
  fn.checkLinear 0 ty (.div false Reg4.r0 Reg4.r0 Reg4.r1)

example : checkDivide 3 = true := by decide +kernel

-- Semantic negative: division by zero faults.
example : checkDivide 0 = false := by decide +kernel

private def checkStore (address extent : Int) (write : Bool) : Bool :=
  let fn := literalFn extent
  let cap : NoCompiler.Typed.Borrow :=
    ⟨⟨.tt, .bytes ⟨.lit 0x1004, .lit extent, if write then .rw else .ro, false, []⟩⟩, []⟩
  let fn := { fn with sig := { fn.sig with borrow := [cap] } }
  let ty := (fn.tyAt 0 |>.getD { regs := [] }).setReg Reg4.r1 (.lit address)
  fn.checkLinear 0 ty (.str .w Reg4.r0 Reg4.r1 (.off 0) 2)

example : checkStore 0x1004 4 true = true := by decide +kernel

-- Semantic negatives: insufficient byte extent, missing write permission, and misalignment.
example : checkStore 0x1004 3 true = false := by decide +kernel
example : checkStore 0x1004 4 false = false := by decide +kernel
example : checkStore 0x1005 8 true = false := by decide +kernel

private def loadTrackedSlot (offset : Int) :=
  let fn := literalFn 0
  let fn := { fn with sig := { fn.sig with stack := 8 } }
  let oldSp : NoCompiler.Typed.IExpr := .var 9
  let ty : Ty := { regs := [(Reg4.sp, oldSp)], slots4 := [(-4, .lit 37)] }
  (fn.loadTransfer ty 0x1000 Reg4.r0 ⟨4, 4, false⟩
    (.bin .add (Lower.readReg Reg4.sp) (.lit (BitVec.ofInt 32 offset)))).bind fun next =>
      next.reg Reg4.r0

example : loadTrackedSlot (-4) = some (.lit 37) := by decide +kernel

-- Semantic negative: the stack read would extend past the entry SP.
example : loadTrackedSlot 0 = none := by decide +kernel

private def stackReturn (trackLink : Bool) : Bool :=
  let fn := literalFn 0
  let start := (fn.tyAt 0).getD { regs := [] }
  let beforePop := start.setReg Reg4.sp ((NoCompiler.Typed.IExpr.var 9).sub (.lit 4))
  let beforePop := if trackLink then beforePop.setSlot4 (-4) (.var 0) else beforePop
  let sig := { fn.sig with stack := 4, borrow := [] }
  let fn := { fn with sig, types := [(0, start), (1, beforePop)] }
  fn.check .base ⟨0x1000#32, #[0xb500#16, 0xbd00#16]⟩

-- PUSH saves the entry link. POP restores SP and returns through the tracked word.
example : stackReturn true = true := by decide +kernel

-- Unsupported without a certificate that identifies the saved link word.
example : stackReturn false = false := by decide +kernel

private def checkedCall (target : Int) (indirect hasCallee : Bool) : Bool :=
  let fn := literalFn 0
  let start := (fn.tyAt 0).getD { regs := [] }
  let S := if indirect then
    (start.setReg Reg4.r0 (.var 10)).addFacts [eqMod32 (.var 10) (.lit target)]
    else start
  let next := start.dropReg Reg4.lr
  let callee : NoCompiler.Typed.Sig := { params := [], inRegs := [] }
  let offsets := if indirect then [0, 2, 4] else [0, 4, 6]
  let callees := if hasCallee then [(0x1020#32, callee)] else []
  let fn := { fn with offsets, callees, types := [(0, S), (1, next)] }
  let words := if indirect then #[0x4780#16, 0xbf00#16] else #[0xf000#16, 0xf80e#16, 0xbf00#16]
  fn.instrOk .base ⟨0x1000#32, words⟩ 0

example : checkedCall 0 false true = true := by decide +kernel

-- The target is symbolic. The checker resolves it from its modular equality fact.
example : checkedCall 0x1021 true true = true := by decide +kernel

-- Semantic negative: an even BLX pointer cannot enter Thumb code.
example : checkedCall 0x1020 true true = false := by decide +kernel

-- Unsupported: no callee contract is available for this call.
example : checkedCall 0 false false = false := by decide +kernel

example : run (.strd Reg4.r0 Reg4.r1 Reg4.r2 (.off 4)) { entry with itState := 0 } =
    some (some 0x1004#32, [.wr 4#32 4, .wr 8#32 4]) := by decide +kernel

example : run (.push 3 2) { entry with itState := 0 } =
    some (some 0x1002#32, [.wr 0xfffffff8#32 4, .wr 0xfffffffc#32 4]) := by decide +kernel

example : run (.push 0x2000 2) { entry with itState := 0 } =
    some (none, []) := by decide +kernel

example : run (.stm Reg4.r2 3 true 2) { entry with itState := 0, regs := fun _ => 0xfffffffc } =
    some (some 0x1002#32, [.wr 0xfffffffc#32 4, .wr 0#32 4]) := by decide +kernel

private def returnWord (low : BitVec 8) : State :=
  { entry with
    itState := 0
    mem := fun a => if a = 0 then low else if a = 1 then 0x20 else 0 }

example : run (.pop 0x8000 2) (returnWord 1) =
    some (some 0x2000#32, [.rd 0#32 4]) := by decide +kernel

-- The read takes place before the architectural check of a loaded PC.
example : run (.pop 0x8000 2) (returnWord 0) =
    some (none, [.rd 0#32 4]) := by decide +kernel

private def loadOverBase :=
  (Lower.lower (.ldm Reg4.r0 3 true 2)).map fun ops =>
    let s : State :=
      { entry with
        itState := 0
        mem := fun a => if a = 0 then 0x55 else if a = 4 then 0x66 else 0 }
    (MOp.run Lower.sem ops (Lower.view s)).1.toOption.map
      (fun (m : MState 32 Lower.Reg Lower.Aux) => (m.reg (some Reg4.r0), m.reg (some Reg4.r1)))

-- A base on the list is loaded, keeps that value, and does not affect later addresses.
example : loadOverBase = some (some (0x55#32, 0x66#32)) := by decide +kernel

private def unsupportedSpImage : Code := ⟨0x1000#32, #[0xf8df#16, 0xd000#16]⟩

example : unsupportedSpImage.instr unsupportedSpImage.base =
    some (.ldrLit .w false Reg4.sp 0 4) := by decide +kernel

-- Unsupported even when an inconsistent type makes both IT paths infeasible.
example :
    ({ literalFn 4 with
      offsets := [0, 4]
      types := [(0, { regs := [], it := 0x08, facts := [.ff] })] } : Fn).instrOk .base unsupportedSpImage 0 = false := by decide +kernel

private def dualLoad (rt rt2 rn : Reg4) (mode : DualMode) :=
  (Lower.lower (.ldrd rt rt2 rn mode)).map fun ops =>
    let s : State :=
      { entry with
        itState := 0
        regs := fun _ => 0x2000#32
        mem := fun a => if a = 0x2000#32 then 0x12#8 else if a = 0x2004#32 then 0x34#8 else 0#8 }
    let (out, trace) := MOp.run Lower.sem ops (Lower.view s)
    (out.toOption.map (fun (m : MState 32 Lower.Reg Lower.Aux) =>
      (m.reg (some rt), m.reg (some rt2), m.reg (some rn))), trace)

example : dualLoad Reg4.r0 Reg4.r1 Reg4.r2 (.post 8) =
    some (some (0x12#32, 0x34#32, 0x2008#32), [.rd 0x2000#32 4, .rd 0x2004#32 4]) := by
  decide +kernel

-- The first load writes the base register, but the second read still uses the original address.
example : dualLoad Reg4.r2 Reg4.r1 Reg4.r2 (.post 8) =
    some (some (0x12#32, 0x34#32, 0x12#32), [.rd 0x2000#32 4, .rd 0x2004#32 4]) := by
  decide +kernel

/-- Unsupported: the Thumb model has no SVC environment handoff. -/
example : (Lower.isa .base).checkTransfer (.sysUnsupported "svc" 2) (fun _ => true) = false := by
  decide +kernel

private def linkResult (i : Instr) (lr : Addr32) :=
  (Lower.lower i).map fun ops =>
    let s : State :=
      { entry with
        itState := 0
        regs := fun r => if r = Reg4.lr then lr else 0 }
    let (out, trace) := MOp.run Lower.sem ops (Lower.view s)
    (out.toOption.map (fun (m : MState 32 Lower.Reg Lower.Aux) => (m.pc, m.reg (some Reg4.lr))), trace)

example : linkResult (.bl 8) 0 = some (some (0x100c#32, 0x1005#32), []) := by decide +kernel

example : linkResult (.bx Reg4.lr) 0xfffffff9 = some (none, []) := by decide +kernel

example : linkResult (.bx Reg4.lr) 0x2001 = some (some (0x2000#32, 0x2001#32), []) := by
  decide +kernel

-- BLX reads the old LR before writing the return address.
example : linkResult (.blx Reg4.lr) 0x2001 = some (some (0x2000#32, 0x1003#32), []) := by
  decide +kernel

private def testOps (take : Bool) : List Lower.Op :=
  [.ite (if take then .tt else .not .tt)
    [.ite .tt [.setPc (.lit 0x2000#32), .sys] []]
    [.guard (.not .tt)],
   .store ⟨1, 1, false⟩ (.lit 0#32) (.lit 1#32)]

private def testHandoff (take : Bool) :=
  let (out, trace) := MOp.run Lower.sem (testOps take) (Lower.view entry)
  (out.handoff.map MState.pc, out.toOption.isSome, trace)

-- The taken nested trap carries the updated PC and prevents the later store.
example : testHandoff true = (some 0x2000#32, false, []) := by decide +kernel

-- The untaken trap does not hand off, and the fault prevents the later store.
example : testHandoff false = (none, false, []) := by decide +kernel

-- A feasible taken edge must have an even Thumb target.
example : Lower.checkConditional 0 3 2 0x1000 true (fun _ => true) = false := by decide +kernel

-- The odd target is irrelevant on the not-taken path.
example : Lower.checkConditional 0 3 2 0x1000 false
    (fun q => q.pc == 0x1002 && q.it == 0) = true := by decide +kernel

example : Lower.checkConditional 0 4 4 0x1000 true
    (fun q => q.pc == 0x1008 && q.it == 0) = true := by decide +kernel

example : Lower.checkCompareBranch true Reg4.r1 8 0x1000 true
    (fun q => q.pc == 0x100c && q.it == 0) = true := by decide +kernel

example : Lower.checkCompareBranch false Reg4.r1 8 0x1000 false
    (fun q => q.pc == 0x1002 && q.it == 0) = true := by decide +kernel

private def flowEntry : Lower.BranchFlow := ⟨Lower.Flow.entry 0x1000#32 0#8, 0⟩

/-- The abstract checker follows nested branches through to the joined continuation. -/
example :
    (Lower.BranchFlow.transfer 0).check
      [.ite .tt [.ite .tt [.setPc (.lit 0x2000#32)] []] [],
       .setPc (.bin .add .pc (.lit 2#32))]
      flowEntry (fun q => q.pc == 0x1002#32 || q.pc == 0x2002#32) = true := by
  decide +kernel

/-- A possible syscall handoff must be discharged explicitly. -/
example :
    (Lower.BranchFlow.transfer 0).check [.ite .tt [.ite .tt [.sys] []] []]
      flowEntry (fun _ => true) = false := by
  decide +kernel

/-- With Z unknown, checking only the taken path would miss the other exit. -/
example :
    (Lower.BranchFlow.transfer 0).check [.ite (.flag .z) [.setPc (.lit 0x2000#32)] []]
      flowEntry (fun q => q.pc == 0x2000#32) = false := by
  decide +kernel

end TypedTests.ThumbLowering
