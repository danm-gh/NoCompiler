import NoCompiler.Rel.Symbolic.DagNRun
import NoCompiler.Rel.Composition.RegionPair
import NoCompiler.ISA.AArch64.Rel.DagRun

/-! Address-region decisions and a reordered load/store through each DAG checker. -/

namespace RelTests.DagRegions

open NoCompiler
open NoCompiler.Rel.Dag (Lin)

private def rvTab : Array Rel.Dag.Atom := #[.entry 10, .entry 11, .init .ld (.const 0)]
private def normTab : Rel.DagN.Tab := #[(.entry 10, 0), (.entry 11, 1), (.init .ld (.const 0), 0)]
private def armTab : Array A64.Rel.Dag.Atom := #[.entry 10, .entry 11, .init .ld (.const 0)]

private def addr (i : Nat) (off : Word := 0) : Lin := ⟨off, [(i, 1)]⟩

private abbrev misses (regions : List Rel.Dag.Region) (a : Lin) (n : Nat) (b : Lin) (w : Nat)
    (expected : Bool) : Prop :=
  Rel.Dag.misses rvTab regions a n b w = expected ∧
  Rel.DagN.misses normTab regions a n b w = expected ∧
  A64.Rel.Dag.misses armTab regions a n b w = expected

private def separate (writable : Bool) : List Rel.Dag.Region :=
  [(10, 0, 8, writable), (11, 0, 8, false)]

example : misses [] (addr 0 8) 8 (addr 0) 8 true := by decide +kernel
example : misses [] (addr 0 7) 8 (addr 0) 8 false := by decide +kernel
example : misses (separate true) (addr 0) 8 (addr 1) 8 true := by decide +kernel
example : misses (separate true) (addr 1) 8 (addr 0) 8 true := by decide +kernel
example : misses (separate false) (addr 0) 8 (addr 1) 8 false := by decide +kernel
example : misses [] (addr 0) 8 (addr 1) 8 false := by decide +kernel
example : misses (separate true) (addr 0 1) 8 (addr 1) 8 false := by decide +kernel
example : misses (separate true) (addr 2) 8 (addr 1) 8 false := by decide +kernel
example : misses (separate true) (addr 3) 8 (addr 1) 8 false := by decide +kernel
example : misses (separate true) ⟨0, [(0, 2)]⟩ 8 (addr 1) 8 false := by decide +kernel
-- At a distance of -1, the first byte misses, and the second wraps onto the store.
example : misses [] (addr 0 (-1)) 1 (addr 0) 1 true := by decide +kernel
example : misses [] (addr 0 (-1)) 2 (addr 0) 1 false := by decide +kernel
-- Region inclusion uses the modular distance from the declared offset.
example : misses [(10, -1, 2, true), (11, 0, 8, false)]
    (addr 0) 1 (addr 1) 8 true := by decide +kernel
example : misses [(10, -1, 2, true), (11, 0, 8, false)]
    (addr 0) 2 (addr 1) 8 false := by decide +kernel

private def D : Dom := [(0x1000, 12)]

-- sd a2, 0(a0); ld a3, 0(a1); ret, and the first two instructions swapped.
private def rvL : Code := ⟨0x1000, #[0x00c53023, 0x0005b683, 0x00008067]⟩
private def rvR : Code := ⟨0x1000, #[0x0005b683, 0x00c53023, 0x00008067]⟩

private def rvCheck (regions : List Rel.Dag.Region) : Bool :=
  Rel.Dag.dagCheck rvL D 0x1000 rvR D 0x1000 { outs := [⟨13, by decide⟩], zone := 0, regions, fuel := 4 }

private def normCheck (regions : List Rel.Dag.Region) : Bool :=
  Rel.DagN.dagCheckN rvL D 0x1000 rvR D 0x1000 { outs := [⟨13, by decide⟩], zone := 0, regions, fuel := 4 }

-- Exercise the RV64 checkers through evaluation; their table machinery is checked in the
-- separate soundness modules imported above.
#guard rvCheck (separate true) = true
#guard normCheck (separate true) = true
#guard rvCheck [] = false
#guard normCheck [] = false

private def independentCert : Rel.DagN.DagCertN :=
  { outs := [13], zone := 0, regions := separate true, fuel := 8 }

private def loadStoreState (mem : Word → Byte) : State :=
  ⟨fun r => if r = 1 then 0x2000 else if r = 10 then 0x3000
    else if r = 11 then 0x4000 else if r = 12 then 42 else 0, 0x1000, mem, [], none⟩

private def zeroMem : Word → Byte := fun _ => 0
private def leftEntry : State := loadStoreState zeroMem
private def rightEntry (address : Word) : State :=
  loadStoreState (writeLE zeroMem address 99 1)

-- Different backing memory is accepted when the difference lies outside the load footprint.
#guard Rel.DagN.checkEntryValues rvL D 0x1000 rvR D 0x1000
  independentCert leftEntry (rightEntry 0x5000) = true

#guard Rel.DagN.checkEntryValues rvL D 0x1000 rvR D 0x1000
    independentCert leftEntry (rightEntry 0x4000) = false

set_option maxRecDepth 16000 in
example {l r : State}
    (accepted : Rel.DagN.dagCheckN rvL D 0x1000 rvR D 0x1000 independentCert = true)
    (independentInputs : Rel.DagN.checkEntryValues rvL D 0x1000 rvR D 0x1000
      independentCert leftEntry (rightEntry 0x5000) = true)
    (entryL : Rel.RelEntry D D leftEntry) (entryR : Rel.RelEntry D D (rightEntry 0x5000))
    (preL : Rel.DagN.PreN independentCert leftEntry)
    (preR : Rel.DagN.PreN independentCert (rightEntry 0x5000))
    (left : Rel.Run rvL D leftEntry l) (right : Rel.Run rvR D (rightEntry 0x5000) r) :
    l.reg 13 = r.reg 13 := by
  have equivalent := Rel.DagN.dagN_sound_independentMemory (C := independentCert) (by simp [independentCert])
    accepted rfl rfl entryL entryR preL preR
    (Rel.DagN.checkEntryValues_sound independentInputs) rfl rfl left right
  exact equivalent.2.2.2.1 13 (by decide)

-- Check actual symbolic executions of two code images without equating
-- the pointer register. Only the corresponding loaded bytes must agree.
private def readLeft : Code := ⟨0x1000, #[0x0005b683, 0x00008067]⟩
private def readRight : Code := ⟨0x2000, #[0x0005b683, 0x00000013, 0x00008067]⟩
private def readDom (c : Code) : Dom := [(c.base, 4 * c.words.size)]
private def readCert : Rel.DagN.DagCertN :=
  { outs := [13], zone := 0, regions := [], fuel := 6 }

private def readCheck (windows : Rel.DagN.ReadWindows) : Bool :=
  Rel.DagN.dagCheckNRegions readLeft (readDom readLeft) readLeft.base
    readRight (readDom readRight) readRight.base readCert [] windows

#guard readCheck [(11, 8)] = true
#guard readCheck [(11, 7)] = false
#guard readCheck [(10, 8)] = false
#guard readCheck [] = false

-- str x2, [x0]; ldr x3, [x1]; ret, and the first two instructions swapped.
private def armL : Code := ⟨0x1000, #[0xf9000002, 0xf9400023, 0xd65f03c0]⟩
private def armR : Code := ⟨0x1000, #[0xf9400023, 0xf9000002, 0xd65f03c0]⟩

private def armCert (regions : List Rel.Dag.Region) : A64.Rel.Dag.DAGCert :=
  { outs := [⟨3, by decide⟩], zone := 0, regions, fuel := 4 }

private def armHints (regions : List Rel.Dag.Region) : List Nat :=
  A64.Rel.Dag.hintsOf armL D 0x1000 armR D 0x1000 (armCert regions)

private def armCheck (regions : List Rel.Dag.Region) : Bool :=
  A64.Rel.Dag.dagCheckA armL D 0x1000 armR D 0x1000
    { armCert regions with hints := armHints regions }

private def armRegions : List Rel.Dag.Region := [(0, 0, 8, true), (1, 0, 8, false)]

example : armHints armRegions = [32, 32] := by decide +kernel
example : armCheck armRegions = true := by decide +kernel
example : armCheck [] = false := by decide +kernel

private def armIndependentCert : A64.Rel.Dag.DAGCert :=
  { armCert armRegions with hints := armHints armRegions }

private def armEntry (memory : Arm64.Memory) : Arm64.State :=
  let start : Arm64.State := { pc := 0x1000, mem := memory }
  let dst := start.writeReg64 (.gpr 0) 0x3000
  let src := dst.writeReg64 (.gpr 1) 0x4000
  let value := src.writeReg64 (.gpr 2) 42
  value.writeReg64 (.gpr 30) 0x2000

private def armOther (address : Word) : Arm64.State :=
  armEntry (Arm64.Memory.empty.write8 address 99)

#guard A64.Rel.Dag.checkEntryValues armL D 0x1000 armR D 0x1000
  armIndependentCert (armEntry Arm64.Memory.empty) (armOther 0x5000) = true

#guard A64.Rel.Dag.checkEntryValues armL D 0x1000 armR D 0x1000
  armIndependentCert (armEntry Arm64.Memory.empty) (armOther 0x4000) = false

set_option maxRecDepth 16000 in
example {l r : Arm64.State}
    (accepted : A64.Rel.Dag.dagCheckA armL D 0x1000 armR D 0x1000 armIndependentCert = true)
    (inputs : A64.Rel.Dag.checkEntryValues armL D 0x1000 armR D 0x1000
      armIndependentCert (armEntry Arm64.Memory.empty) (armOther 0x5000) = true)
    (entryL : A64.Rel.RelEntry D D (armEntry Arm64.Memory.empty))
    (entryR : A64.Rel.RelEntry D D (armOther 0x5000))
    (preL : A64.Rel.Dag.RegionsOk armRegions (armEntry Arm64.Memory.empty))
    (preR : A64.Rel.Dag.RegionsOk armRegions (armOther 0x5000))
    (left : A64.Rel.Run armL D (armEntry Arm64.Memory.empty) l)
    (right : A64.Rel.Run armR D (armOther 0x5000) r) :
    A64.reg l 3 = A64.reg r 3 := by
  have equivalent := A64.Rel.Dag.dagA_sound_independentMemory accepted rfl rfl
    entryL entryR preL preR (A64.Rel.Dag.checkEntryValues_sound inputs) rfl left right
  exact equivalent.2.2.1 3 (List.mem_append_left _ (by decide))

private def armReadL : Code := ⟨0x1000, #[0xf9400020, 0xd65f03c0]⟩
private def armReadR : Code := ⟨0x2000, #[0xf9400020, 0x91000000, 0xd65f03c0]⟩
private def armReadCert : A64.Rel.Dag.DAGCert := { outs := [0], zone := 0, regions := [], fuel := 6 }

private def armReadCheck (windows : Rel.RegionPair.ReadWindows) : Bool :=
  let hints := A64.Rel.Dag.hintsOf armReadL (readDom armReadL) armReadL.base
    armReadR (readDom armReadR) armReadR.base armReadCert
  A64.Rel.Dag.dagCheckARegions armReadL (readDom armReadL) armReadL.base
    armReadR (readDom armReadR) armReadR.base { armReadCert with hints } [] windows

#guard armReadCheck [(1, 8)] = true
#guard armReadCheck [(1, 7)] = false
#guard armReadCheck [(0, 8)] = false
#guard armReadCheck [] = false

private def pairedLoadPath (offset offsetR limit : Word) : Option Rel.Path :=
  let left := Rel.Tm.var 10
  let right := Rel.Tm.var 11
  Rel.RegionPair.extendLoadPath Rel.decArith [] 1 (.mvar 0) (.mvar 1)
    (.rop .add left (.lit offset)) (.rop .add right (.lit offsetR))
    left right (.lit offset) (.lit limit) .ld

-- The usual solver consumes a fact generated by the paired-access check.
#guard (pairedLoadPath 8 8 8).any fun path =>
  Rel.eqUnder Rel.decArith 1 path
    (.ld .ld (.mvar 0) (.rop .add (.var 10) (.lit 8)))
    (.ld .ld (.mvar 1) (.rop .add (.var 11) (.lit 8)))

#guard (pairedLoadPath 8 9 8).isNone
#guard (pairedLoadPath 9 9 8).isNone

-- Soundness follows the generated path through the existing equality solver.
example {ρ : Rel.Env} {pair : Rel.RegionPair} {sigL sigR : Typed.Sig} {valL valR : Typed.Val}
    {capL capR : Typed.BytesCap} {path : Rel.Path}
    (related : pair.Holds sigL sigR valL valR (ρ.m 0) (ρ.m 1))
    (left : Rel.byteCapAt sigL pair.left = some capL)
    (right : Rel.byteCapAt sigR pair.right = some capR)
    (baseL : ρ.w 10 = (capL.region valL).base)
    (baseR : ρ.w 11 = (capR.region valR).base)
    (size : 16 ≤ (capL.region valL).size)
    (checked : pairedLoadPath 8 8 8 = some path)
    (equal : Rel.eqUnder Rel.decArith 1 path
      (.ld .ld (.mvar 0) (.rop .add (.var 10) (.lit 8)))
      (.ld .ld (.mvar 1) (.rop .add (.var 11) (.lit 8))) = true) :
    loadVal .ld (ρ.m 0) (ρ.w 10 + 8) = loadVal .ld (ρ.m 1) (ρ.w 11 + 8) := by
  have pathSound := Rel.RegionPair.extendLoadPath_sound (ρ := ρ) (valL := valL) (valR := valR)
    (leftMem := .mvar 0) (rightMem := .mvar 1) (leftBase := .var 10) (rightBase := .var 11)
    (leftAddr := .rop .add (.var 10) (.lit 8)) (rightAddr := .rop .add (.var 11) (.lit 8))
    (offset := .lit 8) (limit := .lit 8) (fuel := 1) (P := [])
    Rel.decArith_sound (by simp [Rel.Path.Holds]) related left right baseL baseR .ld size checked
  exact Rel.eqUnder_sound Rel.decArith_sound _ _ _ _ equal pathSound

-- An output prefix can become equal even when both its address and its
-- initial contents differ. Bytes after the newly initialized prefix remain local.
example :
    BytesAgree (writeLE (fun _ => 0) 0x3000 42 1)
      (writeLE (fun _ => 99) 0x6000 42 1) 0x3000 0x6000 1 :=
  bytesAgree_writeLE 0x3000 0x6000 42 1 (by decide)

#guard writeLE (fun _ : Word => 0) 0x3000 42 1 0x3001 = 0
#guard writeLE (fun _ : Word => 99) 0x6000 42 1 0x6001 = 99

-- Both checkers must bind the two memories simultaneously when arriving
-- at a cut. A shared-memory cut cannot accept these independent sides.
private def splitCut : Rel.Cut := { pcL := 0x1000, pcR := 0x2000, mem := 4, memRight := some 5 }
private def cutL := Rel.cutSide false splitCut.pcLo [] [] 6
private def cutR := Rel.cutSide true (some splitCut.pcR) [] [] 7

#guard Rel.Gen.checkCut Rel.Lowered.isa Rel.decArith splitCut [] cutL cutR [] = true
#guard Rel.Gen.checkCut Rel.Lowered.isa Rel.decArith { splitCut with memRight := none } [] cutL cutR [] = false
#guard Rel.Gen.checkCut Rel.Lowered.isa Rel.decArith { splitCut with memRight := some 4 } [] cutL cutR [] = false
#guard Rel.Gen.checkCut A64.Rel.isa Rel.decArith splitCut [] cutL cutR [] = true
#guard Rel.Gen.checkCut A64.Rel.isa Rel.decArith { splitCut with memRight := none } [] cutL cutR [] = false

private def pairedStore (offsetL offsetR valueR : Word) : Bool :=
  let left := Rel.Tm.var 10
  let right := Rel.Tm.var 11
  Rel.RegionPair.checkStoreAccess Rel.decArith [] 1
    (.rop .add left (.lit offsetL)) (.rop .add right (.lit offsetR))
    left right (.lit offsetL) (.lit 8) (.lit 42) (.lit valueR)

#guard pairedStore 8 8 42 = true
#guard pairedStore 8 9 42 = false
#guard pairedStore 9 9 42 = false
#guard pairedStore 8 8 43 = false

-- The complete path check can use separate memory names through a return.
-- This mode frames each memory against its own initial term.
private def splitEntryCert : Rel.Cert := { outs := [], zone := 0, entryMemR := 9, fuel := 8 }
private def rvRet : Code := ⟨0x1000, #[0x00008067]⟩
private def armRet : Code := ⟨0x1000, #[0xd65f03c0]⟩

#guard Rel.check rvRet (readDom rvRet) rvRet.base rvRet (readDom rvRet) rvRet.base splitEntryCert = true
#guard Rel.check rvL D rvL.base rvL D rvL.base splitEntryCert = false
#guard A64.Rel.check armRet (readDom armRet) armRet.base armRet (readDom armRet) armRet.base
  splitEntryCert = true
#guard A64.Rel.check armL D armL.base armL D armL.base splitEntryCert = false

#guard ({ splitCut with memRight := some 9 } : Rel.Cut).keepsEntryMemories splitEntryCert = false

-- The complete path checker can consume a relational entry fact over
-- separate pointer variables and separately named memories.
private def rightPointerEntry (base : Word) : Rel.Side :=
  let side := splitEntryCert.rightEntry base
  { side with regs := fun r => if r = 11 then .var 45 else side.regs r }

private def pairedReadCert (withFact : Bool) : Rel.Cert :=
  { splitEntryCert with
    outs := [13]
    pre := if withFact then
      [.br .beq (.ld .ld (.mvar 0) (.var 11)) (.ld .ld (.mvar 9) (.var 45))]
      else [] }

private def checkedRelocatedRead (withFact : Bool) : Bool :=
  Rel.Gen.checkWithFrom Rel.Lowered.isa Rel.decArith [] readLeft (readDom readLeft) readRight (readDom readRight)
    (pairedReadCert withFact) (Rel.entrySide readLeft.base) (rightPointerEntry readRight.base)

#guard checkedRelocatedRead true = true
#guard checkedRelocatedRead false = false

private def checkedArmRelocatedRead (withFact : Bool) : Bool :=
  let right := splitEntryCert.rightEntry armReadR.base
  let right := { right with regs := fun r => if r = 1 then .var 45 else right.regs r }
  let cert : Rel.Cert := { splitEntryCert with
    outs := [0]
    pre := if withFact then
      [.br .beq (.ld .ld (.mvar 0) (.var 1)) (.ld .ld (.mvar 9) (.var 45))]
      else [] }
  Rel.Gen.checkWithFrom A64.Rel.isa Rel.decArith A64.preservedRegs
    armReadL (readDom armReadL) armReadR (readDom armReadR)
    cert (Rel.entrySide armReadL.base) right

#guard checkedArmRelocatedRead true = true
#guard checkedArmRelocatedRead false = false

set_option maxRecDepth 16000 in
example {ρ : Rel.Env} {pair : Rel.RegionPair} {sigL sigR : Typed.Sig}
    {valsL valsR : Typed.Val} {capL capR : Typed.BytesCap} {s t l r : State}
    (checked : checkedRelocatedRead true = true)
    (related : pair.Holds sigL sigR valsL valsR (ρ.m 0) (ρ.m 9))
    (capAtL : Rel.byteCapAt sigL pair.left = some capL)
    (capAtR : Rel.byteCapAt sigR pair.right = some capR)
    (baseL : ρ.w 11 = (capL.region valsL).base)
    (baseR : ρ.w 45 = (capR.region valsR).base)
    (width : 8 ≤ (capL.region valsL).size)
    (ctx : Rel.Gen.Ctx (M := Rel.traceMach s.trace) Rel.Lowered.isa ρ s (readDom readLeft) (readDom readRight) 9 t.mem)
    (repL : Rel.Gen.Rep (Rel.traceMach s.trace) 1 ρ (Rel.entrySide readLeft.base) s)
    (repR : Rel.Gen.Rep (Rel.traceMach s.trace) 1 ρ (rightPointerEntry readRight.base) t)
    (runL : Rel.Run readLeft (readDom readLeft) s l)
    (runR : Rel.Run readRight (readDom readRight) t r) :
    l.reg 13 = r.reg 13 := by
  have fact := Rel.RegionPair.load_fact (ρ := ρ) (leftMem := .mvar 0) (rightMem := .mvar 9)
    (leftAddr := .var 11) (rightAddr := .var 45) (offset := 0)
    related capAtL capAtR .ld width (by simpa using baseL) (by simpa using baseR)
  have pre : (Rel.factsPath (pairedReadCert true).pre).Holds ρ := by
    apply Rel.factsPath_holds
    intro f member
    simp [pairedReadCert] at member
    subst f
    exact fact
  have result := Rel.Gen.checkWith_sound_fromEntries (M := Rel.traceMach s.trace) (Rel.traceSym s.trace)
    Rel.decArith_sound checked ctx repL repR (by rfl) (by rfl) pre (Rel.run_gen runL) (Rel.run_gen runR)
  exact result.2.2.2.1 13 (by decide)

end RelTests.DagRegions
