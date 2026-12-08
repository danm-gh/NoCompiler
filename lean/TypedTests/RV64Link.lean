import NoCompiler.Typed.Checker.Link

/-!
Kernel tests of the link domain (`NoCompiler/Typed/Link.lean`): calls, tail calls and returns
checked through the RV64 lowering. Positive cases are the shapes the typed checker accepts;
the negative ones must be rejected (semantic negatives: the instruction would fault or jump
elsewhere than the checked target).
-/
namespace TypedTests.RV64Link

open NoCompiler NoCompiler.Typed.Link

private def pc0 : Word := 0x1000#64

private def jumpsTo (ws : List Word) : Option Tgt → Bool
  | some (.words ws') => ws'.all (ws.contains ·)
  | _ => false

-- `jal ra, 0x40`: links `ra` and jumps to pc + 0x40.
example : flow noTgt (.jal 1 0x40#21) pc0 (fun q => q.linked && q.jump == some (.words [pc0 + 0x40#64])) = true := by
  decide +kernel

-- semantic negative: the target is not pc + 0x40.
example : flow noTgt (.jal 1 0x40#21) pc0 (fun q => q.jump == some (.words [pc0 + 0x44#64])) = false := by
  decide +kernel

-- semantic negative: a misaligned `jal` target faults (its guard fails).
example : flow noTgt (.jal 1 0x42#21) pc0 (fun _ => true) = false := by
  decide +kernel

-- `ret`: a jump to the entry's return address, `ra` not written.
example : flow retTgt (.jalr 0 1 0#12) pc0 (fun q => !q.linked && q.jump == some .entryRa) = true := by
  decide +kernel

-- semantic negative: `jalr zero, 4(ra)` is not a return (no target for the register jump).
example : flow retTgt (.jalr 0 1 4#12) pc0 (fun _ => true) = false := by
  decide +kernel

-- `jalr ra, 8(a5)` with `a5` one of two known callee bases.
private def two : Reg → BitVec 12 → Option Tgt := fun _ _ => some (.words [0x2000#64, 0x3000#64])

example : flow two (.jalr 1 15 8#12) pc0 (fun q => q.linked && jumpsTo [0x2000#64, 0x3000#64] q.jump) = true := by
  decide +kernel

-- semantic negative: one of the possible targets is not accepted.
example : flow two (.jalr 1 15 8#12) pc0 (fun q => jumpsTo [0x2000#64] q.jump) = false := by
  decide +kernel

-- semantic negative: a misaligned possible target faults.
private def odd : Reg → BitVec 12 → Option Tgt := fun _ _ => some (.words [0x2002#64])

example : flow odd (.jalr 1 15 8#12) pc0 (fun _ => true) = false := by
  decide +kernel

-- a tail call `jalr zero, 0(t1)` does not link `ra`.
example : flow two (.jalr 0 6 0#12) pc0 (fun q => !q.linked && jumpsTo [0x2000#64, 0x3000#64] q.jump) = true := by
  decide +kernel

-- unsupported: no other instruction passes through the link domain.
example : flow two (.load .ld 10 2 0#12) pc0 (fun _ => true) = false := by
  decide +kernel

end TypedTests.RV64Link
