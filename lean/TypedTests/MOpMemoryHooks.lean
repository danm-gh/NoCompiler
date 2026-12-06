import NoCompiler.Shared.MOp

namespace TypedTests.MOpMemoryHooks

open NoCompiler.Shared

private def sem : OpSem 4 Unit Unit (Bool × List (BitVec 4)) where
  opSem _ _ flags aux := ([], flags, aux)
  accessOk aux write addr _ := if write then aux.1 else addr == 15#4
  storeAux aux addr n := (aux.1, (List.range n).map fun i => addr + BitVec.ofNat 4 i)

private def start (writable : Bool) : MState 4 Unit (Bool × List (BitVec 4)) where
  reg := fun _ => 3#4
  mem := fun _ => 0xff#8
  flags := ⟨false, false, false, false, false⟩
  pc := 0
  aux := (writable, [])

private def store (writable : Bool) (alignment : Nat) :=
  let (result, trace) := MOp.step sem (start writable)
    (.store ⟨2, alignment, false⟩ (.lit 15#4) (.reg ()))
  (result.toOption.map (fun (state : MState 4 Unit (Bool × List (BitVec 4))) => (state.mem 15, state.mem 0, state.aux.2)), trace)

-- A permitted store updates both modular addresses and their metadata.
example : store true 1 = (some (3#8, 0#8, [15#4, 0#4]), [.wr 15#4 2]) := by decide +kernel

-- Physical rejection and misalignment record the attempted span without committing a write.
example : store false 1 = (none, [.wr 15#4 2]) := by decide +kernel
example : store true 2 = (none, [.wr 15#4 2]) := by decide +kernel

-- Physical read permission uses the evaluated address.
example :
    let (result, trace) := MOp.step sem (start true) (.load () ⟨1, 1, false⟩ (.lit 0#4))
    (result.toOption.isSome, trace) = (false, [.rd 0#4 1]) := by decide +kernel

end TypedTests.MOpMemoryHooks
