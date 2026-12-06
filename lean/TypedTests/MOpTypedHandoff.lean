import NoCompiler.Generic.Transfer

namespace TypedTests.MOpTypedHandoff

open NoCompiler NoCompiler.Generic NoCompiler.Shared

private def domain : Transfer 8 Unit Empty Nat where
  step q
    | .setReg _ (.lit value) => some value.toNat
    | .store .. => some q
    | _ => none
  assume q c b :=
    match c with
    | .tt => if b then some q else none
    | _ => some q

private def operations : List (MOp 8 Unit Empty) :=
  [.setReg () (.lit 7),
   .store ⟨1, 1, false⟩ (.lit 0xff) (.lit 0x42),
   .ite .tt [.ite .tt [.sys, .guard (.not .tt)] []] [],
   .guard (.not .tt)]

example : domain.checkWithHandoff operations 0 (fun _ => false) (· == 7) = true := rfl
example : domain.checkWithHandoff operations 0 (fun _ => true) (· == 0) = false := rfl
example : domain.check operations 0 (fun _ => true) = false := rfl
example : domain.checkWithHandoff [.guard (.not .tt), .sys] 0 (fun _ => true) (fun _ => true) =
    false := rfl

example : domain.checkWithHandoff [.ite (.flag .z) [.sys] []] 0
    (fun _ => true) (fun _ => true) = true := rfl

example : domain.checkWithHandoff [.ite (.flag .z) [.sys] []] 0
    (fun _ => false) (fun _ => true) = false := rfl

private def sem : OpSem 8 Unit Empty Unit where
  opSem op _ _ _ := nomatch op

private def init : MState 8 Unit Unit :=
  { reg := fun _ => 0, mem := fun _ => 0, flags := ⟨false, false, false, false, false⟩,
    pc := 0, aux := () }

example : (let (out, es) := MOp.run sem operations init
    (out.handoff.map (fun s => (s.reg (), s.mem 0xff)), es)) =
    (some (7, 0x42), [.wr 0xff 1]) := by decide +kernel

#print axioms NoCompiler.Generic.Transfer.checkWithHandoff_sound
#print axioms NoCompiler.Generic.Transfer.checkInstructionWithHandoff_sound

end TypedTests.MOpTypedHandoff
