import NoCompiler.Typed.Checker.Soundness
/-! The exit policy's default (`Sig.exits = .returns`): `li a7, 93; ecall` (exit) is rejected
    unless the signature says `exits` (`exits := .mayExit`); then it is accepted and its
    meaning allows the run to end the process. Encoded by hand: `addi a7, zero, 93; ecall`. -/
open NoCompiler NoCompiler.Typed

namespace TypedTests.ExitDefault

def code : Code := ⟨0x1000#64, #[0x05d00893#32, 0x00000073#32]⟩

def regVar : List (Reg × Var) := keptRegs.zipIdx.map fun (r, i) => (r, 10 + i)
def kept : List (Reg × IExpr) := regVar.map fun (r, x) => (r, .var x)
def entryTy : STy := { regs := kept, facts := [], caps := [] }

def fn (σ : Sig) : Fn where
  sig := σ
  entry := 0x1000#64
  size := 2
  regVar := regVar
  loops := []
  fresh := 30
  types := [(0, entryTy), (1, { entryTy with regs := (17, .lit 93) :: entryTy.regs })]

def sigReturns : Sig := { params := [], inRegs := [] }
def sigExits : Sig := { params := [], inRegs := [], exits := .mayExit }

/-- Default policy: the exit is rejected. -/
theorem returns_rejected : (fn sigReturns).check code = false := by decide

/-- `exits`: accepted. -/
theorem exits_checked : (fn sigExits).check code = true := by decide

theorem exits_meets (T : TokEnv) :
    Meets code [((fn sigExits).entry, 4 * (fn sigExits).size)] (fn sigExits).entry T sigExits :=
  Fn.check_sound_leaf (fn sigExits) code T exits_checked rfl

end TypedTests.ExitDefault
