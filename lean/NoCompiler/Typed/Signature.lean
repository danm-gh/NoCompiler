import NoCompiler.Typed.Capability

/-
The parts of a signature's meaning that do not look at a machine state: the regions a function
may read and write, and the Pool (D4) that returned tokens and given capabilities come from.
The entry and exit conditions on a machine state are per ISA (`ISA/<target>/Typed/Sem`).

Part of the trusted base (docs/isa/trust.md).
-/
namespace NoCompiler.Typed

namespace Sig
variable (σ : Sig)

/-- Where returned tokens and given capabilities may come from: the `take`
    capabilities and the borrowed tokens, at entry (the proof's Pool, D4). -/
def pool (ι : Val) (F : TokFp) (x : Word) : Prop :=
  (∃ c ∈ σ.take, c.fp ι F x) ∨
    (∃ b ∈ σ.borrow, (match b.cap.kind with | .token _ => true | .bytes _ => false) = true ∧
      b.cap.fp ι F x)

def readRegions (ι : Val) (F : TokFp) : List Region :=
  (σ.entryCaps.filter (fun c => !c.exclusive)).flatMap (·.regions ι F)

def writeRegions (ι : Val) (F : TokFp) : List Region :=
  (σ.entryCaps.filter (·.exclusive)).flatMap (·.regions ι F)

end Sig

theorem Sig.pool_eq (σ : Sig) (ι : Val) (F : TokFp) (x : Word) :
    σ.pool ι F x = Shared.SigW.pool σ ι F x := rfl
theorem Sig.readRegions_eq (σ : Sig) (ι : Val) (F : TokFp) :
    σ.readRegions ι F = Shared.SigW.readRegions σ ι F := rfl
theorem Sig.writeRegions_eq (σ : Sig) (ι : Val) (F : TokFp) :
    σ.writeRegions ι F = Shared.SigW.writeRegions σ ι F := rfl

end NoCompiler.Typed
