import NoCompiler.ISA.AArch64.Rel.FactTransfer

/-! Fact transfer across region frames: what transfers, and the reported reason for what does
not (a store over a loaded word, an unpreserved register, unknown memory, a fact never checked). -/

namespace RelTests.RegionFacts
open NoCompiler NoCompiler.A64.Rel.Facts

/-- `[x0] = 7`, permission to read it, and the mapping. -/
def loaded : Fact := .eq (.load64 (.reg 0)) (.const 7)
def readable : Fact := .canRead (.reg 0) 8
def known : List Fact := [loaded, readable, .mapped]

/-- An 8-byte store at `x0 + off` that keeps `x0`. -/
def storeAt (off : Word) : Frame :=
  { regs := [(0, .reg 0)], mem := .writes [((Term.reg 0).add off, Arm64.MemWidth.X64.bytes)] }

/-- A store beside the loaded word keeps it. -/
example : report [storeAt 16] known [loaded, readable, .mapped] = [] := by decide +kernel
example : report [storeAt (-8)] known [loaded] = [] := by decide +kernel

/-- A store that overlaps the loaded word invalidates it; the permission still transfers. -/
example : report [storeAt 4] known [loaded, readable] = [(loaded, .memory (.reg 0) 8)] := by
  decide +kernel
example : resolved [storeAt 4] known [loaded, readable] = [readable] := by decide +kernel
example : report [storeAt (-4)] known [loaded] = [(loaded, .memory (.reg 0) 8)] := by decide +kernel

/-- A store through an unrelated register cannot be shown disjoint, so the load is unresolved. -/
def storeVia1 : Frame := { regs := [(0, .reg 0)], mem := .writes [(.reg 1, 8)] }
example : report [storeVia1] known [loaded] = [(loaded, .memory (.reg 0) 8)] := by decide +kernel

/-- A register the frame does not determine. -/
def clobbersX0 : Frame := { regs := [(1, .reg 1)], mem := .same }
example : report [clobbersX0] known [loaded, readable] =
    [(loaded, .reg 0), (readable, .reg 0)] := by decide +kernel

/-- Unknown memory: no load, no mapping. -/
def unknownMem : Frame := { regs := [(0, .reg 0)], mem := .unknown }
example : report [unknownMem] known known = [(loaded, .memory (.reg 0) 8), (.mapped, .mapping)] := by
  decide +kernel

/-- A dependent fact that the caller never checked. -/
example : report [storeAt 16] known [.canRead (.load64 (.reg 0)) 4] =
    [(.canRead (.load64 (.reg 0)) 4, .unchecked (.canRead (.load64 (.reg 0)) 4))] := by decide +kernel

/-- A register moved through a load: `x0' = [x0]`, so `[x0' + 8]` is `[[x0] + 8]`. -/
def deref : Frame := { regs := [(0, .load64 (.reg 0))], mem := .same }
example : report [deref, storeAt 16] [.canRead ((Term.load64 (.reg 0)).add 8) 8]
    [.canRead ((Term.reg 0).add 8) 8] = [] := by decide +kernel
/-- …but not when the store hit `[x0]` first. -/
example : report [deref, storeAt 0] [.canRead ((Term.load64 (.reg 0)).add 8) 8]
    [.canRead ((Term.reg 0).add 8) 8] = [(.canRead ((Term.reg 0).add 8) 8, .memory (.reg 0) 8)] := by
  decide +kernel

/-! ### Soundness on states -/

/-- An actual 8-byte store at `x0 + 16`: the loaded value, its permission and the mapping hold
    after it. -/
example (P : Perm) (s t : Arm64.State) (v : Word)
    (keep : t.readReg64 (.gpr 0) = s.readReg64 (.gpr 0))
    (store : t.mem = s.mem.writeSized .X64 (s.readReg64 (.gpr 0) + 16) v)
    (checked : All P s known) :
    t.mem.read64 (t.readReg64 (.gpr 0)) = 7 ∧ P.canRead (t.readReg64 (.gpr 0)) 8 ∧ A64.Mapped P t.mem :=
  let ⟨l, r, m, _⟩ := transferAll (need := known)
    (Chain.one (F := storeAt 16) ⟨⟨keep, trivial⟩, trivial, MemFrame.writeSized (a := (Term.reg 0).add 16) store⟩)
    checked (by decide +kernel)
  ⟨l, r, m⟩

/-- The overlapping store really changes the loaded word, so refusing to transfer it is necessary. -/
example : (Arm64.Memory.empty.writeSized .X64 4 0xffffffffffffffff).read64 0 ≠
    Arm64.Memory.empty.read64 0 := by decide +kernel

end RelTests.RegionFacts
