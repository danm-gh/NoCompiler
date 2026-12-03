import NoCompiler.Rel.DagNRun
import NoCompiler.A64.Rel.DagRun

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

end RelTests.DagRegions
