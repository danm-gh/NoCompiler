import NoCompiler.ISA.AArch64.Typed.Checker

open NoCompiler NoCompiler.A64 NoCompiler.Typed

private def f : A64.Fn :=
  { sig := { params := [], inRegs := [] }, entry := 0, size := 2,
    regVar := [], types := [], fresh := 100 }

private def lo : Constr := .le (.lit 0) (.var 42)
private def hi : Constr := .lt (.var 42) (.lit 64)
private def carried : Ty := { regs := [], facts := [lo, hi] }

-- A different order uses the entailment fallback.
example : f.sub carried [] {carried with facts := [hi, lo]} = true := by decide +kernel

-- Matching the uninstantiated syntax cannot bypass a nonempty substitution.
example : f.sub carried [(42, .lit 99)] carried = false := by decide +kernel
example : f.sub carried [(42, .lit 17)] carried = true := by decide +kernel

-- The next point can also skip or discard facts.
example : f.sub carried [] {carried with facts := [hi]} = true := by decide +kernel
