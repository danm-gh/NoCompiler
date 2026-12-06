import L4Gen.Caller2.Main

/-!
The committed multi-region L4 example (docs/implementation/multi-region.md) in the default build: two
functions of `examples/l4gen/caller2.elf` replaced in one file, `inc3` by the hand-written region
equivalence `L4Gen.Caller2Hand.Inc3.eq`, `mul5` by the region checks. `L4Gen` is not a default
target; this import keeps the generated instance checked.
-/

#print axioms L4Gen.Caller2.Main.l4_contracts
#print axioms L4Gen.Caller2Hand.Inc3.eq
