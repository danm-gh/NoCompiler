import L4Gen.Caller2A64.Main

/-!
The committed AArch64 multi-region L4 example (default tool-checked image scans, kernel-checked
region proofs): two functions (`inc3`, `mul5`) of `examples/l4gen/caller2_a64.elf` replaced in one
file through the shared `l4gen`/`l4multi` generator (`A64Isa`). `L4Gen` is not a default target;
this import keeps the generated AArch64 multi-region instance checked in `RelTests`.
-/

#print axioms L4Gen.Caller2A64.Main.l4_contracts
