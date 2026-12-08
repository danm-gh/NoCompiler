# Results

Benchmark drivers and their measured results live with the benchmarks: [benchmarks](../benchmarks/README.md), among them [whole-program replacement (L4 batch)](../benchmarks/equivalence/results/l4-batch.md), [equivalence](../benchmarks/equivalence/README.md) and the [binary analysis toolkit](../benchmarks/reverse-engineering/toolkit/results.md). This page records one evaluation on real embedded code.

## ARMv7E-M (Thumb-2): CMSIS-DSP and CMSIS-NN kernels

Sixteen freestanding Cortex-M4 / Cortex-M7 kernels modelled on CMSIS-DSP (basic math, support and statistics functions) and CMSIS-NN (activations) were compiled with clang and linked with ld.lld for both cores at `-O1`, `-O2` and `-Os` (soft float), and checked with the release CLI on the linked ELF32 files. The measurements were taken in kernel-only proof mode, before native evaluation became the default; native proofs are faster.

```sh
fixtures/armv7em/cmsis/build.sh OUT
nocompiler equiv prove OUT/cmsis-cortex-m4-O2.elf:arm_copy_q31 OUT/cmsis-cortex-m7-O2.elf:arm_copy_q31 --outs "" --zone 0 --kernel-only
nocompiler safe check fixtures/armv7em/cmsis/cmsis_base_m4.lean --target thumb --image OUT/cmsis-cortex-m4-O2.elf --prove
```

### Equivalence

| Suite | Pairs | Proved | Why the others were not |
|---|---|---|---|
| Cortex-M4 `-O2` vs Cortex-M7 `-O2` (alignment padding, scheduling) | 16 | 13 | two need stack-versus-destination disjointness of 32-bit masked addresses after a stored loop (`arm_add_q31`, `arm_sub_q31`); one 16× unrolled multi-loop kernel hit the time limit |
| Cortex-M4 `-Os` vs `-O2` (post- vs pre-indexed addressing, `cbz` vs IT blocks, counter direction) | 16 | 4 | loop pointers that differ by a constant offset, or counters that count the other way: inference proposes only equal registers at cuts, and normalisation does not cancel nested 32-bit offsets |

Every proof used only the three standard axioms. Kernel proofs took 1–10 s per pair; the one 64-bit dot product with 24 stack-slot table entries took about 50 s and needed an 8 GB memory cap.

### Memory safety

Six kernels were given Lean signatures and checked with the Thumb-2 typed checker: four loops (`arm_copy_q31`, `arm_fill_q31`, `arm_relu_q7`, `arm_q7_to_q15`) under the base profile and two DSP intrinsics (`cmsis_qadd`, `cmsis_smlabb`) under the DSP profile. All were accepted and proved (`Fn.check_sound`, total). Checking takes under a second; the kernel proofs of the loops took minutes, because the exported module carried the whole text section. Negative checks were rejected: the DSP kernels under the base profile, and copy and fill with a destination borrow 4 bytes too short.
