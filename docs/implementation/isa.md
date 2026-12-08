# The instruction-set models

Each ISA has a decoder and instruction semantics, a permission-checked step relation over a code image, a hardware step for the adequacy theorems, and a lowering to the shared micro-operations through which the generic checkers reach it ([soundness.md](soundness.md)). The decoders and semantics are trusted; how each is tested is in [trust.md](../trust.md). Coverage per feature is in [support-matrix.md](../reference/support-matrix.md).

```mermaid
flowchart LR
  Dec["decoder + semantics (trusted)"] --> Step["Step c P: fetch from the code image, permission-checked"]
  Dec --> Hw["hardware step (fetch from memory)"]
  Step -->|"adequacy: VerifiedImg.hw / Exec.hw_safe"| Hw
  Dec --> Low["IsaLowering (proved)"]
  Low --> Chk["generic typed and relational checkers"]
  Chk --> Step
```

| ISA | Semantics | Status |
| --- | --- | --- |
| RV64 (RV64IM + Zba + Zbb) | own model; a mixed-width variant with compressed instructions for whole programs | typed and relational, proved |
| AArch64 | the vendored Google DeepMind Arm model (Armv8.0-A and a few later features), unmodified, plus an extension layer | typed and relational, proved |
| ARMv7E-M / Thumb-2 (Cortex-M4/M7) | own model, integer and DSP subset | experimental: typed and relational, proved; no FPU, no compilation from source |

## RV64

The typed checker's model fetches 32-bit words. Whole-program and replacement proofs use a byte-addressed mixed-width model that also decodes compressed instructions, because linked programs contain them.

In a replacement proof, instructions outside the replaced region run on both sides from related states (registers equal, memories equal outside the replaced zone). For an instruction that reads and writes only registers, any deterministic function gives related results, so its exact meaning never enters the proof; what matters is **determinism** and an exact **footprint** (every memory access and control transfer visible). The mixed-width model therefore runs a fixed class of encodings as one step of an opaque, deterministic function `unmodeledStep` of the integer registers, FP registers and `fcsr`: F/D arithmetic, fused multiply-add, comparisons and conversions, accesses to `fflags`/`frm`/`fcsr`, and `fence`. Nothing else is known about that function, so every theorem holds whatever the hardware computes; the step moves the pc by 4, touches no memory and never faults. Counters (`rdcycle`, `rdtime`, `rdinstret`), `fence.i`, reserved encodings and anything touching memory or the pc are not in the class. Known gap: an FP operation with dynamic rounding traps on hardware if `frm` holds an invalid value; the model does not, so an original that sets an invalid `frm` is outside its input contract.

Memory-touching instructions are decoded exactly: compressed loads and stores, the compressed integer ALU forms, and the A extension on one hart. `lr` loads and sets the reservation; `sc` stores and writes 0 when the reservation matches, else writes 1 without storing, and clears it either way (spurious SC failure is not modelled, so the model covers runs where SC succeeds at its first matching attempt). AMOs are a read and a write returning the old value. `aq`/`rl` are ignored. All of these lower to micro-operations with the three lowering obligations proved.

## AArch64

The decoder and semantics are six files of the Google DeepMind code-verification model, vendored unmodified (a script checks this). The hardware step `HwStepUp` is upstream's step without hooks, proved equal to it against a pinned upstream. The extension layer adds instruction families upstream lacks, currently dot product (`SDOT`/`UDOT`), without changing upstream:

- the extension decodes only words upstream does not decode, so no upstream word changes meaning;
- a second step constructor (`Step.ext`) steps an extension instruction under the same conditions as upstream ones, and the hardware step runs the extension's execution on an extension word;
- each instruction declares its memory access (dot product is pure); a family without one does not step, so code using it is rejected.

Dot product: each 32-bit lane of `Vd` gets the sum of four byte products added modulo `2^32`, signed or unsigned, vector or by-element; the 64-bit form zeroes the upper half. It is tested against QEMU on all 480 variants, its decoder against LLVM (including every single-bit flip of each word), and three deliberately wrong semantics must each disagree with QEMU. Assemble with `+dotprod`.

Memory model choices: the machine faults on misalignment only where the architecture always does (sp-based accesses with misaligned sp, atomics, exclusives, acquire/release); ordinary unaligned `ldr`/`str` succeed, as on Normal memory with alignment checking off. On targets with the MMU off or on Device memory, results hold only for code whose accesses are aligned.

## ARMv7E-M / Thumb-2 (experimental)

Results are stated over `Armv7em.Step prof c P` (fetch 16/32-bit instructions from the code image, decode, permission check, execute) for `Profile.base` (ARMv7-M) or `Profile.withDsp` (ARMv7E-M); Cortex-M4 and Cortex-M7 share the model. The model is compared with `qemu-arm` on random programs (both CPUs) over registers, the stack area, a scratch buffer and the N, Z, C, V, Q flags, covering 16- and 32-bit encodings, IT blocks, shifts, multiplies and divides, bit-field, saturate, extend, the modelled DSP instructions and every load/store addressing mode. That test and an independent audit ([thumb2-isa.md](../audit/thumb2-isa.md)) found model bugs, each fixed with a regression theorem; one consequence is that a write to SP of a value with bits [1:0] set has no step, and the typed checker accepts an SP write only of a value it proves a multiple of 4.

**Not in the model** (no step): RRX, TEQ, ADC/SBC with an immediate; DSP instructions beyond the modelled ones (APSR.GE is not modelled); division by zero; unaligned loads and stores; floating point, system instructions, exceptions and `EXC_RETURN`; UNPREDICTABLE encodings and the PC/SP forms the audit flagged. A typed theorem proves a checked program never reaches one. A relational theorem is a partial equivalence: it says nothing about an input on which either side reaches one, while the processor would continue.

**32-bit values in the 64-bit relational checker.** The relational checker works on 64-bit words; the ARMv7E-M instance zero-extends registers, pcs and addresses, masks every computed value and address back to 32 bits, and keeps accesses aligned so none straddles `2^32`. The result is stated back in 32 bits, and the entry condition asks that the compared-out stack zone not wrap below address 0. Small pairs test that accepted pairs are equal exactly modulo `2^32` (carries, signed comparison, extension, shifts, addresses wrapping to 0) and that pairs only a 64-bit reading would accept are rejected.

**What equivalence means: ABI-level function equivalence.** Two functions called under AAPCS32 are entered in the same state and observed when each returns to the caller. Compared: the return pc, the result registers the certificate names, the callee-saved `r4`–`r11` and `sp`, and every memory byte outside the dead stack zone below the entry `sp`. Not compared: the APSR flags (caller-saved under AAPCS), other caller-saved registers, the zone, and the order, number and values of individual memory accesses (memory is plain RAM observed at return; no MMIO, interrupts or other bus masters). This is the right notion for replacing a compiled function behind its symbol. It is **not** enough when the compared code is a fragment whose successor reads the flags, a helper that returns its result in APSR, code followed by an `mrs` of Q or GE, a caller relying on stack bytes below its `sp`, or memory shared with devices, interrupt handlers, other cores or DMA. Also, nothing yet forbids a pointer argument into the dead stack zone; no AAPCS-conforming caller passes one, but the checker does not enforce it.

**Capabilities in the Lean checker.** The meaning of signatures is the shared one at `w = 32, k = 4`: an `int` field is an aligned 4-byte word equal to its value modulo `2^32`, a `u8` field a byte. The Lean Thumb checker tracks known fields of the signature's borrows (loads read them, stores at constant offsets update or drop them, joins and exit must entail them) and accepts guarded borrows in the function's own signature, usable only where the guard is entailed. It rejects `take`, `give`, tokens, heap capabilities and `partial` signatures, and callee signatures with fields or guards. Features the Rust Thumb checker accepts beyond these give `checked`, not `proved`, verdicts.
