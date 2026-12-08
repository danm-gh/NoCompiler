# Audit of the ARMv7E-M (Thumb-2) ISA model

An independent audit compared the Lean model of ARMv7E-M (decoder, instruction semantics, step relation, signature meaning and adequacy) with three references: the ARMv7-M Architecture Reference Manual (DDI0403E), `qemu-arm` with `-cpu cortex-m4` and `-cpu cortex-m7`, and `llvm-mc` / `llvm-objdump` for `thumbv7em-none-eabi`. The model is trusted (an ISA-model bug can make a wrong proof go through), so this audit is part of what supports it ([trust.md](../trust.md)). Finding IDs (C1–C5, N1–N2, M1–M4) are cited by the regression tests.

## Method and coverage

```mermaid
flowchart LR
  S["DDI0403E pseudocode"] -->|"spec review"| M["Lean model"]
  O["llvm-objdump (M4, M7)"] -->|"decode every 16-bit halfword, 269k 32-bit encodings"| M
  Q["qemu-arm (M4, M7)"] -->|"1,041 differential execution tests"| M
```

- **Decoder vs `llvm-objdump`:** all 59,392 16-bit halfwords and 268,912 stratified and random 32-bit encodings, covering every 32-bit instruction form of the model: no mismatch in width, mnemonic, operands, writeback or flag setting, and no Cortex-M4 / M7 difference. `llvm-objdump` itself accepts some `UNPREDICTABLE` encodings, which is why C4 and C5 were found by the specification review.
- **Execution vs QEMU:** 1,041 tests (arithmetic and logic, every shift kind at edge amounts, carry and overflow boundaries, IT blocks under all conditions, saturation and Q, bitfields, multiply and divide, all six DSP classes, every addressing mode, `LDM`/`STM`/`PUSH`/`POP`, PC-relative loads at both alignments, branches, and 120 random mixed programs), comparing all registers, flags and 512 bytes of RAM. 1,020 agreed bit for bit; the 21 differences are C1, C2 and M1–M3. Cortex-M4 and Cortex-M7 never differed: their differences (FPU, caches, TCM, pipeline) lie outside the modelled subset.
- **Profiles:** the base profile refuses all DSP instructions and the DSP profile accepts them; FP and system encodings are refused under both.

## Findings

Critical findings are cases where the model accepted wrong semantics or `UNPREDICTABLE` code. All are fixed, and each has a kernel-checked regression theorem; C1 also has a QEMU differential test.

| ID | Finding | Fix |
|---|---|---|
| C1 | 32-bit `MOVS.W Rd, Rm` inside an IT block did not set N and Z | flags are set in the concrete and both symbolic steps |
| C2 | a write to SP did not clear bits [1:0] (12 instruction forms) | fail-closed: writing SP a value with bits [1:0] set has no step; the typed checker accepts an SP write only when its solver shows the value is a multiple of 4. Code relying on the processor clearing the bits is rejected |
| C3 | `B<c>` in the last slot of a false IT block was accepted | `B<c>` anywhere in an IT block is refused |
| C4 | `ThumbExpandImm` accepted `imm12` = 0x100, 0x200, 0x300 (13 instructions) | those encodings do not decode |
| C5 | 16-bit `ADD PC, PC`, and non-last `ADD PC, Rm` in a false IT slot, were accepted | 16-bit `ADD (register)` with `Rd = PC` does not decode |

Known limitations, not fixed. Each is sound: it is unreachable, or it makes the model refuse code the processor runs.

| ID | Limitation |
|---|---|
| N1 | `condHolds 0xF` is false where the architecture says true; unreachable, since IT and `B<c>` refuse that condition |
| N2 | APSR.GE is not modelled, so `SADD16`/`SSUB16`/`UADD16`/`USUB16` do not record it; unobservable while `SEL` and `MRS` are refused, and must be added before either is |
| M1 | `MOV PC, Rm` to an odd target has no step (the processor clears bit 0) |
| M2 | unaligned single loads and stores have no step (the processor allows them when `CCR.UNALIGN_TRP` is clear) |
| M3 | `SDIV`/`UDIV` by zero has no step (the processor returns 0 when `CCR.DIV_0_TRP` is clear) |
| M4 | encodings outside the model (among them `TEQ`, `RRX`, `ADC`/`SBC` immediate, `SEL`, other parallel DSP, `PKHBT`, extend-and-add, general `LDMDB`/`STMDB`, FPU, system, barrier and exclusive instructions) do not decode |

## Reproducing

The routine check is the QEMU differential test of the Thumb-2 semantics in the typed checker's test suite; it skips with a message when clang, ld.lld, lake or `qemu-arm` ≥ 8 is missing. The full audit harness (a Lean runner and a Rust driver) is measurement tooling that CI does not run; it lives on the `audit/thumb2-isa` branch at commit `442dc1aa`. Checked out onto the current tree:

```bash
cd lean && nc-lean -t 300 -- lake build armv7emaudit
cd ../tools/thumb2-isa-audit && cargo build --release
cd ../.. && ./tools/thumb2-isa-audit/target/release/thumb2-isa-audit all
```

On the fixed model, C1 shows as agreement, C2–C5 as "Lean refuses", and M1–M3 as before.
