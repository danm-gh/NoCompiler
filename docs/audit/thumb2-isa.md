# Independent Audit of the ARMv7E-M (Thumb-2) ISA Model (PR #74)

- **Audited commit:** `692643b5` (`origin/feat/thumb2-shared-isa`, PR #74)
- **Audit branch:** `audit/thumb2-isa`
- **Audited files:**
  - `lean/isa/armv7em/NoCompiler/Armv7em/Isa.lean`
  - `lean/NoCompiler/Armv7em/Machine.lean`
  - `lean/NoCompiler/Armv7em/ImageStep.lean`
  - `lean/NoCompiler/Armv7em/Spec.lean`, `Sem.lean`, `Adequacy.lean`
- **Oracles & reference:**
  - ARMv7-M Architecture Reference Manual (DDI0403E)
  - `qemu-arm` 10.0.13 (`-cpu cortex-m4` and `-cpu cortex-m7`)
  - `llvm-mc` / `llvm-objdump` 15.0.7 (`-triple=thumbv7em-none-eabi`, `--mcpu=cortex-m4` & `--mcpu=cortex-m7`)
- **Audit harness (reproducible, pure Rust + Lean driver):** on the `audit/thumb2-isa` branch
  (commit `442dc1aa`), not on this branch; see [Reproducing the audit](#reproducing-the-audit).
  - Lean driver: `lean/tools/Armv7emAudit.lean` (`lake build armv7emaudit`)
  - Rust harness: `tools/thumb2-isa-audit/` (`cargo build --release`, run with `decode`, `diff`, or `all`)

## Status on `feat/thumb2-shared-isa`

The report below is unchanged from the audit branch and describes the audited commit
`692643b5`. Line numbers and "suggested fix" notes refer to that commit.

| ID | Status | Fix (commit) | Regression check |
|---|---|---|---|
| C1 | fixed | `a029be67`: `MOVS.W Rd, Rm` (T3) sets N and Z inside an IT block, in `exec` and in both symbolic steps | `TypedTests/Armv7emModelRegressions.lean` (`movs_w_in_it_sets_flags`); qemu differential test `crates/nocompiler-typed/tests/armv7em_semantics.rs` |
| C2 | fixed, fail-closed | `92fdaae9`: a write to SP of a value with bits [1:0] set has no step (`spWriteGuard`); the typed checker accepts an SP write only when its solver shows the value is a multiple of 4 (`Fn.spGuard`). The model does not mask, so code that relies on the processor clearing the bits is rejected | `c2_*` theorems in `Armv7emModelRegressions.lean` |
| C3 | fixed | `92fdaae9`: `B<c>` (T1, T3) anywhere in an IT block is refused (`itIllegal`, `access`) | `c3_*` |
| C4 | fixed | `92fdaae9`: `ThumbExpandImm` refuses `imm12<11:10> = 00`, `imm12<9:8> ≠ 00`, `imm12<7:0> = 0` | `c4_*` |
| C5 | fixed | `92fdaae9`: 16-bit `ADD (register)` with `Rd = PC` does not decode | `c5_*` |

Known limitations, not fixed (sound: each one either is unreachable or makes the model refuse
code the processor runs):

- N1: `condHolds 0xF` is `false` where `ConditionPassed()` is true. Unreachable from an
  `Entry` state: IT and `B<c>` refuse that condition.
- N2: APSR.GE is not modeled; `sadd16`/`ssub16`/`uadd16`/`usub16` do not record it.
  Unobservable while `SEL` and `MRS` are refused. GE must be added before either is.
- M1: `MOV PC, Rm` to an odd target has no step (the processor clears bit 0).
- M2: unaligned single loads and stores have no step (the processor allows them when
  `CCR.UNALIGN_TRP` is clear).
- M3: `SDIV`/`UDIV` by zero has no step (the processor returns 0 when `CCR.DIV_0_TRP` is clear).
- M4: the encodings listed under M4 below are not in the model and fail closed.

The full list of what the model leaves out is in [`docs/implementation/isa/armv7em.md`](../implementation/isa/armv7em.md).

---

## Executive Summary

An independent specification review, exhaustive 16-bit + stratified/randomized 32-bit decoder check against `llvm-objdump`, and differential execution audit against `qemu-arm` (`cortex-m4` and `cortex-m7`) identified **5 critical findings** where the Lean model accepts wrong semantics or `UNPREDICTABLE` encodings, plus **2 architectural notes** and **4 minor (fail-closed) rejections** of valid code.

| ID | Severity | Area | Summary | Confirmed By |
|---|---|---|---|---|
| **C1** | **CRITICAL** | IT blocks / flags | 32-bit `MOVS.W Rd, Rm` (T3) inside an IT block suppresses `N, Z` flag updates | Spec + QEMU M4 & M7 |
| **C2** | **CRITICAL** | Core register `SP` | Writes to `SP` (`r13`) do not clear bits `[1:0]` (RAZ/WI in ARMv7-M B1.4.1); affects 12 instruction forms | Spec + QEMU M4 & M7 |
| **C3** | **CRITICAL** | IT blocks / branches | `B<c>` (T1 16-bit) and `B<c>.W` (T3 32-bit) in the last slot of a false IT block are accepted instead of rejected (`UNPREDICTABLE`) | Spec + Lean runner |
| **C4** | **CRITICAL** | Decoder / `ThumbExpandImm_C` | `imm12 = 0x100, 0x200, 0x300` (`imm12[9:8] != 00 && imm8 == 0`) are accepted across all 13 modified-immediate instructions (`UNPREDICTABLE`) | Spec + Lean runner |
| **C5** | **CRITICAL** | Decoder / IT blocks | 16-bit `ADD (reg) T2` decodes `ADD PC, PC` (`0x44FF`) and omits `addReg` from `Instr.isBranch`, causing `UNPREDICTABLE` `ADD PC, PC` and non-last `ADD PC, Rm` to be accepted in false IT slots | Spec + Lean runner |
| N1 | Note (low) | `condHolds` | `condHolds 0xF` returns `false` instead of `true` (DDI0403E A7.3); unreachable from `Entry` | Spec |
| N2 | Note (scope) | DSP / `APSR.GE` | `SADD16`/`SSUB16`/`UADD16`/`USUB16` omit `APSR.GE[3:0]` updates; unobservable while `SEL`/`MRS` are rejected | Spec |
| M1–M4 | Minor (fail-closed) | Alignment, div0, `MOV PC`, unsupported ops | Model conservatively rejects valid unaligned single loads/stores, div-by-0, odd `MOV PC, Rm`, and unmodeled encodings | Spec + QEMU M4 & M7 |

### Quantitative Coverage Summary

1. **Decoder audit vs `llvm-objdump` (`cortex-m4` and `cortex-m7`):**
   - **16-bit exhaustive (`0x0000..=0xE7FF`, all 59,392 halfwords):** 56,644 accepted (`base`/`dsp`), 804 `sys`/`fp`, 1,944 `none` — **0 mismatches** in width, mnemonic, variant, or operands; **0 M4 vs M7 differences**.
   - **32-bit randomized + stratified (268,912 unique encodings across all 10 major families and 8 targeted narrow-bitmask families):** 72,424 accepted (`base`/`dsp`) covering **all 57 32-bit `Instr` constructors**, 43,058 `sys`/`fp`, 153,430 `none` — **0 mismatches** in width, mnemonic, variant, registers, writeback, or 32-bit `S` flag; **0 M4 vs M7 differences**.
   - Note: `llvm-objdump` itself disassembles several ARMv7-M `UNPREDICTABLE` encodings without error (e.g. `ThumbExpandImm` with `0x100`/`0x200`/`0x300` and `add pc, pc`), which is why C4 and C5 were caught by the DDI0403E spec audit rather than `llvm-objdump`.
2. **Differential execution vs `qemu-arm` (`-cpu cortex-m4` and `-cpu cortex-m7`):**
   - **1,041 tests** across arithmetic/logic (16/32-bit), all shift types and 0/1/31/32/33/64/255/256/257 edge amounts, carry/overflow boundaries, IT blocks (16-bit flag-suppressing, 32-bit flag-setting, all 14 conditions + AL, multi-slot chains, mid-block flag updates), `SSAT`/`USAT` + sticky `Q`, extend/bitfields/`CLZ`/`REV`/`RBIT`, multiply/divide (`SDIV` `INT32_MIN / -1`, negative truncation, div-by-0), all 6 DSP classes (`SMLAXY`, `SMULXY`, `SMUAD`/`X`, `SMLAD`/`X`, `QADD`/`QSUB`/`QDADD`/`QDSUB`, `SADD16`/`SSUB16`/`UADD16`/`USUB16`), loads/stores & addressing modes (pre/post/offset/reg-shifted/`LDRD`/`STRD`/unaligned), `LDM`/`STM`/`PUSH`/`POP` (including `PC` pop and base-in-list), PC reads & PC-relative loads at both 4-byte- and 2-byte-aligned PCs, branches, `SP` alignment writes, and 120 randomly generated multi-instruction mixed 16/32-bit programs.
   - **Result:** 1,020 passed with bit-exact agreement on all 15 registers, `PC`, `N/Z/C/V/Q` flags, and 512 bytes of RAM; **15 CRITICAL discrepancies** (1 from **C1**, 14 from **C2**); **6 MINOR discrepancies** (2 div-by-0, 3 unaligned single mem, 1 odd `MOV PC, Rm`); **0 HARNESS errors**; **0 Cortex-M4 vs Cortex-M7 differences**.
3. **Profile gating & spec `UNPREDICTABLE` checks:**
   - `Profile.base` rejects all 6/6 DSP classes; `Profile.withDsp` accepts all 6/6.
   - 6/6 FP and system encodings (`VADD.F32`, `SVC`, `DMB`, `MRS`, `LDREX`, `TBB`) fail closed under both profiles.
   - 7/7 `UNPREDICTABLE` reproducers (C3, C4, C5) were confirmed wrongly accepted by the Lean model.

---

## Critical Findings (Model Accepts Wrong Semantics or `UNPREDICTABLE` Encodings)

### C1 — `MOVS.W Rd, Rm` (Encoding T3) suppresses flag updates inside an IT block

- **Classification:** Critical (model accepts wrong architectural semantics)
- **Model location:**
  - `lean/isa/armv7em/NoCompiler/Armv7em/Isa.lean:114` (`Instr.movReg` has no `suppressInIT : Bool` parameter)
  - `lean/isa/armv7em/NoCompiler/Armv7em/Isa.lean:610` (`decodeDpShifted` emits `.movReg rd rm s 4`)
  - `lean/NoCompiler/Armv7em/Machine.lean:479`:
    ```lean
    let s2 := if sf && !inIT then s1.setNZC v.msb (v == 0#32) s.flagC else s1
    ```
- **ARMv7-M ARM (DDI0403E) reference — Section A7.7.76 `MOV (register)`, Encoding T3:**
  ```
  // Encoding T3 (32-bit): 11101 01 0010 S 1111 (0) 000 Rd 00 00 Rm
  d = UInt(Rd); m = UInt(Rm); setflags = (S == '1');
  if d == 15 || m == 15 || (setflags && (d == 13 || m == 13)) then UNPREDICTABLE;

  // Operation:
  if ConditionPassed() then
      result = R[m];
      R[d] = result;
      if setflags then
          APSR.N = result<31>;
          APSR.Z = IsZeroBit(result);
          // APSR.C unchanged; APSR.V unchanged
  ```
  Unlike 16-bit data-processing encodings (where `setflags = !InITBlock()`), 32-bit `MOVS.W Rd, Rm` has `setflags = (S == '1')` unconditionally and **must** update `N` and `Z` when executed inside an IT block. (16-bit `MOVS` T2 is already rejected in IT blocks by `itIllegal` at `Machine.lean:436`.)
- **Minimal Reproducer (`it_blocks/it_32_movs_w_true`):**
  - Assembly: `it eq; movseq.w r0, r2`
  - Bytes: `08 bf 5f ea 02 00`
  - Initial state: `pc = 0x00012000`, `r0 = 0x12345678`, `r2 = 0x00000005`, `APSR = 0x40000000` (`N=0, Z=1, C=0, V=0, Q=0`), `ITSTATE = 0x00`
  - QEMU (`cortex-m4` & `cortex-m7`): `pc = 0x00012006`, `r0 = 0x00000005`, `APSR = 0x00000000` (`Z=0`)
  - Lean model: `pc = 0x00012006`, `r0 = 0x00000005`, `APSR = 0x40000000` (`Z=1`)
- **Suggested fix:** Remove `&& !inIT` on `Machine.lean:479` (since 16-bit `movReg _ _ true 2` is already rejected in IT blocks by `itIllegal`, `if sf` is exact for both T2 and T3), or add `suppressInIT : Bool` to `Instr.movReg` set to `false` for T3.

---

### C2 — Writes to `SP` (`r13`) fail to clear bits `[1:0]` (RAZ/WI invariant)

- **Classification:** Critical (model accepts wrong architectural semantics)
- **Model location:** `lean/NoCompiler/Armv7em/Machine.lean:171-172`:
  ```lean
  def setReg (s : State) (r : Reg4) (v : Word32) : State :=
    if r = Reg4.pc then s else { s with regs := fun x => if x = r then v else s.regs x }
  ```
- **ARMv7-M ARM (DDI0403E) reference — Section B1.4.1 "The ARM core registers" & `R[]` write semantics:**
  > "Bit[1:0] of SP are always 0b00. Writes to bit[1:0] of SP are ignored."
  ```
  // Writing SP (R[13]):
  SP = value<31:2> : '00';
  ```
  In flag-setting SP arithmetic (e.g., `ADDS.W SP, SP, #imm` A7.7.5 T3 and `SUBS.W SP, SP, #imm` A7.7.175 T2), the pseudocode computes `(result, carry, overflow) = AddWithCarry(...)`, sets `APSR.N/Z/C/V` from the unmasked `result`, and writes `result` to `SP` (which clears bits `[1:0]`).
- **Minimal Reproducers (all 14 cases confirmed on both `cortex-m4` and `cortex-m7`):**

  | Test case | Assembly | Bytes | Initial `SP` / `r0` | QEMU M4 & M7 `SP` (APSR) | Lean `SP` (APSR) |
  |---|---|---|---|---|---|
  | `mov_sp_unaligned` | `mov sp, r0` | `85 46` | `r0 = 0x00024803` | `0x00024800` (`0`) | `0x00024803` (`0`) |
  | `add_sp_r0_unaligned` | `add sp, r0` | `85 44` | `sp=0x24800, r0=0x24803` | `0x00049000` (`0`) | `0x00049003` (`0`) |
  | `add_w_sp_imm1` | `add.w sp, sp, #1` | `0d f1 01 0d` | `sp = 0x00024800` | `0x00024800` (`0`) | `0x00024801` (`0`) |
  | `adds_w_sp_imm1` | `adds.w sp, sp, #1` | `1d f1 01 0d` | `sp = 0x00024800` | `0x00024800` (`0`) | `0x00024801` (`0`) |
  | `sub_w_sp_imm1` | `sub.w sp, sp, #1` | `ad f1 01 0d` | `sp = 0x00024800` | `0x000247fc` (`0`) | `0x000247ff` (`0`) |
  | `subs_w_sp_imm1` | `subs.w sp, sp, #1` | `bd f1 01 0d` | `sp = 0x00024800` | `0x000247fc` (`C=1`) | `0x000247ff` (`C=1`) |
  | `addw_sp_imm3` | `addw sp, sp, #3` | `0d f2 03 0d` | `sp = 0x00024800` | `0x00024800` (`0`) | `0x00024803` (`0`) |
  | `subw_sp_imm3` | `subw sp, sp, #3` | `ad f2 03 0d` | `sp = 0x00024800` | `0x000247fc` (`0`) | `0x000247fd` (`0`) |
  | `ldr_w_sp_unaligned` | `ldr.w sp, [r6, #0x84]` | `d6 f8 84 d0` | `[r6+0x84] = 0x24803` | `0x00024800` (`0`) | `0x00024803` (`0`) |
  | `ldr_lit_sp_unaligned` | `ldr.w sp, 1f` | `df f8 04 d0 ...` | `[1f] = 0x00024803` | `0x00024800` (`0`) | `0x00024803` (`0`) |
  | `ldr_w_post_sp_unaligned_wb` | `ldr r0, [sp], #1` | `5d f8 01 0b` | `sp = 0x00024800` | `0x00024800` (`0`) | `0x00024801` (`0`) |
  | `str_w_post_sp_unaligned_wb` | `str r0, [sp], #1` | `4d f8 01 0b` | `sp = 0x00024800` | `0x00024800` (`0`) | `0x00024801` (`0`) |
  | `subs_w_sp4_imm3_flags` | `subs.w sp, sp, #3` | `bd f1 03 0d` | `sp = 0x00000004` | `0x00000000` (`Z=0, C=1`) | `0x00000001` (`Z=0, C=1`) |
  | `adds_w_sp0_imm1_flags` | `adds.w sp, sp, #1` | `1d f1 01 0d` | `sp = 0x00000000` | `0x00000000` (`Z=0`) | `0x00000001` (`Z=0`) |

- **Suggested fix:** In `State.setReg`, mask `v` with `0xFFFFFFFC#32` when `r = Reg4.sp` (preserving unmasked `res` for flag computation in `addImm`/`subImm`, which already compute flags from `res` rather than re-reading `sp`).

---

### C3 — Conditional branch `B<c>` (T1 & T3) in the last slot of a false IT block is wrongly accepted

- **Classification:** Critical (model accepts `UNPREDICTABLE` execution semantics, violating fail-closed invariant)
- **Model location:**
  - `lean/NoCompiler/Armv7em/Machine.lean:373-376` (`access`)
  - `lean/NoCompiler/Armv7em/Machine.lean:431-437` (`itIllegal`)
  - `lean/NoCompiler/Armv7em/Machine.lean:449-451` and `802-803` (`exec`)
- **Root cause:** `itIllegal` only forbids `bCond` when `!s.lastInITBlock` (via `i.isBranch`). When `bCond` is in the last IT slot (`s.lastInITBlock = true`) and the IT condition is **false**, `exec` returns `some ((s.setPc nextPc).advanceIT)` at line 451 before ever reaching the `if inIT then none` check at line 803. `access` similarly returns `.pure` at line 376.
- **ARMv7-M ARM (DDI0403E) reference — Section A7.7.12 `B`, Encodings T1 & T3:**
  ```
  // Encoding T1 (16-bit B<c>) and Encoding T3 (32-bit B<c>.W):
  if InITBlock() then UNPREDICTABLE;
  ```
  Conditional branches inside an IT block are unconditionally `UNPREDICTABLE`, including in the last slot and regardless of whether the IT condition holds.
- **Minimal Reproducers:**
  1. **16-bit T1 (`IT_false_then_Bcond16`):**
     - Bytes: `08 bf 00 d1` (`it eq; bne.n +0`)
     - Initial state: `pc = 0x00012000`, `APSR = 0x00000000` (`Z = 0`, so `EQ` is false)
     - Lean model: `OK` (2 steps, `pc = 0x00012004`, `itState = 0x00`)
     - Required by DDI0403E (and fail-closed model contract): reject (`none`)
  2. **32-bit T3 (`IT_false_then_Bcond32`):**
     - Bytes: `08 bf 40 f0 00 80` (`it eq; bne.w +0`)
     - Initial state: `pc = 0x00012000`, `APSR = 0x00000000` (`Z = 0`)
     - Lean model: `OK` (2 steps, `pc = 0x00012006`, `itState = 0x00`)
     - Required by DDI0403E: reject (`none`)
- **Suggested fix:** Add `| .bCond .. => s.inITBlock` to `itIllegal` (`Machine.lean:431`) and add `.bCond ..` to the `.none` arm in `access` (`Machine.lean:375`).

---

### C4 — `ThumbExpandImm_C` accepts `UNPREDICTABLE` modified-immediate encodings (`imm12 = 0x100, 0x200, 0x300`)

- **Classification:** Critical (model accepts `UNPREDICTABLE` encodings across 13 instructions)
- **Model location:** `lean/isa/armv7em/NoCompiler/Armv7em/Isa.lean:316-327` (`thumbExpandImmC`) and `638-673` (`decodeDpModImm`).
- **Root cause:** When `imm12[11:10] == 00` and `imm12[9:8] ∈ {01, 10, 11}`, `thumbExpandImmC` omits the `imm8 == 0` guard and returns `(0#32, none)`. Every instruction decoded by `decodeDpModImm` (`AND`, `TST`, `BIC`, `ORR`, `MOV`, `ORN`, `MVN`, `EOR`, `ADD`, `CMN`, `SUB`, `CMP`, `RSB`) therefore accepts these three `UNPREDICTABLE` encodings.
- **ARMv7-M ARM (DDI0403E) reference — Section A5.3.2 `ThumbExpandImm_C`:**
  ```
  if imm12<11:10> == '00' then
      case imm12<9:8> of
          when '00'
              imm32 = ZeroExtend(imm12<7:0>, 32);
          when '01'
              if imm12<7:0> == '00000000' then UNPREDICTABLE;
              imm32 = '00000000' : imm12<7:0> : '00000000' : imm12<7:0>;
          when '10'
              if imm12<7:0> == '00000000' then UNPREDICTABLE;
              imm32 = imm12<7:0> : '00000000' : imm12<7:0> : '00000000';
          when '11'
              if imm12<7:0> == '00000000' then UNPREDICTABLE;
              imm32 = imm12<7:0> : imm12<7:0> : imm12<7:0> : imm12<7:0>;
  ```
- **Minimal Reproducers:**
  - `4f f0 00 10` (`mov.w r0, #0`, `imm12 = 0x100`) -> Lean decodes `movImm 0 0#32 false false none 4` and steps (`OK`)
  - `5f f0 00 20` (`movs.w r0, #0`, `imm12 = 0x200`) -> Lean decodes `movImm 0 0#32 true false none 4` and steps (`OK`)
  - `11 f1 00 30` (`adds.w r0, r1, #0`, `imm12 = 0x300`) -> Lean decodes `addImm 0 1 0#32 true false 4` and steps (`OK`)
  - (Note: QEMU and `llvm-objdump` also evaluate these as `0`, which is one permissible hardware behavior for `UNPREDICTABLE`, but DDI0403E forbids relying on it and `Isa.lean:585` explicitly requires `UNPREDICTABLE` encodings to decode to `none`.)
- **Suggested fix:** Change `thumbExpandImmC` to return `Option (Word32 × Option Bool)` and return `none` when `top2 == 0 && op != 0 && imm8 == 0`.

---

### C5 — 16-bit `ADD (register) T2` accepts `UNPREDICTABLE` `ADD PC, PC` and non-last `ADD PC, Rm` in false IT slots

- **Classification:** Critical (model accepts `UNPREDICTABLE` encodings in false IT slots)
- **Model location:**
  - `lean/isa/armv7em/NoCompiler/Armv7em/Isa.lean:216-221` (`Instr.isBranch` omits `.addReg`)
  - `lean/isa/armv7em/NoCompiler/Armv7em/Isa.lean:423-426` (`decodeNarrow16` accepts `dn = 15, rm = 15`)
  - `lean/NoCompiler/Armv7em/Machine.lean:431-451` (`itIllegal` / IT skip branch runs before line 523 `if rd == Reg4.pc then none`)
- **ARMv7-M ARM (DDI0403E) reference — Section A7.7.4 `ADD (register)`, Encoding T2:**
  ```
  d = UInt(DN:Rdn); n = d; m = UInt(Rm); setflags = FALSE;
  if d == 15 && m == 15 then UNPREDICTABLE;
  if d == 15 && InITBlock() && !LastInITBlock() then UNPREDICTABLE;
  ```
- **Minimal Reproducers:**
  1. `IT_false_then_ADD_PC_PC`:
     - Bytes: `08 bf ff 44` (`it eq; add pc, pc`)
     - Initial state: `pc = 0x00012000`, `APSR = 0x00000000` (`Z = 0`)
     - Lean model: `OK` (2 steps, `pc = 0x00012004`)
  2. `ITT_false_then_ADD_PC_Rm_nonlast`:
     - Bytes: `04 bf 87 44 00 bf` (`itt eq; add pc, r0; nop`)
     - Initial state: `pc = 0x00012000`, `APSR = 0x00000000` (`Z = 0`)
     - Lean model: `OK` (3 steps, `pc = 0x00012006`)
- **Suggested fix:** Reject `dn == 15 && rm == 15` (or `dn == 15` altogether if `ADD PC, Rm` remains unsupported) directly in `decodeNarrow16` at `Isa.lean:426`, and include `.addReg rd _ _ _ _ _ _ _ => rd.val == 15` in `Instr.isBranch` if `ADD PC, Rm` is ever supported.

---

## Architectural Notes (Non-Critical / Scope Boundaries)

### N1 — `condHolds 0xF` returns `false` instead of `true`
- **Location:** `lean/NoCompiler/Armv7em/Machine.lean:234`.
- **Detail:** DDI0403E Section A7.3 (`ConditionPassed()`) specifies `if cond<3:1> == '111' then result = TRUE`, so both `0xE` and `0xF` hold unconditionally. `condHolds` returns `false` for `0xF`. This is unreachable from `Entry` (`itState = 0#8`) because `IT` rejects `firstCond == 0xF` and `firstCond == 0xE && popcount mask != 1` (`Isa.lean:552`), and `B<c>` rejects `0xE`/`0xF`. Still worth aligning `| 0xE | 0xF => true`.

### N2 — `APSR.GE[3:0]` is omitted from `State` for parallel DSP ops
- **Location:** `lean/NoCompiler/Armv7em/Machine.lean:154-164, 881-891`.
- **Detail:** `SADD16`, `SSUB16`, `UADD16`, and `USUB16` update `APSR.GE[3:0]` (DDI0403E A7.7.120, A7.7.155, A7.7.192, A7.7.209). Because `SEL` and `MRS` are rejected by the model and AAPCS32 treats APSR as caller-saved (`Spec.lean:9`), this is not currently observable. However, `GE` must be added to `State` and updated in `padd16` before `SEL` or `MRS APSR` can ever be enabled.

---

## Minor Findings (Model Conservatively Rejects Valid ARMv7E-M Code — Fail-Closed)

All items below fail closed (`none`) and do **not** compromise soundness of accepted proofs:

1. **M1 — `MOV PC, Rm` (16-bit T1) rejects odd targets (`Machine.lean:475`):**
   - DDI0403E A7.7.76 T1 uses `ALUWritePC` -> `BranchWritePC`, which clears bit 0 (`BranchTo(result<31:1>:'0')`).
   - Reproducer: `87 46` (`mov pc, r0`) with `r0 = 0x00012041`: QEMU M4 & M7 jump to `0x00012040`; Lean returns `none`.
2. **M2 — Unaligned single loads/stores rejected (`Machine.lean:704, 716, 726`):**
   - Intentional design choice matching `CCR.UNALIGN_TRP = 1` (`Machine.lean:22-24`). Under default `CCR.UNALIGN_TRP = 0` (and QEMU user-mode), `ldr.w r0, [r6, #1]` (`d6 f8 01 00`), `ldrh.w r0, [r6, #1]` (`b6 f8 01 00`), and `str.w r0, [r6, #2]` (`c6 f8 02 00`) succeed; Lean rejects them. Sound for both `UNALIGN_TRP` settings.
3. **M3 — `SDIV`/`UDIV` by zero rejected (`Machine.lean:696`):**
   - Intentional design choice (`Machine.lean:25-26`). Under default `CCR.DIV_0_TRP = 0` (and QEMU user-mode), `sdiv r0, r1, r2` (`91 fb f2 f0`) and `udiv r0, r1, r2` (`b1 fb f2 f0`) with `r2 = 0` return `r0 = 0`; Lean rejects them. Sound for both `CCR.DIV_0_TRP = 0` and `1`.
4. **M4 — Other valid ARMv7E-M encodings rejected (scope omissions):**
   - `ADD PC, Rm` (`m != 15`, 16-bit T2), `MOV.W SP, Rm` (T3 `S=0`), `ADD.W`/`SUB.W Rd, SP, Rm{, shift}`, `LDRD`/`STRD` with `Rn = SP` writeback (`Isa.lean:825`), `LDRD (literal)`, general `LDMDB`/`STMDB`, `ADC`/`SBC (immediate)`, `TEQ`, `RRX`, `SSAT16`/`USAT16`, `PKHBT`/`PKHTB`, `SXTAB`/`SXTAH`/`UXTAB`/`UXTAH`, `SEL`, `QADD16`/`QSUB16`/other parallel DSP instructions, unallocated 16-bit hints (`0xBF50..0xBFF0`), all FPU (`.fp`) and system/barrier/exclusive (`.system`) instructions. All fail closed (`none`).

---

## Cortex-M4 vs Cortex-M7 Profile Assessment

- Both Cortex-M4 and Cortex-M7 implement the **ARMv7E-M** architecture, where the DSP extension is mandatory (unlike ARMv7-M Cortex-M3).
- Across all **1,041** differential execution tests and **129,068** accepted decoder encodings tested against both `-cpu cortex-m4` and `-cpu cortex-m7`, **zero differences** were observed between Cortex-M4 and Cortex-M7.
- Architectural differences between M4 and M7 lie outside the accepted subset: FPU (`FPv4-SP` on M4F vs `FPv5-SP/DP` on M7, both rejected via `.fp`) and non-ISA memory/microarchitectural features (caches, TCM, dual-issue pipeline).
- `Profile.base` vs `Profile.withDsp` gating was verified: all 6 DSP classes (`smlaxy`, `smulxy`, `smuad`, `smlad`, `qaddsub`, `padd16`) fail closed under `Profile.base` and execute identically to M4/M7 under `Profile.withDsp`.

---

## Reproducing the Audit

The harness is not on this branch: it is measurement tooling that CI does not run. It lives on
the `audit/thumb2-isa` branch, commit
[`442dc1aa`](https://github.com/h5i-dev/NoCompiler/commit/442dc1aa96b88833197863b90e1e5f7be6593f8f)
(`lean/tools/Armv7emAudit.lean`, the `armv7emaudit` target in `lean/lakefile.toml`, and
`tools/thumb2-isa-audit/`). To rerun it against the current model, check that commit's
`lean/tools/Armv7emAudit.lean`, `lean/lakefile.toml` entry and `tools/thumb2-isa-audit/` out
onto this branch, then:

```bash
# 1. Build the Lean audit runner (with 8 GiB memory cap):
cd lean && nc-lean -t 300 -- lake build armv7emaudit

# 2. Build the standalone Rust audit harness:
cd ../tools/thumb2-isa-audit && cargo build --release

# 3. Run the complete audit (16/32-bit decoder check + QEMU M4/M7 diff + profile/spec checks):
cd ../.. && ./tools/thumb2-isa-audit/target/release/thumb2-isa-audit all
```

On a fixed model, the C1–C5 reproducers are expected to show up as agreements (C1) or as
"Lean refuses" (C2–C5), and M1–M3 as before.

The routine check is the qemu differential test
`crates/nocompiler-typed/tests/armv7em_semantics.rs` (see `docs/implementation/isa/armv7em.md`). It skips,
with a message, when clang, ld.lld, lake or a qemu-arm ≥ 8 is missing; a CI job that fails
instead of skipping is a follow-up.
