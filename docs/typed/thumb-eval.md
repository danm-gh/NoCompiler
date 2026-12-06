# ARMv7E-M (Thumb-2) Real-Code Evaluation: CMSIS-DSP and CMSIS-NN Kernels

This report records an end-to-end evaluation of the `nocompiler` CLI (`nocompiler safe check` and `nocompiler equiv prove`) on 16 freestanding ARMv7E-M (Cortex-M4 / Cortex-M7) kernels modeled on upstream ARM CMSIS-DSP (`BasicMathFunctions`, `SupportFunctions`, `StatisticsFunctions`) and CMSIS-NN (`ActivationFunctions`). Every verdict, timing, axiom set, and failure cause below comes from running the release CLI directly on linked `ET_EXEC` ELF32 binaries built from [cmsis_kernels.c](../../fixtures/armv7em/cmsis/cmsis_kernels.c).

## 1. Environment and Reproducible Commands

- **Toolchain**: `clang` 15.0.7 (`--target=thumbv7em-none-eabi -mthumb -mfloat-abi=soft -ffreestanding -fno-builtin -nostdlib`) + `ld.lld` (`-Wl,-T,link.ld -Wl,--build-id=none`).
- **Build targets**: Cortex-M4 (`-mcpu=cortex-m4`) and Cortex-M7 (`-mcpu=cortex-m7`) across `-O1`, `-O2`, and `-Os`.
- **Lean / CLI**: Lean 4.35.0 via `nc-lean` (8 GiB memory cap, single Lean job at a time); release `nocompiler` binary built from `origin/main` (`8f4a008e`, including `thumb/cli` #153), plus the fixes on `thumb/eval-fixes` (F1, F2, and the Lean thread count below).
- **Lean memory and threads**: `nocompiler equiv prove` runs each Lean job in a `systemd-run` scope capped at `--mem` (`REL_MEM`, default **4G**). Lean is passed `-j N`: `N` is `LEAN_NUM_THREADS` when set, else 2 under a memory cap. `arm_dot_prod_q15_64` needs `--mem 8G` in kernel mode (§4, F2).

Reproduce the ELF32 binaries:

```sh
fixtures/armv7em/cmsis/build.sh /tmp/nc-thumb-eval
```

Reproduce an equivalence proof (kernel mode):

```sh
nocompiler equiv prove \
  /tmp/nc-thumb-eval/cmsis-cortex-m4-O2.elf:arm_copy_q31 \
  /tmp/nc-thumb-eval/cmsis-cortex-m7-O2.elf:arm_copy_q31 \
  --infer lean --outs "" --zone 0 --prove --kernel --timeout 60
```

Reproduce typed memory-safety checks and kernel proofs (`Fn.check_sound`):

```sh
nocompiler safe check fixtures/armv7em/cmsis/cmsis_base_m4.lean \
  --target thumb --image /tmp/nc-thumb-eval/cmsis-cortex-m4-O2.elf \
  --prove --export-lean /tmp/nc-thumb-eval/export_base.lean --ledger /tmp/nc-thumb-eval/ledger_base.json

nocompiler safe check fixtures/armv7em/cmsis/cmsis_dsp_m4.lean \
  --target thumb --image /tmp/nc-thumb-eval/cmsis-cortex-m4-O2.elf \
  --prove --export-lean /tmp/nc-thumb-eval/export_dsp.lean --ledger /tmp/nc-thumb-eval/ledger_dsp.json
```

## 2. Equivalence Evaluation (`nocompiler equiv prove --infer lean --prove --kernel`)

Two suites were run across all 16 kernels (32 pairs total):
- **Suite A (Cross-CPU)**: `cmsis-cortex-m4-O2.elf` vs `cmsis-cortex-m7-O2.elf` (11/16 kernels differ in machine code bytes due to Cortex-M4/M7 loop-alignment `nop` padding and instruction scheduling).
- **Suite B (Cross-Opt)**: `cmsis-cortex-m4-Os.elf` vs `cmsis-cortex-m4-O2.elf` (14/16 kernels differ in machine code bytes due to post-indexed vs pre-indexed addressing, `cbz` vs `cmp; it eq; bxeq`, and induction-variable direction).

Every `proved` verdict below used kernel mode (`decide +kernel`) and depended strictly on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

### Suite A: Cortex-M4 (`-O2`) vs Cortex-M7 (`-O2`) — **13 / 16 kernel-proved via CLI**

| Kernel | Family | Bytes differ? | Profile | Outs / Zone | Status | Infer (s) | Kernel (s) | Wall (s) | Notes / Failure Cause |
| --- | --- | --- | --- | --- | --- | ---: | ---: | ---: | --- |
| `arm_copy_q31` | CMSIS-DSP | **yes** | `armv7-m` | `""` / 0 | **proved** | 0.8 | 1.6 | 2.48 | M4 alignment `nop` + schedule diff |
| `arm_fill_q31` | CMSIS-DSP | **yes** | `armv7-m` | `""` / 0 | **proved** | 0.7 | 1.6 | 2.32 | M4 alignment `nop` diff |
| `arm_offset_q31_wrap` | CMSIS-DSP | **yes** | `armv7-m` | `""` / 0 | **proved** | 0.9 | 1.8 | 2.69 | M4 alignment `nop` + schedule diff |
| `arm_add_q31` | CMSIS-DSP | **yes** | `armv7e-m+dsp` | `""` / 8 | unknown | 3.3 | — | 3.32 | **F1b / F3**: entry `popeq` fixed; loop-exit `pop {r7, pc}` after `str` needs 32-bit masked stack-vs-dst disjointness |
| `arm_sub_q31` | CMSIS-DSP | **yes** | `armv7e-m+dsp` | `""` / 8 | unknown | 1.0 | — | 0.97 | **F1b / F3**: entry `popeq` fixed; loop-exit `pop {r7, pc}` after `str` needs 32-bit masked stack-vs-dst disjointness |
| `arm_negate_q31` | CMSIS-DSP | no | `armv7-m` | `""` / 0 | **proved** | 1.5 | 2.3 | 3.89 | Saturating `INT32_MIN` clamp (`it eq; mvneq`) |
| `arm_abs_q31` | CMSIS-DSP | no | `armv7-m` | `""` / 0 | **proved** | 1.9 | 5.0 | 6.95 | Two IT blocks (`it eq; mvneq`, `it gt; movgt`) |
| `arm_dot_prod_q15_32` | CMSIS-DSP | **yes** | `armv7e-m+dsp` | `r0` / 8 | **proved** | 1.6 | 9.4 | 10.97 | `push {r7, lr}` + `ldrsh` + `smlabb` + `pop {r7, pc}`; M4/M7 diff (fixed by F1) |
| `arm_relu_q7` | CMSIS-NN | **yes** | `armv7-m` | `""` / 0 | **proved** | 2.0 | 2.7 | 4.69 | `ldrsb.w` + `it le; strble`; M4/M7 diff |
| `arm_relu_q15` | CMSIS-NN | **yes** | `armv7-m` | `""` / 0 | **proved** | 0.9 | 2.3 | 3.24 | `ldrsh.w` + `it le; strhle`; M4/M7 diff |
| `arm_q7_to_q15` | CMSIS-DSP/NN | no | `armv7-m` | `""` / 0 | **proved** | 0.9 | 2.4 | 3.29 | `ldrb`, `lsl.w #8`, `strh` widening |
| `arm_max_q31_val` | CMSIS-DSP | **yes** | `armv7-m` | `r0` / 0 | **proved** | 1.0 | 4.1 | 5.14 | Signed max (`it gt; movgt`); M4/M7 schedule diff |
| `cmsis_qadd` | CMSIS-DSP | no | `armv7e-m+dsp` | `r0` / 0 | **proved** | 0.8 | 1.5 | 2.30 | Scalar `qadd` intrinsic |
| `cmsis_smlabb` | CMSIS-DSP | no | `armv7e-m+dsp` | `r0` / 0 | **proved** | 0.8 | 1.4 | 2.24 | Scalar `smlabb` intrinsic |
| `arm_copy_q31_unroll4` | CMSIS-DSP | **yes** | `armv7-m` | `""` / 16 | resource-limit | 60.0 | — | 60.03 | **F4**: 60s timeout on 106-instr 16x-unrolled multi-loop CFG |
| `arm_dot_prod_q15_64` | CMSIS-DSP | no | `armv7e-m+dsp` | `r0,r1` / 16 | **proved** (`--mem 8G`) | 4.5 | 52.5 | 57.0 | **F2 fixed**: `smlalbb` accepted; 24 stack-slot Farkas `decide +kernel` proofs need ~4.7 GiB, so the default 4G scope is OOM-killed (`resource-limit`) even on one thread; under `--mem 8G` with Lean's default threads (all cores) they also exceeded 8 GiB before the `-j` fix |

### Suite B: Cortex-M4 (`-Os`) vs Cortex-M4 (`-O2`) — **4 / 16 proved**

| Kernel | Bytes differ? | Profile | Status | Infer (s) | Kernel (s) | Wall (s) | Notes / Failure Cause |
| --- | --- | --- | --- | ---: | ---: | ---: | --- |
| `arm_copy_q31` | **yes** | `armv7-m` | unknown | 1.6 | — | 1.64 | **F3**: post-index (`-Os`) vs pre-index (`-O2`), pointer offset `-4` |
| `arm_fill_q31` | **yes** | `armv7-m` | unknown | 0.9 | — | 0.93 | **F3**: post-index (`-Os`) vs pre-index (`-O2`), pointer offset `-4` |
| `arm_offset_q31_wrap` | **yes** | `armv7-m` | unknown | 1.7 | — | 1.69 | **F3**: post-index vs pre-index, pointer offset `-4` |
| `arm_add_q31` | **yes** | `armv7e-m+dsp` | unknown | 1.0 | — | 0.98 | **F1** + **F3** |
| `arm_sub_q31` | **yes** | `armv7e-m+dsp` | unknown | 0.9 | — | 0.90 | **F1** + **F3** |
| `arm_negate_q31` | **yes** | `armv7-m` | unknown | 7.2 | — | 7.20 | **F3**: post-index vs pre-index, pointer offset `-4` |
| `arm_abs_q31` | **yes** | `armv7-m` | unknown | 15.6 | — | 15.65 | **F3**: post-index vs pre-index, pointer offset `-4` |
| `arm_dot_prod_q15_32` | **yes** | `armv7e-m+dsp` | unknown | 0.9 | — | 0.87 | **F1** + **F3** |
| `arm_relu_q7` | **yes** | `armv7-m` | **proved** | 0.9 | 2.2 | 3.14 | `cbz` (`-Os`) vs `cmp; it eq; bxeq` (`-O2`); unshifted ptr |
| `arm_relu_q15` | **yes** | `armv7-m` | **proved** | 0.9 | 2.2 | 3.17 | `cbz` (`-Os`) vs `cmp; it eq; bxeq` (`-O2`); unshifted ptr |
| `arm_q7_to_q15` | **yes** | `armv7-m` | unknown | 1.6 | — | 1.65 | **F3**: post-index (`-Os`) vs pre-index (`-O2`), offsets `-1`/`-2` |
| `arm_max_q31_val` | **yes** | `armv7-m` | unknown | 13.8 | — | 13.82 | **F3**: countdown `r1 = n - 1` (`-Os`) vs negated countup `r1 = -n` (`-O2`) |
| `cmsis_qadd` | no | `armv7e-m+dsp` | **proved** | 1.1 | 2.3 | 3.43 | Identical scalar `qadd` |
| `cmsis_smlabb` | no | `armv7e-m+dsp` | **proved** | 1.0 | 1.3 | 2.35 | Identical scalar `smlabb` |
| `arm_copy_q31_unroll4` | **yes** | `armv7-m` | unknown | 1.0 | — | 0.99 | **F1** + **F4** |
| `arm_dot_prod_q15_64` | **yes** | `armv7e-m+dsp` | unknown | 16.2 | — | 16.22 | **F2 fixed** (`smlalbb` executes on both sides); residual **F3** (post-index `v33` vs pre-index `v67 + 2`) |

## 3. Typed Memory-Safety Evaluation (`nocompiler safe check --target thumb`)

Six CMSIS-DSP / CMSIS-NN kernels from `cmsis-cortex-m4-O2.elf` were specified as Lean `Armv7em.Fn` records ([cmsis_base_m4.lean](../../fixtures/armv7em/cmsis/cmsis_base_m4.lean), [cmsis_dsp_m4.lean](../../fixtures/armv7em/cmsis/cmsis_dsp_m4.lean)) and checked through `nocompiler safe check --target thumb --image /tmp/nc-thumb-eval/cmsis-cortex-m4-O2.elf`:

| Spec File | Profile | Functions | Check-only (`#eval`) | `--prove` (`decide +kernel`) | Evidence Kind | Axioms |
| --- | --- | --- | ---: | ---: | --- | --- |
| `cmsis_base_m4.lean` | `Profile.base` | `arm_copy_q31`, `arm_fill_q31`, `arm_relu_q7`, `arm_q7_to_q15` | **0.95 s** (4/4 accepted) | **336.33 s** (4/4 proved) | `total` (`Fn.check_sound`) | `propext`, `Classical.choice`, `Quot.sound` |
| `cmsis_dsp_m4.lean` | `Profile.withDsp` | `cmsis_qadd`, `cmsis_smlabb` | < 1 s (2/2 accepted) | **3.16 s** (2/2 proved) | `total` (`Fn.check_sound`) | `propext`, `Classical.choice`, `Quot.sound` |

Negative checks confirmed rejection (exit code 1):
- Running `cmsis_dsp_m4.lean` under `Profile.base`: both `cmsis_qadd` and `cmsis_smlabb` rejected (`Armv7em.Fn.check returned false`).
- Shrinking `arm_copy_q31` / `arm_fill_q31` destination borrow by 4 bytes (`4*n - 4`): both rejected while unaffected `arm_relu_q7` and `arm_q7_to_q15` remained accepted.

**Performance observation**: Check-only evaluation (`#eval`) checks all 4 loop kernels in under 1 second, while `--prove` (`decide +kernel`) takes ~84 seconds per loop kernel because the exported module embeds the entire `.text` halfword array of the ELF (342 halfwords) and reduces `Armv7em.Fn.check` (including Presburger queries and halfword decoding) inside Lean's kernel. Slicing the exported `Code` array to each function's `[entry, entry + byteSize)` range would significantly cut kernel-proof wall time.

## 4. Failure Taxonomy and Concrete Gaps

Every rejected equivalence pair in §2 reduces to four concrete, isolated causes:

1. **F1 — Stack-saved link register returns (`push {..., lr}` / `pop {..., pc}`) in `Armv7em.Rel.Exec` (`bxRes`, `flowJump`) and `Armv7em.Rel.Infer` (`slotsOf`)** — **Fixed on `thumb/eval-fixes` (residual F1b depends on F3)**
   - Fixed: `Armv7em.Rel.isEntryLink32` / `isEntryRetPc32` now recognize 32-bit masked entry `lr` (`var 14 & 0xFFFFFFFF`) and cleared return PC (`(var 14 & 0xFFFFFFFF) & 0xFFFFFFFE`) in both `bxRes` and `flowJump`, and `Armv7em.Rel.Infer.slotsOf` strips outer `& 0xFFFFFFFF` masks when collecting stack slots at loop cuts.
   - Impact: **`arm_dot_prod_q15_32` (M4-O2 vs M7-O2, `push {r7, lr}` + `smlabb` + `pop {r7, pc}`) now proves in kernel mode (10.97 s, standard axioms only)**, and entry `popeq {r7, pc}` succeeds on `arm_add_q31` and `arm_sub_q31`.
   - Residual (**F1b** on `arm_add_q31` and `arm_sub_q31`): When a loop both spills `lr` on the stack AND performs a memory store (`str r2, [lr, #4]!`), proving that the loop-exit `pop {r7, pc}` still reads the saved `lr` requires (a) a stack-separation precondition (`pDst` disjoint from `[sp - 8, sp)`) and (b) `Rel.Arith` / `Rel.Norm` resolving disjointness of 32-bit masked addresses `(var 2 & 0xffffffff)` vs `((var 13 - 4) & 0xffffffff)` (see **F3**).

2. **F2 — Missing ARMv7E-M 64-bit DSP MAC decoders (`SMLAL<x><y>` and `SMLALD{X}`)** — **Fixed on `thumb/eval-fixes`**
   - Fixed: Added `Instr.smlalxy` (`SMLALBB`/`BT`/`TB`/`TT`, `0xfbc0..0xfbcf` `op2=0b1000..0b1011`) and `Instr.smlald` (`SMLALD`/`SMLALDX`, `op2=0b1100..0b1101`) across `Armv7em.Isa`, `Armv7em.Machine`, `Armv7em.Lower` (`wideHalfMultiply` / `wideDualMultiply`), `Armv7em.Check` / `Sound.Transfer`, `Armv7em.Rel.Exec` / `Rel.Sound`, and `has_thumb_dsp` in `crates/nocompiler-rel/src/deploy.rs`.
   - Impact:
     - `arm_dot_prod_q15_64` (M4-O2 vs M7-O2) now detects `armv7e-m+dsp`, **accepts** in `infer` (4.3 s, 1 cut, 24 stack-slot Farkas table entries for `push {r4, r6, r7, lr}`), and **proves in native mode** (`--prove`, 5.95 s).
     - **Kernel mode memory (fixed)**: The generated `Stage2.lean` has 24 `tab_0..tab_23` `decide +kernel` proofs. Two causes made `--prove --kernel` end in `resource-limit` (`reason: stopped`, an OOM kill of the scope):
       - `nocompiler equiv prove` caps each Lean job at `--mem` (`REL_MEM`), default **4G**. The proof peaks at ~4.7 GiB even on one thread.
       - Lean ran on every core, because `lean_runtime` passed no thread count. With `--mem 8G` it then also passed the cap.
     - Fix: `lean_runtime` now passes `-j N` to Lean (`LEAN_NUM_THREADS` when set, else 2 under a memory cap). With `--mem 8G`, the CLI **kernel-proves `RelCheck.partial_equiv` in 52.5 s with only the three standard axioms** (`propext`, `Classical.choice`, `Quot.sound`).
     - `arm_dot_prod_q15_64` (M4-Os vs M4-O2) now executes `smlalbb` on both sides and fails solely on **F3** (post-index `v33` vs pre-index `v67 + 2`).

3. **F3 — Affine-shifted loop pointers & induction-variable changes (`-Os` vs `-O2`)**
   - Affected: 7 Suite B pairs (`arm_copy_q31`, `arm_fill_q31`, `arm_offset_q31_wrap`, `arm_negate_q31`, `arm_abs_q31`, `arm_q7_to_q15`, `arm_max_q31_val`).
   - Mechanism: At `-Os`, clang emits post-indexed `ldr r3, [r0], #4` (`r0 = pSrc + 4*i`); at `-O2`, clang pre-decrements `subs r0, #4` and emits pre-indexed `ldr r3, [r0, #4]!` (`r0 = pSrc + 4*i - 4`). Two distinct layers block this pair:
     1. **Inference (`Armv7em.Rel.Infer`)**: only proposes exact register equalities `r_L = r_R` at cuts, not constant-offset relations `r_R = (r_L - c) & 0xffffffff` or negated counters (`r1_R = -r1_L`).
     2. **Term normalization (`Rel.Norm`)**: Supplying a manual affine-offset `--cert` for `arm_copy_q31` (`M4-Os` vs `M4-O2`, with `regsR` binding `r0 := (v32 + (-4)) & 0xffffffff`) makes the **entry** obligation pass, but the loop body fails on `memory equal: false` because `Rel.Norm` does not cancel nested 32-bit modular offsets `(((v32 + (-4)) & 0xffffffff) + 4) & 0xffffffff` to `v32 & 0xffffffff`.
   - Fix direction: Add 32-bit mask-inside-addition simplification `((a & 0xffffffff) + b) & 0xffffffff -> (a + b) & 0xffffffff` in `Rel.Norm`, and add constant-offset register candidate generation to `Armv7em.Rel.Infer`.

4. **F4 — Multi-loop 4x/16x unrolled CFG (`arm_copy_q31_unroll4`)**
   - Affected: `arm_copy_q31_unroll4` (106 instructions at `-O2`, because clang further unrolls the 4x C loop into a 16-word main loop plus 4-word prologue/epilogue and 1-word tail).
   - Mechanism: Beyond **F1** (`push {r4, r5, r7, lr}`), symbolic exploration over the unrolled multi-loop CFG took 37.3 s in Stage 1 and hit exploration/cut-matching limits across the differing M4/M7 unrolled schedules. Comparing unrolled vs scalar implementations requires k:1 cut alignment, which is outside the current 1:1 `Armv7em.Rel.Infer` proposer.
