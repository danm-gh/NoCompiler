# Multi-ISA Quality Parity (`nocompiler compile`)

Measured in checker-only mode (no `--prove`, `--lean-dir lean/`) across `riscv64, aarch64, thumb`.
Note: `c-toy` includes 1 intentional soundness rejection (`unchecked_get`, expected `rejected`).

## Summary Table (Benchmark x ISA)

| Benchmark | ISA | Total | Accepted | Rejected | Annotation-failed | Unsupported | Top Failure Categories |
| --- | --- | ---: | ---: | ---: | ---: | ---: | --- |
| c-toy | `riscv64` | 21 | 20 | 1 | 0 | 0 | — |
| c-toy | `aarch64` | 21 | 13 | 8 | 0 | 0 | `rejected/profile` (3), `rejected/loop-inv` (2), `rejected/mem-bounds` (2) |
| c-toy | `thumb` | 21 | 0 | 0 | 21 | 0 | `frontend:checker exited with status 1 without a usable ledger` (14), `frontend:checker failed during invariant refinement (exit status: 1):` (6) |
| rust-toy | `riscv64` | 19 | 13 | 3 | 0 | 3 | `rejected/mem-bounds` (3), `unsupported:not_found` (3) |
| rust-toy | `aarch64` | 19 | 7 | 6 | 3 | 3 | `rejected/mem-bounds` (3), `unsupported:not_found` (3), `frontend:Cargo build exit status: 101` (3), `rejected/loop-inv` (2) |
| rust-toy | `thumb` | 19 | 2 | 0 | 3 | 14 | `unsupported:result` (7), `unsupported:argument` (4), `unsupported:not_found` (3), `frontend:Cargo build exit status: 101` (3) |
| rust-crates (all 40) | `riscv64` | 40 | 27 | 10 | 0 | 3 | `rejected/mem-bounds` (7), `unsupported:not_found` (3), `rejected/call-sig/linked_without_contract` (2), `rejected/call-cap` (1) |
| rust-crates (all 40) | `aarch64` | 40 | 16 | 18 | 3 | 3 | `rejected/mem-bounds` (10), `unsupported:not_found` (3), `frontend:Cargo build exit status: 101` (3), `rejected/loop-inv` (2) |
| rust-crates (all 40) | `thumb` | 40 | 2 | 0 | 4 | 34 | `unsupported:result` (23), `unsupported:argument` (8), `unsupported:not_found` (3), `frontend:Cargo build exit status: 101` (3) |
| rust-crates (extra 21) | `riscv64` | 21 | 14 | 7 | 0 | 0 | `rejected/mem-bounds` (4), `rejected/call-sig/linked_without_contract` (2), `rejected/call-cap` (1) |
| rust-crates (extra 21) | `aarch64` | 21 | 9 | 12 | 0 | 0 | `rejected/mem-bounds` (7), `rejected/call-sig` (2), `rejected/cfg` (2), `rejected/call-pre` (1) |
| rust-crates (extra 21) | `thumb` | 21 | 0 | 0 | 1 | 20 | `unsupported:result` (16), `unsupported:argument` (4), `frontend:checker exited with status 1 without a usable ledger` (1) |

## Per-Run Breakdown

| Run | Targets | `riscv64` (acc/rej/ann/uns) | `aarch64` (acc/rej/ann/uns) | `thumb` (acc/rej/ann/uns) |
| --- | ---: | --- | --- | --- |
| `c-toy/buffers` | 10 | 9/1/0/0 | 8/2/0/0 | 0/0/10/0 |
| `c-toy/containers` | 6 | 6/0/0/0 | 0/6/0/0 | 0/0/6/0 |
| `c-toy/codecs` | 5 | 5/0/0/0 | 5/0/0/0 | 0/0/5/0 |
| `rust-toy/heapless` | 9 | 5/3/0/1 | 5/3/0/1 | 2/0/0/7 |
| `rust-toy/memchr-forward` | 2 | 1/0/0/1 | 0/1/0/1 | 0/0/0/2 |
| `rust-toy/memchr-reverse` | 2 | 1/0/0/1 | 0/1/0/1 | 0/0/0/2 |
| `rust-crates/byteorder` | 1 | 1/0/0/0 | 1/0/0/0 | 0/0/0/1 |
| `rust-crates/itoa` | 1 | 0/1/0/0 | 0/1/0/0 | 0/0/0/1 |
| `rust-crates/httparse` | 1 | 0/1/0/0 | 0/1/0/0 | 0/0/1/0 |
| `rust-toy/rust-alloc` | 2 | 2/0/0/0 | 2/0/0/0 | 0/0/0/2 |
| `rust-toy/box-transfer` | 1 | 1/0/0/0 | 0/1/0/0 | 0/0/0/1 |
| `rust-toy/buffers` | 3 | 3/0/0/0 | 0/0/3/0 | 0/0/3/0 |
| `rust-crates/arrayvec` | 4 | 3/1/0/0 | 3/1/0/0 | 0/0/0/4 |
| `rust-crates/bytemuck` | 2 | 2/0/0/0 | 0/2/0/0 | 0/0/0/2 |
| `rust-crates/array-init` | 1 | 0/1/0/0 | 1/0/0/0 | 0/0/0/1 |
| `rust-crates/arraydeque` | 3 | 1/2/0/0 | 1/2/0/0 | 0/0/0/3 |
| `rust-crates/circular-buffer` | 3 | 3/0/0/0 | 1/2/0/0 | 0/0/0/3 |
| `rust-crates/generic-array` | 1 | 1/0/0/0 | 1/0/0/0 | 0/0/0/1 |
| `rust-crates/plain` | 2 | 2/0/0/0 | 0/2/0/0 | 0/0/0/2 |
| `rust-crates/ryu` | 1 | 0/1/0/0 | 0/1/0/0 | 0/0/0/1 |
| `rust-crates/zerocopy` | 1 | 1/0/0/0 | 1/0/0/0 | 0/0/0/1 |

## Failure Categories by ISA (Excluding Expected Rejections)

### `riscv64`
- `rejected/mem-bounds`: **7** (e.g. `push_unchecked`, `<4>`, `<8>`, `arrayvec_last`, `initialize_then_index`)
- `unsupported:not_found`: **3** (e.g. `len`, `memchr`, `memrchr`)
- `rejected/call-sig/linked_without_contract`: **2** (e.g. `request_header_count`, `ryu_length`)
- `rejected/call-cap`: **1** (e.g. `decimal_length`)

### `aarch64`
- `rejected/mem-bounds`: **12** (e.g. `vec_get`, `vec_last`, `push_unchecked`, `<4>`, `<8>`)
- `rejected/loop-inv`: **4** (e.g. `binary_search`, `vec_sum`, `find`, `find_last`)
- `rejected/profile`: **3** (e.g. `vec_push`, `ring_push`, `ring_pop`)
- `unsupported:not_found`: **3** (e.g. `len`, `memchr`, `memrchr`)
- `frontend:Cargo build exit status: 101`: **3** (e.g. `sum_after_prefix`, `scan_records`, `read_spilled`)
- `rejected/call-sig`: **2** (e.g. `request_header_count`, `ryu_length`)
- `rejected/cfg`: **2** (e.g. `ring_pop`, `ring_pop_wide`)
- `rejected/call-pre`: **1** (e.g. `decimal_length`)
- `rejected/sig`: **1** (e.g. `boxed_transfer`)

### `thumb`
- `unsupported:result`: **23** (e.g. `push`, `<4>`, `<8>`, `append`, `copy_first`)
- `frontend:checker exited with status 1 without a usable ledger`: **15** (e.g. `sum_words`, `fill_words`, `copy_words`, `max_word`, `find_byte`)
- `unsupported:argument`: **8** (e.g. `push_unchecked`, `find`, `find_last`, `decimal_length`, `boxed_transfer`)
- `frontend:checker failed during invariant refinement (exit status: 1):`: **6** (e.g. `vec_push`, `vec_get`, `vec_last`, `vec_sum`, `ring_push`)
- `unsupported:not_found`: **3** (e.g. `len`, `memchr`, `memrchr`)
- `frontend:Cargo build exit status: 101`: **3** (e.g. `sum_after_prefix`, `scan_records`, `read_spilled`)

## Per-Target Verdicts

| Run | Function | `riscv64` | `aarch64` | `thumb` |
| --- | --- | --- | --- | --- |
| `c-toy/buffers` | `sum_words` | accepted | accepted | annotation-failed: `frontend:checker exited with status 1 without a usable ledger` |
| `c-toy/buffers` | `fill_words` | accepted | accepted | annotation-failed: `frontend:checker exited with status 1 without a usable ledger` |
| `c-toy/buffers` | `copy_words` | accepted | accepted | annotation-failed: `frontend:checker exited with status 1 without a usable ledger` |
| `c-toy/buffers` | `max_word` | accepted | accepted | annotation-failed: `frontend:checker exited with status 1 without a usable ledger` |
| `c-toy/buffers` | `find_byte` | accepted | accepted | annotation-failed: `frontend:checker exited with status 1 without a usable ledger` |
| `c-toy/buffers` | `rfind_byte` | accepted | accepted | annotation-failed: `frontend:checker exited with status 1 without a usable ledger` |
| `c-toy/buffers` | `count_zero` | accepted | accepted | annotation-failed: `frontend:checker exited with status 1 without a usable ledger` |
| `c-toy/buffers` | `bounded_strlen` | accepted | accepted | annotation-failed: `frontend:checker exited with status 1 without a usable ledger` |
| `c-toy/buffers` | `binary_search` | accepted | rejected: `rejected/loop-inv` | annotation-failed: `frontend:checker exited with status 1 without a usable ledger` |
| `c-toy/buffers` | `unchecked_get` | rejected *(expected)* | rejected *(expected)* | annotation-failed: `frontend:checker exited with status 1 without a usable ledger` |
| `c-toy/containers` | `vec_push` | accepted | rejected: `rejected/profile` | annotation-failed: `frontend:checker failed during invariant refinement (exit status: 1):` |
| `c-toy/containers` | `vec_get` | accepted | rejected: `rejected/mem-bounds` | annotation-failed: `frontend:checker failed during invariant refinement (exit status: 1):` |
| `c-toy/containers` | `vec_last` | accepted | rejected: `rejected/mem-bounds` | annotation-failed: `frontend:checker failed during invariant refinement (exit status: 1):` |
| `c-toy/containers` | `vec_sum` | accepted | rejected: `rejected/loop-inv` | annotation-failed: `frontend:checker failed during invariant refinement (exit status: 1):` |
| `c-toy/containers` | `ring_push` | accepted | rejected: `rejected/profile` | annotation-failed: `frontend:checker failed during invariant refinement (exit status: 1):` |
| `c-toy/containers` | `ring_pop` | accepted | rejected: `rejected/profile` | annotation-failed: `frontend:checker failed during invariant refinement (exit status: 1):` |
| `c-toy/codecs` | `adler32` | accepted | accepted | annotation-failed: `frontend:checker exited with status 1 without a usable ledger` |
| `c-toy/codecs` | `parse_hex` | accepted | accepted | annotation-failed: `frontend:checker exited with status 1 without a usable ledger` |
| `c-toy/codecs` | `parse_decimal` | accepted | accepted | annotation-failed: `frontend:checker exited with status 1 without a usable ledger` |
| `c-toy/codecs` | `to_hex` | accepted | accepted | annotation-failed: `frontend:checker exited with status 1 without a usable ledger` |
| `c-toy/codecs` | `fnv1a` | accepted | accepted | annotation-failed: `frontend:checker exited with status 1 without a usable ledger` |
| `rust-toy/heapless` | `…geInner<[core::mem::MaybeUninit<u64>; 4]>>::as_slice` | accepted | accepted | accepted |
| `rust-toy/heapless` | `…geInner<[core::mem::MaybeUninit<u64>; 8]>>::as_slice` | accepted | accepted | accepted |
| `rust-toy/heapless` | `…torageInner<[core::mem::MaybeUninit<u64>; 8]>>::push` | accepted | accepted | unsupported: `unsupported:result` |
| `rust-toy/heapless` | `…r<[core::mem::MaybeUninit<u64>; 8]>>::push_unchecked` | rejected: `rejected/mem-bounds` | rejected: `rejected/mem-bounds` | unsupported: `unsupported:argument` |
| `rust-toy/heapless` | `…StorageInner<[core::mem::MaybeUninit<u64>; 8]>>::len` | unsupported: `unsupported:not_found` | unsupported: `unsupported:not_found` | unsupported: `unsupported:not_found` |
| `rust-toy/heapless` | `heapless_probe::read::<4>` | rejected: `rejected/mem-bounds` | rejected: `rejected/mem-bounds` | unsupported: `unsupported:result` |
| `rust-toy/heapless` | `heapless_probe::read::<8>` | rejected: `rejected/mem-bounds` | rejected: `rejected/mem-bounds` | unsupported: `unsupported:result` |
| `rust-toy/heapless` | `heapless_probe::append` | accepted | accepted | unsupported: `unsupported:result` |
| `rust-toy/heapless` | `heapless_probe::copy_first` | accepted | accepted | unsupported: `unsupported:result` |
| `rust-toy/memchr-forward` | `memchr::memchr` | unsupported: `unsupported:not_found` | unsupported: `unsupported:not_found` | unsupported: `unsupported:not_found` |
| `rust-toy/memchr-forward` | `memchr_probe::find` | accepted | rejected: `rejected/loop-inv` | unsupported: `unsupported:argument` |
| `rust-toy/memchr-reverse` | `memchr::memrchr` | unsupported: `unsupported:not_found` | unsupported: `unsupported:not_found` | unsupported: `unsupported:not_found` |
| `rust-toy/memchr-reverse` | `memchr_probe::find_last` | accepted | rejected: `rejected/loop-inv` | unsupported: `unsupported:argument` |
| `rust-crates/byteorder` | `rust100_probe::read_u32` | accepted | accepted | unsupported: `unsupported:result` |
| `rust-crates/itoa` | `rust100_probe::decimal_length` | rejected: `rejected/call-cap` | rejected: `rejected/call-pre` | unsupported: `unsupported:argument` |
| `rust-crates/httparse` | `rust100_probe::request_header_count` | rejected: `rejected/call-sig/linked_without_contract` | rejected: `rejected/call-sig` | annotation-failed: `frontend:checker exited with status 1 without a usable ledger` |
| `rust-toy/rust-alloc` | `global_alloc_probe::rust_alloc_round_trip` | accepted | accepted | unsupported: `unsupported:result` |
| `rust-toy/rust-alloc` | `global_alloc_probe::boxed_release` | accepted | accepted | unsupported: `unsupported:result` |
| `rust-toy/box-transfer` | `global_alloc_probe::boxed_transfer` | accepted | rejected: `rejected/sig` | unsupported: `unsupported:argument` |
| `rust-toy/buffers` | `buffer_ops::sum_after_prefix` | accepted | annotation-failed: `frontend:Cargo build exit status: 101` | annotation-failed: `frontend:Cargo build exit status: 101` |
| `rust-toy/buffers` | `buffer_ops::scan_records` | accepted | annotation-failed: `frontend:Cargo build exit status: 101` | annotation-failed: `frontend:Cargo build exit status: 101` |
| `rust-toy/buffers` | `buffer_ops::read_spilled` | accepted | annotation-failed: `frontend:Cargo build exit status: 101` | annotation-failed: `frontend:Cargo build exit status: 101` |
| `rust-crates/arrayvec` | `rust100_probe::arrayvec_push` | accepted | accepted | unsupported: `unsupported:result` |
| `rust-crates/arrayvec` | `rust100_probe::arrayvec_last` | rejected: `rejected/mem-bounds` | rejected: `rejected/mem-bounds` | unsupported: `unsupported:result` |
| `rust-crates/arrayvec` | `rust100_probe::arrayvec_push_wide` | accepted | accepted | unsupported: `unsupported:result` |
| `rust-crates/arrayvec` | `rust100_probe::arrayvec_push_byte` | accepted | accepted | unsupported: `unsupported:result` |
| `rust-crates/bytemuck` | `rust100_probe::cast_u64` | accepted | rejected: `rejected/mem-bounds` | unsupported: `unsupported:result` |
| `rust-crates/bytemuck` | `rust100_probe::cast_u32` | accepted | rejected: `rejected/mem-bounds` | unsupported: `unsupported:result` |
| `rust-crates/array-init` | `rust100_probe::initialize_then_index` | rejected: `rejected/mem-bounds` | accepted | unsupported: `unsupported:result` |
| `rust-crates/arraydeque` | `rust100_probe::deque_push` | accepted | accepted | unsupported: `unsupported:argument` |
| `rust-crates/arraydeque` | `rust100_probe::deque_pop` | rejected: `rejected/mem-bounds` | rejected: `rejected/mem-bounds` | unsupported: `unsupported:result` |
| `rust-crates/arraydeque` | `rust100_probe::deque_pop_wide` | rejected: `rejected/mem-bounds` | rejected: `rejected/mem-bounds` | unsupported: `unsupported:result` |
| `rust-crates/circular-buffer` | `rust100_probe::ring_push` | accepted | accepted | unsupported: `unsupported:argument` |
| `rust-crates/circular-buffer` | `rust100_probe::ring_pop` | accepted | rejected: `rejected/cfg` | unsupported: `unsupported:result` |
| `rust-crates/circular-buffer` | `rust100_probe::ring_pop_wide` | accepted | rejected: `rejected/cfg` | unsupported: `unsupported:result` |
| `rust-crates/generic-array` | `rust100_probe::generic_array_read` | accepted | accepted | unsupported: `unsupported:result` |
| `rust-crates/plain` | `rust100_probe::plain_read` | accepted | rejected: `rejected/mem-bounds` | unsupported: `unsupported:result` |
| `rust-crates/plain` | `rust100_probe::plain_read_u32` | accepted | rejected: `rejected/mem-bounds` | unsupported: `unsupported:result` |
| `rust-crates/ryu` | `rust100_probe::ryu_length` | rejected: `rejected/call-sig/linked_without_contract` | rejected: `rejected/call-sig` | unsupported: `unsupported:argument` |
| `rust-crates/zerocopy` | `rust100_probe::zerocopy_read` | accepted | accepted | unsupported: `unsupported:result` |

## Root-Cause Analysis (Baseline Gaps Ranked by Impact)

1. **Thumb-2 C (`0/21` accepted, all `annotation-failed`) — LLVM `IT`-block if-conversion**:
   Every `c-toy` run (`buffers`, `containers`, `codecs`) fails before checking because LLVM `llc` emits predicated Thumb-2 instructions inside `IT` blocks (`movhi`, `moveq`, etc.) that `thumb/parse.rs` does not parse. Disabling LLVM Thumb-2 if-conversion (emitting normal conditional branches instead of `IT` blocks) unblocks all 21 C targets without changing the checker.
2. **AArch64 loop invariants (`4` functions `rejected/loop-inv`: `binary_search`, `vec_sum`, `memchr_probe::find`, `memchr_probe::find_last`)**:
   `a64_arch::annotate_loops` only handles simple affine recurrences and lacks RV64's `flow` abstract domain (interval/difference narrowing, branch bounds, multi-back-edge/guarded-latch ranking, `ensures` hints, and CHC pruning). Making RV64's `flow` / `loops` / `chc` ISA-generic closes this gap for both AArch64 and Thumb-2.
3. **AArch64 `c-toy/containers` (`0/6` accepted) — Houdini refutation + AArch64 checker profile**:
   `vec_push`, `ring_push`, `ring_pop` hit an AArch64 checker profile limit (`[profile] a store with a capability whose validity reads memory (fields, tokens) is not in the AArch64 profile yet`). In `refine_invariants`, that `[profile]` rejection on `vec_push` refutes `struct vec`'s invariant for the entire file, cascading into `mem-bounds` / `loop-inv` rejections on read-only `vec_get`, `vec_last`, and `vec_sum`.
4. **Thumb-2 Rust (`31/40` `unsupported:result` / `unsupported:argument`) — 64-bit types in RV64 benchmark fixtures**:
   Most `rust-toy` and `rust-crates` targets pass/return `u64`, `Option<u64>`, or `Result<..., u64>`, which span 2 registers on 32-bit AAPCS32 (`word_bytes = 4`) and are rejected by `abi.rs`'s single-word scalar ABI. (`as_slice` returning `&[u64]` passes 2/2 on Thumb-2.)
5. **AArch64 `rust-toy/buffers` & Thumb `rust-toy/buffers` (`3` targets `Cargo build exit status: 101`)**:
   `examples/rust-typed/fixtures/buffer_ops/src/main.rs` contains unconditional RISC-V inline `asm!("sd ...", "ld ...", "addi sp, sp, 16")` (benchmark fixture is RV64-only).
6. **AArch64 checker-profile / transfer differences (not frontend bugs, no checker changes made)**:
   - `bytemuck` (`cast_u32`, `cast_u64`) & `plain` (`plain_read`, `plain_read_u32`): LLVM emits 32-bit `orr w9, w1, w8; and x9, x9, #7` for combined alignment/length checks; `a64` checker does not recover `8 | p0` from mixed 32/64-bit bitwise `orr`.
   - `circular-buffer` (`ring_pop`, `ring_pop_wide`): `a64` checker rejects a trailing `bl panic_bounds_check` (`[cfg] a call as the last instruction`).
   - `box-transfer` (`boxed_transfer`): AArch64 profile rejects `give` with guard/fields (`[sig] a given capability is an unguarded byte range without fields`).
