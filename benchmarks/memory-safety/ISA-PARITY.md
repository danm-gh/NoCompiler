# Multi-ISA Quality Parity (`nocompiler compile`)

Measured in checker-only mode (no `--prove`, `--lean-dir lean/`) across `riscv64, aarch64, thumb`.
Note: `c-toy` includes 1 intentional soundness rejection (`unchecked_get`, expected `rejected`).

## Progression Across Milestones

| Benchmark | ISA | Baseline (`compile/isa-parity`) | Step 2.1 (`compile/parity-thumb-codegen`) | Step 2.2 (`compile/parity-generic-analyses`) |
| --- | --- | --- | --- | --- |
| `c-toy` (21) | `riscv64` | 20 acc / 1 rej / 0 ann / 0 uns | 20 acc / 1 rej / 0 ann / 0 uns *(0/21 diffs)* | 20 acc / 1 rej / 0 ann / 0 uns *(0/21 diffs)* |
| `c-toy` (21) | `aarch64` | 13 acc / 8 rej / 0 ann / 0 uns | 13 acc / 8 rej / 0 ann / 0 uns | 13 acc / 8 rej / 0 ann / 0 uns |
| `c-toy` (21) | `thumb` | 0 acc / 0 rej / 21 ann / 0 uns | 2 acc / 11 rej / 0 ann / 8 uns | **7 acc** / 6 rej / 0 ann / 8 uns |
| `rust-toy` (19) | `riscv64` | 13 acc / 3 rej / 0 ann / 3 uns | 13 acc / 3 rej / 0 ann / 3 uns *(0/21 diffs)* | 13 acc / 3 rej / 0 ann / 3 uns *(0/21 diffs)* |
| `rust-toy` (19) | `aarch64` | 7 acc / 6 rej / 3 ann / 3 uns | 7 acc / 6 rej / 3 ann / 3 uns | **9 acc** / 4 rej / 3 ann / 3 uns |
| `rust-toy` (19) | `thumb` | 2 acc / 0 rej / 3 ann / 14 uns | 2 acc / 0 rej / 3 ann / 14 uns | 2 acc / 0 rej / 3 ann / 14 uns |
| `rust-crates` (40) | `riscv64` | 27 acc / 10 rej / 0 ann / 3 uns | 27 acc / 10 rej / 0 ann / 3 uns *(0/21 diffs)* | 27 acc / 10 rej / 0 ann / 3 uns *(0/21 diffs)* |
| `rust-crates` (40) | `aarch64` | 16 acc / 18 rej / 3 ann / 3 uns | 16 acc / 18 rej / 3 ann / 3 uns | **18 acc** / 16 rej / 3 ann / 3 uns |
| `rust-crates` (40) | `thumb` | 2 acc / 0 rej / 4 ann / 34 uns | 2 acc / 0 rej / 3 ann / 35 uns | 2 acc / 0 rej / 3 ann / 35 uns |

## Summary Table (Benchmark x ISA)

| Benchmark | ISA | Total | Accepted | Rejected | Annotation-failed | Unsupported | Top Failure Categories |
| --- | --- | ---: | ---: | ---: | ---: | ---: | --- |
| c-toy | `riscv64` | 21 | 20 | 1 | 0 | 0 | — |
| c-toy | `aarch64` | 21 | 13 | 8 | 0 | 0 | `rejected/profile` (3), `rejected/loop-inv` (2), `rejected/mem-bounds` (2) |
| c-toy | `thumb` | 21 | 7 | 6 | 0 | 8 | `unsupported:unsupported_instruction` (8), `rejected/mem-bounds` (2), `rejected/loop-inv` (1), `rejected/cfg` (1) |
| rust-toy | `riscv64` | 19 | 13 | 3 | 0 | 3 | `rejected/mem-bounds` (3), `unsupported:not_found` (3) |
| rust-toy | `aarch64` | 19 | 9 | 4 | 3 | 3 | `rejected/mem-bounds` (3), `unsupported:not_found` (3), `frontend:Cargo build exit status: 101` (3), `rejected/sig` (1) |
| rust-toy | `thumb` | 19 | 2 | 0 | 3 | 14 | `unsupported:result` (7), `unsupported:argument` (4), `unsupported:not_found` (3), `frontend:Cargo build exit status: 101` (3) |
| rust-crates (all 40) | `riscv64` | 40 | 27 | 10 | 0 | 3 | `rejected/mem-bounds` (7), `unsupported:not_found` (3), `rejected/call-sig/linked_without_contract` (2), `rejected/call-cap` (1) |
| rust-crates (all 40) | `aarch64` | 40 | 18 | 16 | 3 | 3 | `rejected/mem-bounds` (10), `unsupported:not_found` (3), `frontend:Cargo build exit status: 101` (3), `rejected/call-sig` (2) |
| rust-crates (all 40) | `thumb` | 40 | 2 | 0 | 3 | 35 | `unsupported:result` (23), `unsupported:argument` (8), `unsupported:not_found` (3), `frontend:Cargo build exit status: 101` (3) |
| rust-crates (extra 21) | `riscv64` | 21 | 14 | 7 | 0 | 0 | `rejected/mem-bounds` (4), `rejected/call-sig/linked_without_contract` (2), `rejected/call-cap` (1) |
| rust-crates (extra 21) | `aarch64` | 21 | 9 | 12 | 0 | 0 | `rejected/mem-bounds` (7), `rejected/call-sig` (2), `rejected/cfg` (2), `rejected/call-pre` (1) |
| rust-crates (extra 21) | `thumb` | 21 | 0 | 0 | 0 | 21 | `unsupported:result` (16), `unsupported:argument` (4), `unsupported:unsupported_instruction` (1) |

## Per-Run Breakdown

| Run | Targets | `riscv64` (acc/rej/ann/uns) | `aarch64` (acc/rej/ann/uns) | `thumb` (acc/rej/ann/uns) |
| --- | ---: | --- | --- | --- |
| `c-toy/buffers` | 10 | 9/1/0/0 | 8/2/0/0 | 6/1/0/3 |
| `c-toy/containers` | 6 | 6/0/0/0 | 0/6/0/0 | 1/3/0/2 |
| `c-toy/codecs` | 5 | 5/0/0/0 | 5/0/0/0 | 0/2/0/3 |
| `rust-toy/heapless` | 9 | 5/3/0/1 | 5/3/0/1 | 2/0/0/7 |
| `rust-toy/memchr-forward` | 2 | 1/0/0/1 | 1/0/0/1 | 0/0/0/2 |
| `rust-toy/memchr-reverse` | 2 | 1/0/0/1 | 1/0/0/1 | 0/0/0/2 |
| `rust-crates/byteorder` | 1 | 1/0/0/0 | 1/0/0/0 | 0/0/0/1 |
| `rust-crates/itoa` | 1 | 0/1/0/0 | 0/1/0/0 | 0/0/0/1 |
| `rust-crates/httparse` | 1 | 0/1/0/0 | 0/1/0/0 | 0/0/0/1 |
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
- `rejected/profile`: **3** (e.g. `vec_push`, `ring_push`, `ring_pop`)
- `unsupported:not_found`: **3** (e.g. `len`, `memchr`, `memrchr`)
- `frontend:Cargo build exit status: 101`: **3** (e.g. `sum_after_prefix`, `scan_records`, `read_spilled`)
- `rejected/loop-inv`: **2** (e.g. `binary_search`, `vec_sum`)
- `rejected/call-sig`: **2** (e.g. `request_header_count`, `ryu_length`)
- `rejected/cfg`: **2** (e.g. `ring_pop`, `ring_pop_wide`)
- `rejected/call-pre`: **1** (e.g. `decimal_length`)
- `rejected/sig`: **1** (e.g. `boxed_transfer`)

### `thumb`
- `unsupported:result`: **23** (e.g. `push`, `<4>`, `<8>`, `append`, `copy_first`)
- `unsupported:unsupported_instruction`: **9** (e.g. `max_word`, `count_zero`, `binary_search`, `ring_push`, `ring_pop`)
- `unsupported:argument`: **8** (e.g. `push_unchecked`, `find`, `find_last`, `decimal_length`, `boxed_transfer`)
- `unsupported:not_found`: **3** (e.g. `len`, `memchr`, `memrchr`)
- `frontend:Cargo build exit status: 101`: **3** (e.g. `sum_after_prefix`, `scan_records`, `read_spilled`)
- `rejected/mem-bounds`: **2** (e.g. `vec_get`, `vec_last`)
- `rejected/loop-inv`: **1** (e.g. `vec_sum`)
- `rejected/cfg`: **1** (e.g. `parse_decimal`)
- `rejected/profile`: **1** (e.g. `fnv1a`)

## Per-Target Verdicts

| Run | Function | `riscv64` | `aarch64` | `thumb` |
| --- | --- | --- | --- | --- |
| `c-toy/buffers` | `sum_words` | accepted | accepted | accepted |
| `c-toy/buffers` | `fill_words` | accepted | accepted | accepted |
| `c-toy/buffers` | `copy_words` | accepted | accepted | accepted |
| `c-toy/buffers` | `max_word` | accepted | accepted | unsupported: `unsupported:unsupported_instruction` |
| `c-toy/buffers` | `find_byte` | accepted | accepted | accepted |
| `c-toy/buffers` | `rfind_byte` | accepted | accepted | accepted |
| `c-toy/buffers` | `count_zero` | accepted | accepted | unsupported: `unsupported:unsupported_instruction` |
| `c-toy/buffers` | `bounded_strlen` | accepted | accepted | accepted |
| `c-toy/buffers` | `binary_search` | accepted | rejected: `rejected/loop-inv` | unsupported: `unsupported:unsupported_instruction` |
| `c-toy/buffers` | `unchecked_get` | rejected *(expected)* | rejected *(expected)* | rejected *(expected)* |
| `c-toy/containers` | `vec_push` | accepted | rejected: `rejected/profile` | accepted |
| `c-toy/containers` | `vec_get` | accepted | rejected: `rejected/mem-bounds` | rejected: `rejected/mem-bounds` |
| `c-toy/containers` | `vec_last` | accepted | rejected: `rejected/mem-bounds` | rejected: `rejected/mem-bounds` |
| `c-toy/containers` | `vec_sum` | accepted | rejected: `rejected/loop-inv` | rejected: `rejected/loop-inv` |
| `c-toy/containers` | `ring_push` | accepted | rejected: `rejected/profile` | unsupported: `unsupported:unsupported_instruction` |
| `c-toy/containers` | `ring_pop` | accepted | rejected: `rejected/profile` | unsupported: `unsupported:unsupported_instruction` |
| `c-toy/codecs` | `adler32` | accepted | accepted | unsupported: `unsupported:unsupported_instruction` |
| `c-toy/codecs` | `parse_hex` | accepted | accepted | unsupported: `unsupported:unsupported_instruction` |
| `c-toy/codecs` | `parse_decimal` | accepted | accepted | rejected: `rejected/cfg` |
| `c-toy/codecs` | `to_hex` | accepted | accepted | unsupported: `unsupported:unsupported_instruction` |
| `c-toy/codecs` | `fnv1a` | accepted | accepted | rejected: `rejected/profile` |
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
| `rust-toy/memchr-forward` | `memchr_probe::find` | accepted | accepted | unsupported: `unsupported:argument` |
| `rust-toy/memchr-reverse` | `memchr::memrchr` | unsupported: `unsupported:not_found` | unsupported: `unsupported:not_found` | unsupported: `unsupported:not_found` |
| `rust-toy/memchr-reverse` | `memchr_probe::find_last` | accepted | accepted | unsupported: `unsupported:argument` |
| `rust-crates/byteorder` | `rust100_probe::read_u32` | accepted | accepted | unsupported: `unsupported:result` |
| `rust-crates/itoa` | `rust100_probe::decimal_length` | rejected: `rejected/call-cap` | rejected: `rejected/call-pre` | unsupported: `unsupported:argument` |
| `rust-crates/httparse` | `rust100_probe::request_header_count` | rejected: `rejected/call-sig/linked_without_contract` | rejected: `rejected/call-sig` | unsupported: `unsupported:unsupported_instruction` |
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

## Remaining Gaps (Checker / Fixture / ABI Boundaries)

Every remaining gap between AArch64 / Thumb-2 and RV64 sits outside `nocompiler-frontend` (in the per-ISA checkers, Lean certificate gate, 32-bit ABI, or RV64-only fixture code):

- **AArch64**:
  - `c-toy/containers` (6): `a64/check.rs` does not consume borrow `fields` on loads (`[mem-bounds]`) and rejects `fields` on `rw` borrows (`[profile]`).
  - `c-toy/buffers::binary_search` (1): `a64/check.rs` treats `add x8, x9, x8, lsr #1` as opaque.
  - `rust-toy/box-transfer` (1): `a64/check.rs` rejects `give ... heap` (`[sig]`).
  - `rust-toy/buffers` (3): fixture `examples/rust-typed/fixtures/buffer_ops/src/main.rs:667` contains unconditional RV64 inline `asm!("sd ...", "ld ...", "addi sp, sp, 16")`.
  - `rust-crates/bytemuck` & `plain` (4): `a64/check.rs` does not recover `8 | p0` across `orr`/`and` alignment checks.
  - `rust-crates/circular-buffer` (2): `a64/check.rs` rejects trailing `bl panic_bounds_check` (`[cfg] a call as the last instruction`).
- **Thumb-2**:
  - `c-toy` unsupported (8): `thumb/parse.rs` does not parse `IT`-block predicated mnemonics (`movhi`, `addeq`, `subhi`, `movne`, `addlo.w`), `umull`, or `:lower16:sym`.
  - `c-toy/containers` (`vec_get`, `vec_last`, `vec_sum`, 3): `thumb/check.rs::supports_lean` rejects borrow entry/exit `fields` when `--image` is passed (`contract requires a Thumb Lean certificate extension`).
  - `c-toy/codecs` (`parse_decimal`, `fnv1a`, 2): `thumb/check.rs` rejects crossing loop intervals (`[cfg]`) and `eors`/`mul` outside the Thumb profile (`[profile]`).
  - `rust-crates` unsupported (31): 64-bit `u64`/`Option<u64>` parameters/results exceed the 32-bit single-register Thumb ABI (`unsupported:result`/`argument`).
  - `rust-toy/buffers` (3): RV64-only inline `asm!` in the fixture.
