# Support matrix

What each ISA supports, by who establishes it, with the test that backs each cell. **Rust** =
the Rust checker (`safe check`, *checker-accepted*); **Lean** = the Lean checker and its
soundness theorem (`safe prove`, *kernel-checked*); **Hand** = a hand-written Lean proof reusing
the checker's result. "—" means not supported or not covered by a test; Thumb-2 is
experimental ([implementation/isa/armv7em.md](../implementation/isa/armv7em.md)).

Corpus files under `tests/typed/corpus/` run in `crates/nocompiler-typed/tests/corpus.rs`
(`corpus`); `verification.rs` is `crates/nocompiler-cli/tests/verification.rs`.

## RV64

| Feature | Rust | Lean | Hand |
| --- | --- | --- | --- |
| scalar memory | corpus `pos_store_rw.s`, `neg_store_ro.s` | `lean/TypedTests/Static.lean`, `StaticField.lean` | `benchmarks/memory-safety/musl-rv64/lean/Examples/Musl/WmemsetVerified.lean` |
| loops | corpus `note_sum.s`, `neg_loop_*.s` | `lean/TypedTests/Sum.lean` | `Examples/Musl/WmemcpyVerified.lean` (`wmemcpy_verified`) |
| calls | corpus `pos_call_part.s`; `tests/link.rs` `declarations_must_match_and_exist` | `lean/TypedTests/RV64Link.lean`; `verification.rs` `rv64_safety_proof_excludes_a_call_without_a_contract` | — |
| partial correctness | corpus `pos_partial_loop.s`, `neg_call_partial.s` | `verification.rs` `safety_oracles_rv64` (`MeetsP`) | — |
| capability transfer | corpus `pos_give_taken.s`, `neg_double_free.s`, `neg_use_after_free.s` | — | — |
| linked binary | `tests/object.rs`; `verification.rs` `linked_ranges_and_relational_reports` | `lean/RelTests/DeploymentMemoryRV64Sum.lean` | — |
| deployment (whole process) | — | `lean/RelTests/L4Main.lean`, `benchmarks/optimization/person/lean/Person/L4FastFull.lean` (`person_l4_fast_full`, not a default target) | `lean/L4Gen/Caller2Hand/Inc3.lean` (hand region proof in a generated L4 instance) |

## AArch64

| Feature | Rust | Lean | Hand |
| --- | --- | --- | --- |
| scalar memory | corpus `a64/o1_copy.s`, `a64/neg_copy_short.s` | `crates/nocompiler-typed/tests/a64_lean.rs` `a64_corpus_proves` | — |
| loops | corpus `a64/o1_sum.s`, `a64/neg_sum_measure.s` | `lean/TypedTests/A64Sum.lean` | — |
| calls | corpus `a64/o1_call_pair.s`, `a64/neg_call_pre.s` | `lean/TypedTests/A64AuditCall.lean` | — |
| partial correctness | corpus `a64/o1_partial_spin.s`, `a64/neg_spin_total.s` | `verification.rs` `safety_oracles_aarch64` (`MeetsFP`) | — |
| capability transfer | corpus `a64/o1_take_give.s`, `a64/neg_give_outside.s` | `a64_lean.rs` `a64_corpus_proves` (corpus incl. `o1_take_give.s`) | — |
| linked binary | `a64_lean.rs` `a64_object_compare` | `lean/RelTests/DeploymentMemoryA64Sum.lean` | — |
| deployment (whole process) | — | `lean/RelTests/L4MainA64.lean`, `CoupledA64.lean` | — |

## Thumb-2 (ARMv7E-M, experimental)

| Feature | Rust | Lean | Hand |
| --- | --- | --- | --- |
| scalar memory | corpus `thumb/copy_word.s`, `thumb/load_without_cap.s` | `lean/RelTests/Armv7emTyped.lean`, `Armv7emFields.lean` | — |
| loops | corpus `thumb/countdown.s`, `thumb/nondecreasing.s` | `lean/RelTests/Armv7emLoop.lean` | — |
| calls | `tests/link.rs` `thumb_direct_call_across_files`; corpus `thumb/push_call.s` | `lean/RelTests/Armv7emCall.lean` | — |
| partial correctness | corpus `thumb/partial_owned_loop.s`, `thumb/reject_total_partial_call.s` | — | — |
| capability transfer | corpus `thumb/owned_heap.s`, `thumb/borrow_cannot_be_given.s` | — | — |
| linked binary | `verification.rs` `thumb_safe_check_accept_reject_and_prove` | `verification.rs` `thumb_safe_link_exports_kernel_point_certificates` | — |
| deployment (whole process) | — | `lean/RelTests/ThumbStartup.lean`, `ThumbTypedReplacement.lean` | — |

## Equivalence and replacement

| | RV64 | AArch64 | Thumb-2 |
| --- | --- | --- | --- |
| function equivalence (Lean) | `crates/nocompiler-rel/tests/fiat.sh`, `lean/RelTests/SumTotal.lean` | `crates/nocompiler-rel/tests/a64.sh`, `lean/RelTests/A64Basic.lean` | `verification.rs` `thumb_equiv_prove_elf32_and_asm`, `lean/RelTests/Armv7emEquiv.lean` (partial: finished runs) |
| program / deployment scope (replacement) | `crates/nocompiler-rel/tests/verify.sh`, `benchmarks/optimization/person/lean/Person/L4FastFull.lean` | `lean/RelTests/VerifyL2A64.lean`, `L4MainA64.lean` | `lean/RelTests/ThumbTypedReplacement.lean` |
