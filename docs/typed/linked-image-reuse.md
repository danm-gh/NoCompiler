# Linked image proof reuse

`nocompiler equiv check --json` includes a diagnostic candidate report for
same-offset RV64 windows. Each row gives the two PCs, exact encoding identity
at a shared PC, and a candidate or unresolved obligation. A branch candidate
requires matching test operands and matching offsets within the two declared
windows for both the taken and fallthrough edges. Loads, stores, system
operations, PC-relative values, and transfers need further evidence. This
report does not change the checker verdict or confer Lean proof status.

`nocompiler safe image-proof` emits exact-word binding lemmas as before. For
each executable range, section and executable `PT_LOAD` bytes must agree.
For regular RV64 conditional branches and AArch64 `B.cond`, it emits
`linked_branch_*` lemmas. These require a proof of both edges against a supplied
address correspondence. The Lean `Corresponds.step` theorems reuse the paired
permission-checked branch steps when the compared inputs agree. A correspondence
can map a taken target independently of the fallthrough address.

For a regular RV64 `AUIPC` immediately followed by a load through its result,
the generator resolves the link-time effective address and emits
`linked_data_address_*` plus a separate exact load decode. It records literal
data only if all requested bytes are backed by one readable, non-writable
`PT_LOAD`. `LinkedData.pairedLoad` requires the referenced bytes to hold at
runtime, both effective addresses, load alignment, and both read permissions.

For regular RV64 direct calls, generated `linked_jal_*` and
`linked_auipc_jalr_*` lemmas derive the target and return PC from exact
instructions. `linked_addi_*` derives writes to ABI argument registers.
Callee entry permissions and return behavior remain separate proof obligations.

The first reusable memcpy implementation is the regular RV64 four-byte leaf
`lwu t0, 0(a1)`, `sw t0, 0(a0)`, `ret`. The generator emits
`linked_memcpy_word_*` only for this implementation. The theorem checks exact
decodes and requires `a2 = 4`, permissions, alignment and a valid return
address. It proves the copied word, the memory frame and preservation of
registers other than `t0`. The two independently linked fixture callers set
`a2` themselves and enter the leaf by their linked transfer, one using `jal` and one using `auipc; jalr`. Both use the existing
`Rel.reach_of_call` for composition.

The mixed-width libc memcpy paths in the measured workloads need separate
contracts. The branch and data results cover supported instructions and
observations in isolation. Whole-ELF proof reuse still needs automatic edge
and data mapping beyond same offsets, and instantiation of caller permissions
and entry invariants from the enclosing program.

## Replay

Build the CLI and Lean library. From `lean/`, run
`scripts/replay_linked_runtime.sh /path/to/nocompiler` with Clang and LLD
available. The script assembles two regular RV64 executables, extracts each
image certificate and replays each caller proof. It leaves the project
sources unchanged. The fixture has one hand-written caller derivation
parameterized by its two link layouts and one reusable implementation
theorem.

Negative checks in `RelTests/LinkedBranch.lean` and
`RelTests/LinkedRuntime.lean` cover a changed branch edge, changed data,
missing write permission, wrong input size and a different implementation.
Rust unit tests cover mismatched branch edges and writable, ambiguous or
partially file-backed ELF ranges.

With Lean 4.35.0, two Lean threads and a 4 GiB cgroup, the independently linked
caller checks took 0.26 and 0.27 seconds with at most 584,976 KiB peak RSS.
The generated image checks took 0.39 and 0.46 seconds with at most 633,480 KiB
peak RSS. These are replay times for this scope. The earlier checker did not
provide a theorem of this exact scope for a timing comparison.

The existing measured ELF pairs were also replayed without rebuilding them.
Person RV64 used the packing-loop window at `0x8de64` in the two packed-dot
variants. Micro Speech RV64 used the allocator buffer lookup at
`0x62e2c` and `0xacba0`. AArch64 Keyword used the SVDF branch at
`0x253b54` in both images. The six generated images took 3.78 seconds total
with at most 710,000 KiB peak RSS. Three explicitly mapped branch facts at
`0x8de88`, `0x62e3c`/`0xacbb0` and `0x253b54` replayed in 0.22 seconds
with 549,764 KiB peak RSS. These regressions concern the selected windows
and do not complete any benchmark's end-to-end proof. The generated
RV64 argument writes and direct transfers at Person `0x8dec4` and Micro
Speech `0x6cc70` replayed in 0.33 and 0.32 seconds with at most 603,684 KiB
peak RSS. These facts cover the actual setup instructions and call targets.
