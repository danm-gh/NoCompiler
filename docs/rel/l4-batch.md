# RV64 C1 ELF-to-L4 evaluation

The cohort is all 78 pairs in the RV64 `c1-*/pairs.json` manifests, including
54 labeled equivalent and 24 semantic negatives. Each pair is assembled and
linked as static RV64 ELF. The left image has an entry point that calls the
selected function and then issues an exit syscall. The compact layout reuses
`examples/deploy/layout.ld`. It links the left function with this caller and
retains its full translation unit if it has unresolved external references.
The replacement region is
the larger of the two function sizes. Unreachable `nop`s after the terminal
transfer fill the smaller function to that size. The runner
checks that rewriting numeric labels for the typed checker preserves the
candidate's linked instruction bytes. It applies the same byte comparison to
assembler expansions of wide `li` pseudos. A conventional fixed frame and
its directly addressed 8-byte slots are recognized from the source under
the manifest's stack bound.

The runner derives typed entry constraints, byte borrows, and stack bounds
from the corpus manifests. Output binders are existential. It preserves the
L4 generator's full-register observation and zero unobserved stack zone, so a
C1 equivalence label under the manifest's ABI observations is insufficient on
its own. The generated `l4_contracts` theorem retains the input contracts
described in [replacement §18](replacement.md#18-generating-an-l4-instance-nocompiler-rel-l4).

Run from the repository root with Clang, LLD and LLVM binutils on `PATH`:

```sh
cargo build --release -p nocompiler-rel -p nocompiler-typed --bins
LEAN_NUM_THREADS=1 python3 benchmarks/equivalence/tools/run_l4_batch.py \
  --rel target/release/nocompiler-rel --work /tmp/c1-l4 --infer rust --timeout 180
```

`results.json` records the outcome of each pair. Each pair's work directory
retains the linked images and diagnostics. Generated Lean sources live in
`lean/L4Gen/C1BatchNNN`. A pass requires the generated `Main` module to build
with the kernel under the 8 GiB `nc-lean` cap and its theorem to use only
standard Lean axioms.

## Outcomes

**2 of 78 pairs passed from linked ELF to kernel-checked L4** (2/54 labeled equivalent and 0/24 semantic negatives). Both original-side and candidate-side translation units linked for all 78 pairs. Ten of the candidates require their translation unit's helper or table and could not be linked as isolated replacement regions.

| First outcome | Equivalent | Semantic negative | Total |
|---|---:|---:|---:|
| Proved | 2 | 0 | 2 |
| Candidate references helper | 2 | 1 | 3 |
| Candidate references table | 4 | 3 | 7 |
| Lean entry precondition | 1 | 0 | 1 |
| Lean footprint restriction | 3 | 0 | 3 |
| Missing loop invariant | 14 | 5 | 19 |
| Original call needs disassembly/link support | 2 | 0 | 2 |
| Typed checker rejection | 1 | 1 | 2 |
| Manifest alias contract | 0 | 2 | 2 |
| Relational checker rejection | 7 | 7 | 14 |
| Sampled divergence | 16 | 5 | 21 |
| Unsupported certificate table | 2 | 0 | 2 |
| **Total** | **54** | **24** | **78** |

The Rust sampler found differences beyond the C1 manifests' ABI observations.
In the sample for `arith-reassoc`, for example, `a0` matches and `a4` and
`a5` differ. `regalloc-spill` changes stack bytes that L4 observes at zone
zero. A relational checker rejection records an unverified certificate, and
some of those cases may require stronger inference.

A separate run with the Lean proposer (`--infer lean`) left the three
selected cases unchanged. `arith-madd32` and `isel-zext` stopped at the
relational checker. `control-ifconv` reached the nonempty agreement-table
restriction again.

## Per-pair results

IDs below omit the `rv64-c1-` prefix.

| Pair | Manifest label | First outcome | Diagnostic |
|---|---|---|---|
| `arith-constfold` | equivalent | Proved | L4Gen.C1Batch001.Main.l4_contracts |
| `arith-mul10` | equivalent | Relational checker rejection | entry: left end return, right end return: both return; differing result registers [11]; memory equal: true; x11: left 10 right a1; path [] |
| `arith-mul10-bad` | semantic-negative | Sampled divergence | sample differs in x10, x11 |
| `arith-reassoc` | equivalent | Sampled divergence | sample differs in x14, x15 |
| `arith-andnot` | equivalent | Relational checker rejection | entry: left end return, right end return: both return; differing result registers [10, 12]; memory equal: true; x10: left a0 - (a0 & a1) right andn(a0, a1); x12: left a0 & a1 ri… |
| `arith-udiv7` | equivalent | Relational checker rejection | entry: left end return, right end return: both return; differing result registers [10, 11]; memory equal: true; x10: left divu(a0, 7) right srli(mulhu(a0, 0x2492492492492493) + … |
| `arith-udiv7-bad` | semantic-negative | Relational checker rejection | entry: left end return, right end return: both return; differing result registers [10, 11]; memory equal: true; x10: left divu(a0, 7) right mulhu(a0, 0x2492492492492493); x11: l… |
| `arith-sdiv4` | equivalent | Sampled divergence | sample differs in x11 |
| `arith-sdiv4-bad` | semantic-negative | Relational checker rejection | entry: left end return, right end return: both return; differing result registers [10, 11]; memory equal: true; x10: left div(a0, 4) right srai(a0, 2); x11: left 4 right a1; pat… |
| `arith-abs` | equivalent | Relational checker rejection | entry: left end return, right end return: both return; differing result registers [10, 11]; memory equal: true; x10: left a0 right (a0 ^ srai(a0, 63)) - srai(a0, 63); x11: left … |
| `arith-abs-max` | equivalent | Sampled divergence | sample differs in x11 |
| `arith-abs-bad` | semantic-negative | Relational checker rejection | entry: left end return, right end return: both return; differing result registers [10, 11]; memory equal: true; x10: left a0 right a0 ^ srai(a0, 63); x11: left a1 right srai(a0,… |
| `arith-addw` | equivalent | Lean entry precondition | freePre fnL.sig = true |
| `arith-madd32` | equivalent | Relational checker rejection | entry: left end return, right end return: both return; differing result registers [10]; memory equal: true; x10: left addw(a2 + mulw(a0, a1), 0) right addw(a2 + a0 * a1, 0); pat… |
| `arith-madd32-bad` | semantic-negative | Relational checker rejection | entry: left end return, right end return: both return; differing result registers [10]; memory equal: true; x10: left addw(a2 + mulw(a0, a1), 0) right a2 + a0 * a1; path [] |
| `arith-mulh` | equivalent | Sampled divergence | sample differs in x12, x13, x14 |
| `arith-mulh-bad` | semantic-negative | Relational checker rejection | entry: left end return, right end return: both return; differing result registers [10, 12, 13]; memory equal: true; x10: left mulh(a0, a1) right (-1) * (a1 & srai(a0, 63)) + mul… |
| `calls-inline` | equivalent | Original call needs disassembly/link support | left: [static-data] auipc without %pcrel_hi(symbol): pc-relative values are not typed |
| `calls-inline-bad` | semantic-negative | Candidate references helper | ld.lld: error: undefined symbol: helper |
| `calls-tail` | equivalent | Candidate references helper | ld.lld: error: undefined symbol: helper |
| `calls-outline` | equivalent | Candidate references helper | ld.lld: error: undefined symbol: helper |
| `calls-twice` | equivalent | Original call needs disassembly/link support | left: [static-data] auipc without %pcrel_hi(symbol): pc-relative values are not typed |
| `calls-frame` | equivalent | Sampled divergence | Sampled final memory differs |
| `control-ifconv` | equivalent | Unsupported certificate table | the region certificate has an agreement table: not supported |
| `control-ifconv-bad` | semantic-negative | Relational checker rejection | entry: left end return, right end return: both return; differing result registers [10]; memory equal: true; x10: left a0 right ite(a0 <u a1, a1, a0); path [a1 <s a0=true] |
| `control-reorder` | equivalent | Proved | L4Gen.C1Batch026.Main.l4_contracts |
| `control-taildup` | equivalent | Sampled divergence | sample differs in x5 |
| `control-sign` | equivalent | Relational checker rejection | entry: left end return, right end return: both return; differing result registers [10, 11]; memory equal: true; x10: left 1 right 1 \| srai(a0, 63); x11: left a1 right 1; path [… |
| `control-sign-bad` | semantic-negative | Relational checker rejection | entry: left end return, right end return: both return; differing result registers [11]; memory equal: true; x11: left a1 right 1; path [0 <s a0=true] |
| `control-switch-jt` | equivalent | Candidate references table | <unknown>:0: error: Undefined temporary symbol .Ljt |
| `control-switch-lut` | equivalent | Candidate references table | <unknown>:0: error: Undefined temporary symbol .Llut |
| `control-switch-bad` | semantic-negative | Candidate references table | <unknown>:0: error: Undefined temporary symbol .Llut |
| `isel-shadd` | equivalent | Lean footprint restriction | noFpR fnR = true |
| `isel-rot` | equivalent | Sampled divergence | sample differs in x5 |
| `isel-rot-bad` | semantic-negative | Sampled divergence | sample differs in x10, x5 |
| `isel-bswap` | equivalent | Sampled divergence | sample differs in x11, x5 |
| `isel-zext` | equivalent | Relational checker rejection | entry: left end return, right end return: both return; differing result registers [10]; memory equal: true; x10: left srli(2**32 * a0, 32) right adduw(a0, 0); path [] |
| `isel-popcnt` | equivalent | Missing loop invariant | left: [cfg] back edge (to a dominating label) without an 'inv' annotation |
| `isel-popcnt-tab` | equivalent | Candidate references table | <unknown>:0: error: Undefined temporary symbol .Lpop |
| `isel-popcnt-tabbad` | semantic-negative | Candidate references table | <unknown>:0: error: Undefined temporary symbol .Lpopbad |
| `isel-clz` | equivalent | Missing loop invariant | left: [cfg] back edge (to a dominating label) without an 'inv' annotation |
| `isel-crc-tab` | equivalent | Candidate references table | <unknown>:0: error: Undefined temporary symbol .Lcrc |
| `isel-crc-tabbad` | semantic-negative | Candidate references table | <unknown>:0: error: Undefined temporary symbol .Lcrcbad |
| `isel-satadd` | equivalent | Sampled divergence | sample differs in x11, x12, x5, x6 |
| `loops-rotate` | equivalent | Missing loop invariant | left: [cfg] back edge (to a dominating label) without an 'inv' annotation |
| `loops-endptr` | equivalent | Missing loop invariant | left: [cfg] back edge (to a dominating label) without an 'inv' annotation |
| `loops-bound-bad` | semantic-negative | Missing loop invariant | left: [cfg] back edge (to a dominating label) without an 'inv' annotation |
| `loops-unroll2` | equivalent | Missing loop invariant | left: [cfg] back edge (to a dominating label) without an 'inv' annotation |
| `loops-unroll2-nopre` | semantic-negative | Missing loop invariant | left: [cfg] back edge (to a dominating label) without an 'inv' annotation |
| `loops-unroll4` | equivalent | Missing loop invariant | left: [cfg] back edge (to a dominating label) without an 'inv' annotation |
| `loops-licm` | equivalent | Missing loop invariant | left: [cfg] back edge (to a dominating label) without an 'inv' annotation |
| `loops-ivsr` | equivalent | Missing loop invariant | left: [cfg] back edge (to a dominating label) without an 'inv' annotation |
| `loops-gauss` | equivalent | Missing loop invariant | left: [cfg] back edge (to a dominating label) without an 'inv' annotation |
| `loops-fuse` | equivalent | Missing loop invariant | left: [cfg] back edge (to a dominating label) without an 'inv' annotation |
| `loops-fission` | equivalent | Missing loop invariant | left: [cfg] back edge (to a dominating label) without an 'inv' annotation |
| `loops-fuse-bad` | semantic-negative | Missing loop invariant | left: [cfg] back edge (to a dominating label) without an 'inv' annotation |
| `memory-storeswap` | equivalent | Lean footprint restriction | noFpR fnR = true |
| `memory-storeptr` | equivalent | Unsupported certificate table | the region certificate has an agreement table: not supported |
| `memory-storeptr-alias` | semantic-negative | Manifest alias contract | manifest permits writable aliasing; separate typed borrows would strengthen it |
| `memory-forward` | equivalent | Lean footprint restriction | noFpR fnR = true |
| `memory-rle` | equivalent | Sampled divergence | sample differs in x12 |
| `memory-reuse` | equivalent | Sampled divergence | sample differs in x14 |
| `memory-reuse-alias` | semantic-negative | Manifest alias contract | manifest permits writable aliasing; separate typed borrows would strengthen it |
| `memory-storemerge` | equivalent | Sampled divergence | sample differs in x5 |
| `memory-storemerge-bad` | semantic-negative | Sampled divergence | sample differs in x5 |
| `memory-loadwiden` | equivalent | Sampled divergence | sample differs in x11, x12 |
| `memory-loadwiden-bad` | semantic-negative | Sampled divergence | sample differs in x10, x11, x12 |
| `memory-frame` | equivalent | Typed checker rejection | left: [stack-shape] sp moves but the signature declares no 'frame' (I8) |
| `memory-copy8` | equivalent | Missing loop invariant | left: [cfg] back edge (to a dominating label) without an 'inv' annotation |
| `memory-copy8-nopre` | semantic-negative | Missing loop invariant | left: [cfg] back edge (to a dominating label) without an 'inv' annotation |
| `regalloc-rename` | equivalent | Sampled divergence | sample differs in x12, x13, x5, x6 |
| `regalloc-rename-bad` | semantic-negative | Sampled divergence | sample differs in x10, x12, x13, x5, x6 |
| `regalloc-spill` | equivalent | Sampled divergence | Sampled final memory differs |
| `regalloc-calleesaved` | equivalent | Sampled divergence | sample differs in x12 |
| `regalloc-calleesaved-bad` | semantic-negative | Typed checker rejection | right: [ret-preserved] s1 is 8*in_a0, not its entry value |
| `regalloc-loopregs` | equivalent | Missing loop invariant | left: [cfg] back edge (to a dominating label) without an 'inv' annotation |
| `regalloc-loopspill` | equivalent | Missing loop invariant | left: [cfg] back edge (to a dominating label) without an 'inv' annotation |
| `regalloc-loopspill-bad` | semantic-negative | Missing loop invariant | left: [cfg] back edge (to a dominating label) without an 'inv' annotation |
