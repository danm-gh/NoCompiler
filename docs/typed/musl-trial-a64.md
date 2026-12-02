# musl 1.2.5 on AArch64: trial (WIP)

The AArch64 counterpart of the RISC-V musl trial. Scripts: `scripts/musl-trial-a64/`
(`build.sh` pins the source and flags; `skeletons.sh` makes the re-assemblable skeletons with
`nocompiler safe skeleton`; `verify.sh` checks each annotated file against the compiled object
with `nocompiler safe verify-text --ann` (the file is the skeleton annotated by
`nocompiler safe annotate`, with the object's bytes, relocations and data; see
[skeleton.md](skeleton.md)); `prove.sh` proves the accepted functions in Lean, each in
its own 12 GB memory scope). Files and `expected.tsv`:
`tests/typed/corpus/musl-a64/`.

Flags: `clang 15.0.7 --target=aarch64-linux-musl -mgeneral-regs-only -fno-pic -fno-jump-tables -O2
-ffreestanding -fno-builtin …` (no FP/SIMD, as the RISC-V trial has no F/D/V).
The source is musl.libc.org's 1.2.5 tarball, checked against the RISC-V trial's tree hash; the
AArch64 tree's hash is `scripts/musl-trial-a64/musl-tree.sha256`. The function list is the
RISC-V one without its RISC-V-only `-mllvm` variants (31 functions); musl's hand-written
`src/string/aarch64/*.S` are not used, the C is checked. Predictions were written into the `.ann`
files after reading the compiled code and before running the checker (the RISC-V trial predicted
before compiling).

| function | predicted | result | Lean (`--prove --certs`) |
| --- | --- | --- | --- |
| labs | accept | accept | 1.01 s, 0.6 GB |
| memcmp | accept | accept | 2.50 s, 0.6 GB |
| bcmp | accept | accept | 1.00 s, 0.6 GB |
| __memrchr | accept | accept | 2.11 s, 0.6 GB |
| strnlen | accept | accept | 2.28 s, 0.6 GB |
| swab | accept | accept | 3.38 s, 0.7 GB |
| bzero | accept | accept | 1.17 s, 0.6 GB |
| wmemcmp | accept | accept | 3.17 s, 0.7 GB |
| wmemchr | accept | accept | 2.24 s, 0.6 GB |
| strncpy | accept | accept | 1.62 s, 0.6 GB |
| strncmp | accept | accept | 5.61 s, 0.8 GB |
| ffsl | accept | accept | 1.19 s, 0.6 GB |
| div | accept | accept | 1.21 s, 0.6 GB |
| memchr | accept | accept | 298.7 s, 13.0 GB max RSS (inside the 12 GB cgroup limit; see below) |
| l64a | reject | accept | 9.77 s, 1.6 GB |
| _Exit | reject | accept (since A-12) | 0.43 s, 0.6 GB |
| __towrite | reject | accept | 2.85 s, 0.7 GB |
| bsearch | reject | reject:call-sig at 0x44 | - |
| wmemcpy | reject | accept | 8.22 s, 0.9 GB |
| wmemset | reject | accept | 5.37 s, 0.8 GB |
| memset | reject | reject:loop-inv at 0xe4 | - |
| memcpy | reject | reject:loop-inv at 0x10c | - |
| memccpy | reject | reject:loop-inv at 0x30 | - |
| memmove | reject | reject:loop-inv at 0x48 | - |
| __stpncpy | reject | accept | 400 s, 12.1 GB |
| strlen | not expressible | reject:mem-bounds at 0xc | - |
| fwrite | reject | reject:call-sig at 0x78 | - |
| __fwritex | reject profile | reject:profile at 0x54 | - |
| a64l | not expressible | reject:call-sig at 0x1c | - |
| malloc | contract | contract | - |
| free | contract | contract | - |

Notes per function are in `expected.tsv` and in each file's header. Missing rules found:
`svc` (A-12, added since), `orr` of disjoint bits (memset), `eor` alignment tests (memccpy, memmove, stpncpy),
S2 (backward edges into non-loop blocks: memcpy, memccpy, memmove, stpncpy, fwrite, bsearch),
calls through a loaded pointer (__fwritex, bsearch), contracts that read up to a NUL (a64l,
strlen). The trial added one rule (ldp/stp through a held capability).

Differences from RISC-V: memchr and l64a are accepted here and rejected there. clang unrolls
memchr's alignment loop eight times (no backward edge breaks S2), `n &&` becomes `cset`/`cbz`
(the `cset` rule keeps the case split) and word loads need no alignment; l64a needs `lsr w`,
which has a rule (RISC-V has none for `srliw`). strncmp is accepted by default here (`subs`,
`cset hs`, `cbz`); RISC-V accepts it only in a `-jump-is-expensive=false` variant. `_Exit` was
rejected until `svc` had a step (A-12, decisions.md A64-24); it is accepted now, as RISC-V accepts
`ecall`.

The trial found and fixed: pairs (`ldp`/`stp` of x/w registers) were followed only in the frame
(now also through a held capability: __towrite, wmemcpy, wmemset); AArch64 `inv`/`join` could not
name data symbols (`@sym`, l64a); contract-only files had no target (`#! target aarch64`); an
external callee missing from the image produced a broken Lean module (now reported before
`--prove`). The execution tester then found that the `extern` declarations in strncpy, bzero and
strnlen did not match their bodies (`__stpncpy` declared `stack 0`, its body uses 16; `int(n)`
where the bodies need `u64(n)`); they now match (docs/typed/decisions.md, A64-19).

Search mode (no certificates) for comparison: small functions 0.5–4 s / 0.6–0.8 GB, strncmp
23 s / 3.5 GB, l64a 81 s / 12.1 GB, memchr out of memory. With `--certs` memchr's certificates
were collected, and its points checked in 1.5–3.7 GB each except two: point 72 (`cbz x9` at 0x120
into the join at 0x140) and point 79 (`b` at 0x13c into the join at 0x148) each exceeded 12 GB
alone. The record kept 58 facts of the eight unrolled steps, including facts on variables no
longer used, because the Rust `forget` kept facts connected through shared variables (c, s,
n); entailing the join's disjunction from them was the cost.

The fix (A64-18): each of the eight steps leaves a `cset` case split, `(n − k ≡ 0 and y ≡ 0) or
(n − k ≢ 0 and y ≡ 1)`, on a value `y` whose register is overwritten. Its other facts are bounds
on `y` alone, so the split says nothing about the live values, but kept it costs a factor of 2
per split in every later entailment (2^8 cases at the joins). `forget` now drops an `or` fact
with such a dead variable, with the bounds on it, when the split has the shape `a ∧ P(y) or ¬a ∧
Q(y)` (so `∃y` of it is `a ∨ ¬a`: a split whose condition is the dead value is kept, as the
exit constraint of `o1_csel`'s `nz` needs). Point 72 went from 8 splits to 1, and memchr
proves with `--certs` in 298.7 s and 314 s in two runs (GNU time's maximum RSS 13.0 GB, which counts shared pages;
the run stayed inside the 12 GB cgroup limit).

For comparison, RISC-V memcpy-x took 653 s / 4.1 GB. Before the fix memchr was the open scale
case: the record kept the facts of all 8 unrolled alignment steps, and the kernel check of the
two edges into the joins at 0x140/0x148 exceeded 12 GB each.

Since the table was first written: natural loops (bsearch and fwrite now reach their indirect
calls), and contradictory incoming types no longer weaken a join (a path that cannot be taken;
the Lean `edgeOk` accepts an edge whose type entails false). With that, __stpncpy is accepted:
AArch64 stores need no alignment, so the `eor` alignment test of the C needs no rule. An
intermediate version dropped such edges altogether (no type at their targets); memchr then
proved in 239 s / 8.3 GB and __stpncpy in 191 s / 7.2 GB, but the random Rust/Lean agreement
test found a contradiction Lean's search cannot refute (`cmp` of two constants through 2^64
representatives), so the edges are kept and only the joins skip them.
