# musl 1.2.5 on AArch64: trial (WIP)

The AArch64 counterpart of the RISC-V musl trial. Scripts: `scripts/musl-trial-a64/`
(`build.sh` pins the source and flags, `skeleton.py` makes the re-assemblable skeleton,
`verify.sh` ties each annotated file to the compiled bytes, `prove.sh` proves the accepted
functions in Lean, each in its own 12 GB memory scope). Files and `expected.tsv`:
`tests/typed/corpus/musl-a64/`.

Flags: `clang 15.0.7 --target=aarch64-linux-musl -mgeneral-regs-only -fno-pic -fno-jump-tables -O2
-ffreestanding -fno-builtin …` (no FP/SIMD, as the RISC-V trial has no F/D/V).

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
| memchr | accept | accept | not finished: more than 12 GB (the dead path of 8 unaligned steps is checked, see below) |
| l64a | reject | accept | 9.77 s, 1.6 GB |
| _Exit | reject | reject:profile at 0xc | - |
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
`svc` (A-12), `orr` of disjoint bits (memset), `eor` alignment tests (memccpy, memmove, stpncpy),
S2 (backward edges into non-loop blocks: memcpy, memccpy, memmove, stpncpy, fwrite, bsearch),
calls through a loaded pointer (__fwritex, bsearch), contracts that read up to a NUL (a64l,
strlen). The trial added one rule (ldp/stp through a held capability).

For comparison, RISC-V memcpy-x took 653 s / 4.1 GB. memchr here is the open scale case: the
record keeps the facts of all 8 unrolled alignment steps, and the kernel check of the two edges
into the joins at 0x140/0x148 exceeds 12 GB each.

Since the table was first written: natural loops (bsearch and fwrite now reach their indirect
calls), and contradictory incoming types no longer weaken a join (a path that cannot be taken;
the Lean `edgeOk` accepts an edge whose type entails false). With that, __stpncpy is accepted:
AArch64 stores need no alignment, so the `eor` alignment test of the C needs no rule. An
intermediate version dropped such edges altogether (no type at their targets); memchr then
proved in 239 s / 8.3 GB and __stpncpy in 191 s / 7.2 GB, but the random Rust/Lean agreement
test found a contradiction Lean's search cannot refute (`cmp` of two constants through 2^64
representatives), so the edges are kept and only the joins skip them.
