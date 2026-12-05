# relibc on RV64: musl-contract cohort

This cohort checks the memory-safety contracts of the musl RV64 trial
(`benchmarks/memory-safety/musl-rv64/functions.txt`) against Redox's Rust libc. The relibc build is
pinned: commit `bae93cff6667bd74c25ff875c3e5aee815acf613`, Rust `nightly-2026-05-24`, target
`riscv64gc-unknown-redox`, release, `-C target-feature=-c,-zca`. Each proof is a closed Lean
theorem `prog_meets` over the actual linked code words. The annotations state the function
contracts, loop invariants and joins. They are not functional specifications.

## Result

| | available symbols (of 29) | distinct requested (of 31) | listed rows (of 39) |
| --- | ---: | ---: | ---: |
| musl contracts as copied | **18** | 18 | 21 |
| plus `s + n < 2^64` for memchr and memccpy | **20** | 20 | 27 |

Every proof depends only on `propext`, `Classical.choice` and `Quot.sound`. The row-level
status, image recipe and sources are in [functions.tsv](functions.tsv).

### The `s + n < 2^64` rows

The musl contract `borrow s |-> bytes[n] ro` allows a buffer that ends exactly at `2^64`.
There, the relibc word loop wraps its pointer to 0 and loads from address 0. The Rust checker
rejects [open/memchr-musl.s](open/memchr-musl.s) and [open/memccpy-musl.s](open/memccpy-musl.s)
at that back edge.

Callers never produce that state. In C, the one-past-the-end pointer `s + n` is valid and
compares greater than every element pointer (C11 6.5.6p8, 6.5.8p5). In Rust, relibc's memchr
starts with `slice::from_raw_parts(s, n)`, which requires that the range not wrap around
the address space. Rust allocations also satisfy `base + size <= usize::MAX`
(core/src/ptr/mod.rs). memccpy calls memchr first. The extra precondition only states what
the musl contract leaves out, so it does not mark a relibc bug. These rows are still counted
separately from the comparable total.

### Open rows

- strnlen: reaches Rust `unwrap_failed` on `s = 0`.
- div: reaches Rust divide-by-zero and overflow panics. The musl contracts admit those inputs.
- strlen: a finite byte borrow does not place a NUL inside its bound.
- l64a: uses a static buffer different from musl's.
- bsearch: needs a verified callback contract.
- _Exit: goes through the redox_rt process-manager ecall loop.
- malloc, fwrite: use GOT/TLS relocations the checker does not support.
- free: has no musl annotation.

`open/` keeps the current annotated sources where they exist.

## Reproduce

Requires git, rustup, `ld.lld`, `llvm-ar`, `llvm-nm` and `llvm-objcopy` (LLD 15.0.7 produced
the recorded hashes), the Lean toolchain of `lean/`, and a memory-capped runner. Each Lean
proof runs under `NC_LEAN`, which defaults to `nc-lean -t 3600 --` (8G, no swap). memcmp+bcmp
is the largest at about 6.6 GB and 6.5 minutes.

```sh
W=/path/to/scratch                                         # outside the repository
benchmarks/memory-safety/relibc-rv64/build-relibc.sh $W    # clone, build, abi-4.a, check hash
benchmarks/memory-safety/relibc-rv64/images.sh $W          # link images, check ELF-SHA256SUMS
benchmarks/memory-safety/relibc-rv64/prove.sh $W           # Rust checker + Lean, all rows
benchmarks/memory-safety/relibc-rv64/prove.sh $W labs memcmp   # selected rows
```

`abi-4.a` holds the Rust members of `librelibc.a`, sorted by name. The single C fallback
member is dropped because of its soft-float/RVC flags. `images.sh` builds three kinds of
images, all with `ld.lld --no-relax --gc-sections -u SYM -e SYM`:

- `archive:SYM` links the archive.
- `slice:SYM` links the members that define SYM and its callees.
- `text:SYM` links `.text.SYM` alone.

The hashes in [ELF-SHA256SUMS](ELF-SHA256SUMS) are the images the proofs were run on.
Generated ELFs, logs and Lean files are not committed. `prove.sh` regenerates them under
`$W/proofs`.
