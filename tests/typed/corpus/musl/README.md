# musl 1.2.5 as compiled

Copies of `examples/musl/<name>.s`: musl functions compiled by `benchmarks/memory-safety/musl-rv64/build.sh`
and annotated without changing any instruction (`benchmarks/memory-safety/musl-rv64/verify.sh`). Each file's
`#! expect` lines give its verdict, and its header explains the annotation. How to rebuild and
check them: [../README.md](../README.md).

Contracts worth knowing when reading the verdicts:

- `size_t` parameters are `u64(n)`. With `int(n)`, `n = 2^64` would be allowed and the compiled
  `sltu`/`bltu` tests would not bound `n`.
- memmove requires `0 ≤ n < 2^63`: musl's fast-path test implies disjoint ranges only below that
  bound (musl assumes objects of at most `PTRDIFF_MAX` bytes).
- strnlen, strncmp and strncpy require all `n` bytes to be readable, which is stronger than C.
  free's contract does not cover `free(NULL)`.
- l64a's buffer is lent by the signature (`borrow @l64a.s ↦ bytes[7] rw`).
- Every declaration of a callee is a verbatim copy of its definition; `benchmarks/memory-safety/musl-rv64/link.sh`
  checks this.
