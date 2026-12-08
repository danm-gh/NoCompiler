# The typed-RISC-V corpus

Shared by both checkers: the Rust checker (`crates/nocompiler-typed`, test `tests/corpus.rs`)
runs every `*.s` file here, recursively, and the Lean checker runs the same files through the
export (`lean/scripts/corpus.py`, docs/implementation/checker.md). Both must agree with the expected
verdicts.

## Format

A corpus file is a typed assembly file (syntax: docs/reference/syntax.md) with one or more
expectation lines, anywhere in the file:

```
#! expect NAME: accept
#! expect NAME: reject RULE
#! expect NAME: assumed        # an `unsafe fn` contract
#! expect NAME: external       # an `extern fn` contract
```

`#!` is an ordinary assembler comment. `#! expect-interval NAME: …` (optional) gives the verdict
under `--loops interval`, the address-interval rule kept for comparison. Every function the file checks should have a line.
`RULE` is the rule the first rejection is attributed to, one of:

- `syntax`
- `sig`
- `profile`
- `cfg`
- `stack-shape`
- `frame`
- `recursion`
- `static-data`
- `mem-bounds`
- `mem-write`
- `call-sig`
- `call-inst`
- `call-arg`
- `call-pre`
- `call-cap`
- `call-stack`
- `call-partial`
- `call-exits`
- `syscall`
- `ret-preserved`
- `ret-out`
- `ret-borrow`
- `ret-give`
- `loop-inv`
- `loop-decreases`
- `join`
- `object`

(Meanings: `profile` S1, `cfg` S2 and control falling off the end, `stack-shape` S3,
`frame` S4/the frame rules, `recursion` S5, `static-data` unsupported static data, `mem-bounds` no capability
covers a load/store or misalignment, `mem-write` a store through `ro`, `call-*` the five
steps of the call rule, `syscall` ecall, `ret-*` the return rule, `loop-inv` an edge does not
satisfy an `inv`, `loop-decreases` the measure, `join` a `join` annotation, `sig` a
malformed signature, `syntax` a parse error, `object` text versus object.)

Which rule a rejection is attributed to is part of the expectation: if a change of the checker
moves a rejection to another rule, the expectation is updated in the same commit, with the
reason in the message.

## Layout

- `note_*.s`: the examples of the design note.
- `neg_*.s`: one violation each, by rule.
- `musl/`, `musl-a64/`: musl 1.2.5 functions exactly as clang compiles them, with only
  annotations added ([musl/README.md](musl/README.md)).
- `note-trial/`: `sum`, `cobs_decode`, `write_all` and `hello` from `examples/typed/src/`, compiled
  the same way.

A rejection in `musl*/` or `note-trial/` is a finding about the rules, not a bug in the case.
Open rejections are the corpus files whose expected verdict is a rejection.

## Building and checking the compiled cases

| Cases | Build | Check against the object | Rust checker | Lean |
| --- | --- | --- | --- | --- |
| `musl/` | `MUSL_SRC=… benchmarks/memory-safety/musl-rv64/build.sh OUT` | `benchmarks/memory-safety/musl-rv64/verify.sh OUT` | `CHECKER=target/release/nocompiler-typed benchmarks/memory-safety/musl-rv64/check.sh OUT`, `link.sh` | `lean/scripts/corpus.py --link tests/typed/corpus/musl` |
| `musl-a64/` | `MUSL_SRC=… benchmarks/memory-safety/musl-a64/build.sh OUT` | `benchmarks/memory-safety/musl-a64/verify.sh OUT` | `nocompiler-typed check --target aarch64 FILE.s` | `CERTS=1 benchmarks/memory-safety/musl-a64/prove.sh OUT` |
| `note-trial/` | `benchmarks/memory-safety/c-toy/build.sh OUT` | `benchmarks/memory-safety/c-toy/annotate.sh OUT` | `benchmarks/memory-safety/c-toy/check.sh OUT` | `lean/scripts/corpus.py --link tests/typed/corpus/note-trial` |

The build scripts pin the musl source (`musl-tree.sha256`) and the compiler flags. Annotated
sources are `examples/musl/ann/*.ann`, `musl-a64/ann/*.ann` and `examples/typed/ann/*.ann`,
merged into the compiled skeletons with `nocompiler typed annotate` (docs/reference/cli.md).
