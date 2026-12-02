# Frontend features

Details of `nocompiler compile` beyond the
[Rust integration guide](../../examples/rust-typed/README.md). Every candidate the
frontend generates is validated by the checkers; the decisions cited are in
[decisions.md](decisions.md).

## One command for source code

```sh
nocompiler compile foo.c --function foo [--function bar ...] [-o out/] [--prove]
nocompiler compile foo.cpp --function foo -o out/
nocompiler compile --bin my_app --function my_app::foo [--manifest-path Cargo.toml] -o out/
```

`compile` builds the source for RV64 (`riscv64`; `--target riscv64` is accepted, no other
target yet), generates the annotations, and type-checks the linked code with the checker of
`nocompiler safe check`. `--prove` adds the Lean kernel proof. The input kind comes from the
arguments: a `.c` file is C, a `.cpp`, `.cc` or `.cxx` file is C++ (several files are linked
into one LLVM module), and `--bin` or `--manifest-path` selects a Cargo project. Anything else,
or files together with a Cargo project, is a usage error that lists the accepted forms. A flag
of the other input kind (`--profile` for a C file, `-I` for Rust) is a usage error too.
`safe check`, `equiv` and `verify` take machine code (assembly or ELF) as before.

`-o DIR` (or `--artifacts DIR`; default `nocompiler-out/` next to the first source file or the
`Cargo.toml`) receives:

| File | Content |
| --- | --- |
| `verified.elf` | the linked RV64 ELF the checker read |
| `annotated.s` | the annotated assembly the checker read; `nocompiler safe check DIR/annotated.s --image DIR/verified.elf` checks it again |
| `report.json` | per-function results, assumptions and the build record; `kernel_proof_requested` says whether `--prove` was given |
| `contracts.s`, `contracts.json`, `entry-contracts.json` | the generated contracts and the provenance of each condition |
| `ledger.json` | the checker's ledger |
| `Proof.lean`, `Proof.lean.certs.lean` | with `--prove`: the Lean record and the proof module |

The directory also holds the compiler's intermediate files (`clang.ll`, `clang.s`,
`rustc.s`, Cargo's `target/`, ...). An existing directory must be empty or an earlier output
of `compile` (marked by a `.nocompiler-compile` file); its contents are replaced, so a run
never mixes with an earlier one. Any other directory is refused.

Stdout has the per-function lines of `safe check` (`f: checked (...)`,
`f: REJECTED FILE:LINE: [rule] ...`), with a Rust function under the path given to
`--function` instead of its linker symbol, then `f: not checked [STATUS] (REASON)` for each
requested function that did not reach the checker (`unsupported`, `entry_contract_mismatch`,
...). With `--prove` the `prove:` line of the kernel check follows. The artifact directory is
printed on stderr. Exit codes: 0 every requested function checked (with `--prove`: `proved`,
or `proved_assuming` with `--allow-assumptions`); 1 a function was rejected, not checked or
not proved; 2 bad usage; 3 bad input (an unreadable source, a failed build, a checker run
without a verdict). Every flag of the former `check` and `check-c` keeps its name; `-o`,
`--prove`, `--target` and the positional `FILE` are new.

`cargo nocompiler check ...` remains the Cargo spelling of
`nocompiler compile --bin ... --prove`, with its former output (an `Artifacts:` line and a
`path: proved` line per function) and a fresh `--artifacts` directory. `cargo nocompiler
check-c` works the same way for now and prints a deprecation line pointing to
`nocompiler compile FILE.c`.

Where the implementation lives (decided 2026-12-02):

- `nocompiler compile ARGS` runs `cargo-nocompiler compile ARGS`, found next to the
  `nocompiler` executable, else at `$NOCOMPILER_FRONTEND`, else on `PATH`. The command line
  and the implementation are defined once, in `crates/cargo-nocompiler`, and shared with
  `check` and `check-c`. Linking the frontend into `nocompiler` as a library (or a new crate)
  was the alternative; it would make the published, cross-platform `nocompiler-cli` depend on
  the frontend and its dependencies (`syn`, `libloading`, ...) for a command that needs the
  pinned nightly Rust, clang and `llvm-tools` anyway, which the release does not ship. The
  sibling binary keeps one copy of the logic and leaves the release as it is; it is also how
  the frontend already runs the checker.
- `cargo nocompiler check` keeps proving, unlike `compile`'s default: scripts, the benchmarks
  and users read exit 0 and `"status": "proved"` as a proof, and the alias must not weaken
  that silently.
- The checker is `--checker`, else `$NOCOMPILER_TYPED`, else `nocompiler-typed` next to the
  frontend, else `nocompiler safe` when only `nocompiler` is next to it (the same command
  line and library). `nocompiler` and `cargo-nocompiler` are then enough.

## Integer arguments

Integers narrower than 64 bits, including `bool`, get the register range that the
LP64 calling convention gives them: the value is extended by its own signedness to
32 bits and then sign-extended, so a `u8` is `0 <= x < 256` and a `u32` is held
sign-extended. Integer elements may be `MaybeUninit`, since a borrow grants the
bytes and says nothing about their values.

## Inferred type invariants

`--infer-type-invariants` proposes `0 <= field <= capacity` for every word field
of a struct referent against the struct's only fixed-capacity array, including an
array inside `MaybeUninit`. The checker refutes candidates: when a function fails
a return obligation on a mutable borrow, the candidates of that borrow's types are
dropped and the selection is checked again, until no candidate is refuted
(Houdini). The survivors become entry requirements and, for mutable borrows,
exit guarantees. `report.json` lists each invariant under `type_invariants` with
its source (`declared` or `candidate`), the functions that require it, and those
proved to preserve it. Constructors outside the selection are not checked, so an
invariant remains an assumption that callers establish it on entry.

## Template loop invariants

When the recurrence analysis proposes no invariant for a loop, the generator
tries templates that the checker then validates:

- a register that moves by a constant on every back edge and is the base of every
  access in the body, kept inside a slice as `base + rem` (descending) or
  `base + len - rem` (ascending), with its alignment and with registers that move
  with it at a fixed distance;
- at a join, an address register that one incoming edge holds as an offset into a
  slice, kept as `base + offset` with `0 <= offset <= len`;
- two indices of a loop that continues while `lo < hi`, kept as `lo = l` and
  `hi = l + rem` inside the slice, with `rem` as the measure.

## Calls that never return

The IR of every build records which functions LLVM marks `noreturn`, as rustc
does for functions returning `!` such as `core::panicking::panic_bounds_check`.
A linked callee with this mark and no other contract gets the assumption
`extern fn f [] out a0: int where false stack N`, with `N` set by
`--noreturn-stack` (default 4096). A call to it ends the path (decision I40), so a
function whose bounds checks call a panic can be proved. The report lists these
as `noreturn_assumptions`, and the proof is `proved_assuming`. Under the total
meaning, the assumption says that the panic ends the run by `exit`.

The proof's code image runs from the first to the last checked or assumed
function. If they lie more than 16 KiB apart, the tool links the image again with
`--symbol-ordering-file`, placing the callees first and then the checked
functions. A checked function's last call to a callee that never returns then
returns to an address outside that callee, which the Lean checker requires.

## Dependency callees

Dependency crates for the RV64 target are compiled in the checked profile, without
compressed instructions and with one codegen unit. Their assembly, IR and entry
layouts are kept. A selected function's linked callee from a dependency that has no
contract, a supported layout and an exported body is checked along with the
selection, transitively, up to 64 functions. The report lists these callees and
their results in `dependency_callees`, and the reasons for callees left out in
`dependency_callees_unsupported`, for example a `f64` argument or an enum returned
in memory.

## Failure classes

Each function that is not proved has a `failure.class` in `report.json`, built from
structured fields only: `unsupported/<code>` with the adapter's reason code
(`argument`, `result`, `not_found`, `internal_linkage`, ...), `rejected/<rule>` with
the checker's rule, and `rejected/call-sig/<kind>` with the missing callee, which is
`linked_without_contract`, `not_linked` or `declared`. The benchmark aggregates them
as `failure_classes` in `coverage.json`.

## C sources

Entry conditions can be written in the source. Clang keeps
`__attribute__((annotate("nocompiler.borrow p 8*n ro")))` and
`annotate("nocompiler.align p 8")` on a function in the IR, and the frontend
uses them as the declared contract (provenance `source-annotation`). A pointer
to a complete struct names an object of that type: its DWARF layout gives the
borrowed size and fields (provenance `c-pointee-type`), and the borrow is
read-only when LLVM proves the function does not write through it.
`--infer-type-invariants` then proposes length invariants such as
`len <= capacity` for the struct's fields and keeps those the checked functions
preserve. `contracts.json` records the provenance of every entry condition.

Some formats store their own length. `annotate("nocompiler.inband fdt 40 be32@4 total")`
says the caller lends a read-only 40-byte header at `fdt` and a read-only body
whose length `total` is the big-endian 32-bit header field at offset 4, as in a
flattened device tree. The contract gives the header byte fields `{4: u8(b0), …}`
fixed at entry and the body `bytes[16777216*b0 + 65536*b1 + 256*b2 + b3]`. The
checkers read big-endian words assembled from byte loads, shifts and ors.
`annotate("nocompiler.ensures result = 0 || (fdt <= result && result + len <= fdt + total)")`
states a return condition over the parameters and `result`. A length stored in
the data is trusted by such a contract, so an end-to-end proof comes from a
wrapper with an ordinary `nocompiler.borrow fdt n ro` contract that checks the
stored length against `n` before calling. The wrapper's own byte loads supply the
header fields it lends. Run `scripts/clang-typed-trial/check-inband.sh` for the
corpus proofs and a C example (decision I43).

The frontend builds freestanding RV64IMA/LP64 code with `-mcmodel=medany`.
Give several source files to link several translation units into one LLVM module.
Callees defined in it with a supported register ABI are checked with the
selection. `--link FILE` adds an object or archive to the image, and
`--extern-contracts FILE` assumes contracts for functions outside the checked
code, such as the C library in [examples/c-typed/libc.contracts](../../examples/c-typed/libc.contracts).
Selected entries must use a supported register ABI with up to eight integer or
pointer parameters and an integer or void result. Proofs cover the selected
linked functions under the recorded entry contracts and any external
assumptions. The [C benchmark](../../benchmarks/c/README.md) measures these rules.
