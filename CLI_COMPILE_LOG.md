# `nocompiler compile`: work log

Brief: `.kiro/compile-brief.md` (untracked). Branch `cli-compile` from `origin/support-arm` at 517b998,
worktree `/home/ec2-user/work/compile-wt`. Build with
`export CARGO_TARGET_DIR=/tmp/nocompiler-build/target-compile CARGO_BUILD_JOBS=4`.

## Decisions

- **D1 Where the shared logic lives: `cargo-nocompiler`, run by `nocompiler` as a sibling binary.**
  `nocompiler compile ARGS` runs `cargo-nocompiler compile ARGS` (next to the `nocompiler`
  executable, else `$NOCOMPILER_FRONTEND`, else on `PATH`) with stdio inherited and returns its
  exit code. The alternatives were (a) a library part of `cargo-nocompiler` linked into
  `nocompiler`, or (b) a new crate. Both would make `nocompiler-cli` (published to crates.io,
  released for Linux/macOS/Windows as one binary) depend on the frontend: the frontend would have
  to be published too, and the released `nocompiler` would grow the frontend's dependencies
  (`syn`, `libloading`, `serde_yaml_ng`, `tempfile`, `sha2`) for a command that needs a pinned
  nightly Rust with `rustc-dev`, clang and `llvm-tools` anyway, which the release does not ship.
  The sibling binary keeps one copy of the logic (`run` in `cargo-nocompiler`), changes nothing
  in the release or publishing, and is the way `cargo-nocompiler` already runs the checker.
  `nocompiler compile --help` is the frontend's help (the command's arguments are defined once,
  in `cargo-nocompiler`).
- **D2 `cargo nocompiler check` keeps proving.** The brief makes `compile` type-check by default.
  The alias `cargo nocompiler check ...` runs the same implementation as
  `nocompiler compile --bin ... --prove`, with its previous stdout (the `Artifacts:` line and the
  `path: proved` summary lines) and `--artifacts` semantics. Reason: the regression scripts and
  benchmark (`scripts/rust-typed-trial/*`, `nocompiler-rust-bench`) and existing users read
  `"status": "proved"` from `report.json` and exit 0 as "proved"; silently turning the alias into
  a type check would weaken what exit 0 means for them. `check-c` likewise, plus the
  deprecation line on stderr.
- **D3 Checker lookup.** Unchanged order (`--checker`, `$NOCOMPILER_TYPED`, `nocompiler-typed`
  next to the frontend), plus one fallback: when there is no `nocompiler-typed` but a
  `nocompiler` next to the frontend, run `nocompiler safe check ...` (the same command line, the
  same library). So `nocompiler` + `cargo-nocompiler` is enough for `compile`.

- **D4 Output directory.** `-o DIR` (alias `--artifacts DIR`, the old name, kept) may exist
  only if empty or marked by `.nocompiler-compile` from an earlier `compile`; then its contents
  are replaced. Reason: a reused directory must not mix stale `Proof.lean`/ledger files with a
  new run, and Cargo's `target/` inside it must not skip the capturing rustc wrapper (a fresh
  Cargo build would not rerun it and write no capture files). An unmarked non-empty directory
  is refused (exit 2) so user files are never deleted. Default: `nocompiler-out/` next to the
  first source or the `Cargo.toml` (added to `.gitignore`). The legacy aliases keep their
  semantics (`--artifacts` must not exist; default a temp dir).
- **D5 Stdout.** `compile` prints the checker's stdout of the final attempt (the LLVM-result
  fallback can run the checker twice; only the last verdicts are printed), with a Rust
  function's linker symbol replaced by the requested path at the start of a line, then
  `NAME: not checked [STATUS] (REASON)` for requested functions that never reached the checker.
  `Artifacts: DIR` goes to stderr. The aliases print what they printed before.
- **D6 Exit codes.** 0 all checked (with `--prove`: proved, or `proved_assuming` with
  `--allow-assumptions`); 1 rejected / not checked / not proved (as `safe check`: 1 when a
  function is rejected); 2 usage (clap errors, input kind, flags of the other kind, refused
  `-o`, missing frontend binary); 3 bad input (missing source or manifest, build failure, any
  frontend error, checker run without a verdict). The aliases keep 0/1/2.
- **D7 No flag renamed.** Every `check`/`check-c` flag keeps its name; `--source` is kept
  beside the positional FILE. New: FILE, `-o/--output`, `--prove`, `--target riscv64` (only
  value; clap rejects others with exit 2). `--bin`'s `required` and `--source`'s `required`
  are lifted for `compile` with `mut_arg`, so the flag definitions exist once.
- **D8 Benchmark.** `benchmarks/c/measure.py` now runs `cargo-nocompiler compile --prove -o`
  instead of the deprecated `check-c` (same report). The trial scripts under
  `scripts/clang-typed-trial/` keep calling `check-c`: they are the alias's regression tests.
- Lean: the first baseline `check-c` run (before the brief's wrapper was in mind) ran one small
  Lean proof outside `systemd-run`; every later Lean run is inside
  `systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0`, one at a time.

## Done

- `cargo-nocompiler`: `compile` (module `compile.rs`), `Mode {prove, compile}` threaded
  through `run`; checker lookup with the `nocompiler safe` fallback; check-c deprecation line;
  docs on the shared flags.
- `nocompiler compile`: forwards to `cargo-nocompiler compile` (`$NOCOMPILER_FRONTEND`,
  sibling, `PATH`).
- Tests: unit tests in `compile.rs` (input kind, `-o` rules, flags of the other kind),
  `crates/cargo-nocompiler/tests/cli.rs` (deprecation line, exit codes, help),
  `crates/nocompiler-cli/tests/compile.rs` (listing, forwarding args/exit code, missing
  frontend), `scripts/compile/check-compile.sh` end to end (in the smoke set and the CI path
  filter).
- Docs: README, docs/typed/frontend.md ("One command for source code", with the decisions),
  examples/rust-typed/README.md, skills/nocompiler/SKILL.md, docs/toolkit/MANUAL.md.

## Next steps

- When `check-c` is removed: move `scripts/clang-typed-trial/*.sh` to
  `cargo-nocompiler compile --prove -o DIR` (they read the same `report.json`).
- AArch64 for the source frontends is out of scope (brief); `--target` accepts only `riscv64`.

## Summary (2026-12-02)

Command set:

| Input | Command |
| --- | --- |
| C / C++ source | `nocompiler compile FILE.c\|.cpp\|.cc\|.cxx... --function F... [-o DIR] [--prove]` |
| Rust (Cargo) | `nocompiler compile --bin NAME --function PATH... [--manifest-path M] [-o DIR] [--prove]` |
| Rust, Cargo spelling | `cargo nocompiler check ...` = `compile --bin ... --prove` (old output, old `--artifacts`) |
| C, deprecated | `cargo nocompiler check-c ...` (works, one deprecation line on stderr) |
| Assembly / ELF | `nocompiler safe check\|prove\|link`, `equiv`, `verify` (unchanged) |

What changed for users: one `nocompiler` command for source; type check by default (seconds),
`--prove` for the kernel proof; artifacts in `-o DIR` (default `nocompiler-out/` next to the
input) with `verified.elf`, `annotated.s`, `report.json` (+ `kernel_proof_requested`), and
`Proof.lean`/`Proof.lean.certs.lean` with `--prove`; stdout is `safe check`'s per-function
lines (Rust functions under their paths) plus `not checked` lines; exit codes 0/1/2/3 as the
rest of `nocompiler`. `nocompiler compile` needs `cargo-nocompiler` next to `nocompiler` (or
`$NOCOMPILER_FRONTEND`, or `PATH`); `nocompiler-typed` is optional now (`nocompiler safe` is the
fallback checker). Existing `cargo nocompiler check` users see no change.

Test results (all with `CARGO_TARGET_DIR=/tmp/nocompiler-build/target-compile`):

- `cargo test --release -p cargo-nocompiler -p nocompiler-cli`: 30 + 2 + 4 (cli.rs) + 19 + 3
  (compile.rs) passed, 0 failed.
- `cargo clippy --release --workspace --all-targets -- -D warnings`: clean. `cargo fmt --check`:
  clean.
- `scripts/ci/typed-regressions.sh -j 1` on the smoke set (8 existing scripts + the new
  `scripts/compile/check-compile.sh`), under `systemd-run ... MemoryMax=8G`: 9 scripts, 0
  failed. `check-compile.sh` alone: all passed (14 s, includes 3 small Lean proofs).
- `benchmarks/c/measure.py` with `compile --prove` vs the old `check-c` driver: identical
  verdicts (20 proved, 1 rejected as expected), failure classes and per-run exit codes.
