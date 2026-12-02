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

## Done

## Next steps
