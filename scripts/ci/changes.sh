#!/bin/bash
# Which CI jobs a pull request needs (ci.yaml, job `changes`), from the files it changes.
#
#   scripts/ci/changes.sh BASE   print code=… and lean=… for the diff BASE...HEAD
#
# code=false  every changed file is documentation (*.md, docs/** except docs/audit/, which the
#             statement audit reads): the Rust and Lean jobs are skipped.
# lean=false  nothing under lean/ or the other inputs of the Lake build changed: the jobs that
#             only test Lean modules (lean-tests) are skipped. The `lean` job itself still runs
#             when code=true (the Rust jobs need its build); with lean/ unchanged it restores
#             main's build of the same sources and lake has nothing to do.
# An empty or unreadable diff counts as a change to everything.
set -euo pipefail
base=${1:?usage: changes.sh BASE}
if ! files=$(git diff --name-only "$base"...HEAD) || [ -z "$files" ]; then
  printf 'code=true\nlean=true\n'; exit 0
fi
code=false lean=false
if printf '%s\n' "$files" | grep -qvE '(\.md$|^docs/)' || printf '%s\n' "$files" | grep -qE '^docs/audit/'; then
  code=true
fi
# The Lake build's inputs (lean/lakefile.toml: the `Examples` and `LeanExamples` srcDirs, the `deployExamples`
# input_dir) and CI itself.
if printf '%s\n' "$files" | grep -qE '^(lean/|examples/deploy/|examples/lean/|benchmarks/memory-safety/musl-rv64/lean/|\.github/|scripts/ci/)'; then
  lean=true
fi
printf 'code=%s\nlean=%s\n' "$code" "$lean"
