#!/bin/bash
# Annotates the compiled trial functions: examples/typed/ann/<f>.ann merged into the
# assembly from build.sh (clang's comments on label lines dropped, instructions unchanged),
# written to examples/typed/<f>.s. That the instructions are unchanged is checked by
# 'nocompiler-typed check examples/typed/<f>.s --object BUILD_DIR/<f>.o', see check.sh.
#   benchmarks/memory-safety/c-toy/annotate.sh [BUILD_DIR]
set -euo pipefail
cd "$(git rev-parse --show-toplevel)"
B=${1:-/mnt/scratch/$USER/typed-trial-build}
for a in examples/typed/ann/*.ann; do
  f=$(basename "$a" .ann)
  sed -E 's/^(\.?[A-Za-z_0-9.$]+:)[[:space:]]+#.*$/\1/' "$B/$f.s" > "$B/$f.skel.s"
  "${NOCOMPILER:-target/release/nocompiler}" typed annotate "$B/$f.skel.s" "$a" -o "examples/typed/$f.s"
done
echo "annotated: $(ls examples/typed/ann/*.ann | wc -l) files"
