#!/usr/bin/env bash
# Check that every annotated file examples/musl/<name>.s is the compiled code, unchanged:
# build the functions fresh (build.sh, pinned source and flags), then
# `nocompiler typed verify-text` against each fresh object: the file is exactly the skeleton
# annotated with examples/musl/ann/<name>.ann, it assembles to the object's bytes with the
# same relocations and data, and its `# <off>: <word>` comments are the object's words.
# Also writes OUT/<name>.ann.o (the assembled file) for run-harness.sh.
# Usage: verify.sh [OUT]
set -euo pipefail
HERE=$(cd "$(dirname "$0")" && pwd); ROOT=$(cd "$HERE/../../.." && pwd)
OUT=${1:-/mnt/scratch/ec2-user/musl-trial-build}
NC=${NOCOMPILER:-$ROOT/target/release/nocompiler}
"$HERE/build.sh" "$OUT" > "$OUT.buildlog"
"$HERE/skeletons.sh" "$OUT"
fail=0
while read -r name src sym extra; do
  [[ -z "$name" || "$name" == \#* ]] && continue
  f="$ROOT/examples/musl/$name.s"; [ -f "$f" ] || continue
  ann=(); [ -f "$ROOT/examples/musl/ann/$name.ann" ] && ann=(--ann "$ROOT/examples/musl/ann/$name.ann")
  "$NC" typed verify-text "$f" "$OUT/$name.o" --function "$sym" "${ann[@]}" || fail=1
  clang --target=riscv64-linux-musl -march=rv64im_zba_zbb -mabi=lp64 -mno-relax -c "$f" -o "$OUT/$name.ann.o"
done < "$HERE/functions.txt"
# The corpus copies (tests/typed/corpus/musl/*.s) must be byte copies of examples/musl/*.s.
for f in "$ROOT"/examples/musl/*.s; do
  c="$ROOT/tests/typed/corpus/musl/$(basename "$f")"
  cmp -s "$f" "$c" || { echo "$(basename "$f"): corpus copy differs (cp examples/musl/*.s tests/typed/corpus/musl/)"; fail=1; }
done
for c in "$ROOT"/tests/typed/corpus/musl/*.s; do
  [ -f "$ROOT/examples/musl/$(basename "$c")" ] || { echo "$(basename "$c"): corpus copy without an example"; fail=1; }
done
exit $fail
