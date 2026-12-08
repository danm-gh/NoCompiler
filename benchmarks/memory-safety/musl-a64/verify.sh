#!/usr/bin/env bash
# Check that every annotated file tests/typed/corpus/musl-a64/<name>.s is the compiled code:
# build the functions fresh (build.sh), then `nocompiler typed verify-text` against each fresh
# object: the file is exactly the skeleton annotated with ann/<name>.ann, it assembles to the
# object's bytes with the same relocations and data, and its `// <off>: <word>` comments are
# the object's words. A function without an annotated file has its skeleton checked instead.
# Usage: verify.sh [OUT]
set -euo pipefail
HERE=$(cd "$(dirname "$0")" && pwd); ROOT=$(cd "$HERE/../../.." && pwd)
OUT=${1:-/tmp/musl-trial-a64-build}
DIR="$ROOT/tests/typed/corpus/musl-a64"
NC=${NOCOMPILER:-$ROOT/target/release/nocompiler}
"$HERE/build.sh" "$OUT" > "$OUT.buildlog"
"$HERE/skeletons.sh" "$OUT"
fail=0; n=0
while read -r name src sym extra; do
  [[ -z "$name" || "$name" == \#* ]] && continue
  [ -s "$OUT/$name.text" ] || continue
  if [ -f "$DIR/$name.s" ]; then
    n=$((n+1))
    "$NC" typed verify-text "$DIR/$name.s" "$OUT/$name.o" --function "$sym" --ann "$DIR/ann/$name.ann" || fail=1
  else
    "$NC" typed verify-text "$OUT/$name.skel.s" "$OUT/$name.o" --function "$sym" || fail=1
  fi
done < "$HERE/functions.txt"
echo "$n annotated files checked"; exit $fail
