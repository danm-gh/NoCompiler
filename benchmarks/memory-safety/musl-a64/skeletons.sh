#!/usr/bin/env bash
# Regenerate unannotated skeletons OUT/<name>.skel.s for every function in functions.txt
# (`nocompiler typed skeleton`).
set -euo pipefail
HERE=$(cd "$(dirname "$0")" && pwd); ROOT=$(cd "$HERE/../../.." && pwd)
OUT=${1:-/tmp/musl-trial-a64-build}
NC=${NOCOMPILER:-$ROOT/target/release/nocompiler}
while read -r name src sym extra; do
  [[ -z "$name" || "$name" == \#* ]] && continue
  [ -s "$OUT/$name.text" ] && "$NC" typed skeleton "$OUT/$name.o" --function "$sym" -o "$OUT/$name.skel.s"
done < "$HERE/functions.txt"
