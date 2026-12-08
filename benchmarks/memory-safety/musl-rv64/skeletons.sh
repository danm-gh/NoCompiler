#!/usr/bin/env bash
# Regenerate unannotated skeletons OUT/<name>.skel.s for every function in functions.txt
# (`nocompiler typed skeleton`). The annotated files in examples/musl/ are these plus the
# lines of examples/musl/ann/<name>.ann (`nocompiler typed annotate`).
set -euo pipefail
HERE=$(cd "$(dirname "$0")" && pwd); ROOT=$(cd "$HERE/../../.." && pwd)
OUT=${1:-/mnt/scratch/ec2-user/musl-trial-build}
NC=${NOCOMPILER:-$ROOT/target/release/nocompiler}
while read -r name src sym extra; do
  [[ -z "$name" || "$name" == \#* ]] && continue
  [ -f "$OUT/$name.o" ] && "$NC" typed skeleton "$OUT/$name.o" --function "$sym" -o "$OUT/$name.skel.s"
done < "$HERE/functions.txt"
