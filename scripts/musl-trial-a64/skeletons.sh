#!/usr/bin/env bash
# Regenerate unannotated skeletons OUT/<name>.skel.s for every function in functions.txt.
set -euo pipefail
HERE=$(cd "$(dirname "$0")" && pwd); OUT=${1:-/tmp/musl-trial-a64-build}
while read -r name src sym extra; do
  [[ -z "$name" || "$name" == \#* ]] && continue
  [ -s "$OUT/$name.text" ] && python3 "$HERE/skeleton.py" "$OUT/$name.dis" "$sym" "$OUT/$name.o" > "$OUT/$name.skel.s"
done < "$HERE/functions.txt"
