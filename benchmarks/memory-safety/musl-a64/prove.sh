#!/usr/bin/env bash
# Prove every accepted function of tests/typed/corpus/musl-a64 in Lean on the linked image
# (`check --image --export-lean --prove [--certs]`), one file at a time, each in its own
# 12 GB memory scope, and print the wall time and peak memory of each run.
# Usage: [CERTS=1] prove.sh [OUT] [names...]
set -uo pipefail
HERE=$(cd "$(dirname "$0")" && pwd); ROOT=$(cd "$HERE/../../.." && pwd)
OUT=${1:-/tmp/musl-trial-a64-build}; shift || true
DIR="$ROOT/tests/typed/corpus/musl-a64"
BIN=${CHECKER:-$ROOT/target/release/nocompiler}
names=("$@")
[ ${#names[@]} -gt 0 ] || names=($(grep -l '^#! expect .*: accept$' "$DIR"/*.s | xargs -n1 basename | sed 's/\.s$//'))
for n in "${names[@]}"; do
  # the objects that define the file's `extern` callees are linked in (their code is in the
  # image; the proof assumes they meet their signatures)
  objs=("$OUT/$n.p.o")
  for c in $(sed -n 's/^#: extern fn \([A-Za-z_0-9]*\).*/\1/p' "$DIR/$n.s"); do
    d=$(grep -l "^	\.globl $c\$" "$DIR"/*.s | head -1)
    [ -n "$d" ] || continue
    clang --target=aarch64-unknown-elf -c "$d" -o "$OUT/$n.ext.$c.o" && objs+=("$OUT/$n.ext.$c.o")
  done
  clang --target=aarch64-unknown-elf -c "$DIR/$n.s" -o "$OUT/$n.p.o" &&
  ld.lld --entry=0 --no-relax --unresolved-symbols=ignore-all -o "$OUT/$n.elf" "${objs[@]}" || { echo "$n: link failed"; continue; }
  flags=(); [ -n "${CERTS:-}" ] && flags=(--certs)
  /usr/bin/time -f "%e s %M KB" -o "$OUT/$n.time" \
    systemd-run --user --scope -q -p MemoryMax=12G -p MemorySwapMax=0 \
    "$BIN" safe check "$DIR/$n.s" --image "$OUT/$n.elf" --export-lean "$OUT/$n.lean" --prove "${flags[@]}" \
    --lean-dir "$ROOT/lean" > "$OUT/$n.prove" 2>&1
  rc=$?
  printf '%-10s rc=%d %s | %s\n' "$n" $rc "$(cat "$OUT/$n.time" | tail -1)" "$(grep -c '^prove: ' "$OUT/$n.prove") prove lines; $(grep -v '^prove: ' "$OUT/$n.prove" | head -2 | tr '\n' ' ' | cut -c1-200)"
done
