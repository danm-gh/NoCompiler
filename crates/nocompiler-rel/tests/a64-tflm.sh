#!/usr/bin/env bash
# AArch64 equivalence on TFLite Micro's requantization (RoundingDivideByPOT,
# MultiplyByQuantizedMultiplier) and libfixmath's fix16_mul (examples/rel/a64/tflm, clang 15;
# examples/rel/a64/gen.sh): the same C at different levels and CPU models must be proved
# equivalent (`nocompiler equiv prove`, the general checker: forward branches, no loops),
# broken variants must be rejected. The RISC-V counterpart is tflm.sh.
#
#   crates/nocompiler-rel/tests/a64-tflm.sh [--kernel] [FILTER]
#
# The result is x0 (the int32 in w0, zero-extended by the 32-bit operations on both sides).
# Budgets: each Lean run REL_CASE_SECS (default 300), memory REL_MEM (default 8G). Exit 1 on
# any mismatch.
set -u
ROOT=$(cd "$(dirname "$0")/../../.." && pwd)
TARGET=${CARGO_TARGET_DIR:-$ROOT/target}
(cd "$ROOT" && cargo build --release -q -p nocompiler-rel) || exit 2
BIN=$TARGET/release/nocompiler-rel
command -v jq > /dev/null || { echo "a64-tflm: jq is missing" >&2; exit 2; }
MODE=()
if [ "${1:-}" = --kernel ]; then MODE=(--kernel); shift; fi
FILTER=${1:-}
CASE=${REL_CASE_SECS:-120}
cd "$ROOT/examples/rel/a64/tflm" || exit 2
ok=0
bad=0
# run EXPECT FN LEFT RIGHT FLAGS...: FN of both files (FN as `L:R` for two different functions)
run() {
    local expect=$1 fn=$2 l=$3 r=$4
    shift 4
    local fl=${fn%%:*} fr=${fn##*:}
    local name="${l}:${fl} ~ ${r}:${fr}"
    case "$name" in *"$FILTER"*) ;; *) return ;; esac
    local t0=$SECONDS j v p got
    j=$(REL_TIMEOUT=$CASE timeout $((CASE * 3)) "$BIN" prove "$l:$fl" "$r:$fr" --prove "${MODE[@]}" "$@" \
        2> /dev/null | tail -1)
    v=$(printf '%s' "$j" | jq -r '.verdict // "none"' 2> /dev/null)
    p=$(printf '%s' "$j" | jq -r '.proof // "-"' 2> /dev/null)
    got=$v
    if [ "$v" = accept ] && [ "$p" != partial ]; then got="accept-unproved"; fi
    if [ "$got" = "$expect" ]; then
        ok=$((ok + 1))
        echo "ok   $name: $got ($p, $((SECONDS - t0)) s)"
    else
        bad=$((bad + 1))
        echo "FAIL $name: expected $expect, got $got: $(printf '%s' "$j" | jq -c '.why[0] // .error' 2> /dev/null | cut -c1-200)"
    fi
}

RD=rounding_divide_by_pot
RQ=MultiplyByQuantizedMultiplier
FX=fix16_mul
# -O1, -O3 and -Os are -O2's code but for fix16_mul's -Os (examples/rel/a64/gen.sh drops the
# copies); fix16_mul's a53 and n1 are the same code
for l in O2:a53 O2:n1 a53:n1; do
    run accept $RD rdpot_${l%%:*}.s rdpot_${l##*:}.s --outs x0
    run accept $RQ requant_${l%%:*}.s requant_${l##*:}.s --outs x0
done
run accept $FX fix16_mul_O2.s fix16_mul_Os.s --outs x0
run accept $FX fix16_mul_O2.s fix16_mul_a53.s --outs x0
run accept $FX fix16_mul_Os.s fix16_mul_a53.s --outs x0
# -O0 (the 32-bit masks of its stack reloads; `(1 << k) - 1` against `~(-1 << k)`)
run accept $RD rdpot_O0.s rdpot_O2.s --outs x0
run accept $FX fix16_mul_O0.s fix16_mul_O2.s --outs x0
# broken on purpose: `>=` for `>` in the rounding, the nudge's sign, the rounding of negatives
run reject $RD rdpot_O2.s rdpot_bad_O2.s --outs x0
run reject $RQ requant_O2.s requant_bad_O2.s --outs x0
run reject $FX fix16_mul_O2.s fix16_bad_O2.s --outs x0

echo "a64-tflm: $ok ok, $bad failed"
[ "$bad" -eq 0 ]
