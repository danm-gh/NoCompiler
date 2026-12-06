#!/usr/bin/env bash
# AArch64 equivalence on Fiat-Crypto field multiplication (examples/rel/a64/fiat, clang 15;
# examples/rel/a64/gen.sh): the same C at different levels and CPU models must be proved
# equivalent (`nocompiler equiv prove`, the general checker: straight-line code, no
# certificate), broken variants must be rejected. The RISC-V counterpart is fiat.sh.
#
#   crates/nocompiler-rel/tests/a64-fiat.sh [--kernel] [FILTER]
#
# Straight-line pairs go to the shared-graph checker (A64/Rel/Dag*.lean), the rest (the broken
# variants it rejects) to the general one. With --kernel, sh13's -O0 is left out: its kernel
# proof goes over 12 GB (161 stack stores; docs/specification/equivalence.md).
# Budgets: each Lean run REL_CASE_SECS (default 300), memory REL_MEM (default 8G). Exit 1 on
# any mismatch.
set -u
ROOT=$(cd "$(dirname "$0")/../../.." && pwd)
TARGET=${CARGO_TARGET_DIR:-$ROOT/target}
(cd "$ROOT" && cargo build --release -q -p nocompiler-rel) || exit 2
BIN=$TARGET/release/nocompiler-rel
command -v jq > /dev/null || { echo "a64-fiat: jq is missing" >&2; exit 2; }
MODE=()
if [ "${1:-}" = --kernel ]; then MODE=(--kernel); shift; fi
FILTER=${1:-}
CASE=${REL_CASE_SECS:-300}
cd "$ROOT/examples/rel/a64/fiat" || exit 2
ok=0
bad=0
# mul25519's precondition: the output buffer misses both inputs and the stack (`--region`, the
# shared-graph checker's disjoint regions; the stack below sp is added); the inputs may alias
FP=(--outs "" --region x0:0:40 --region x1:0:40:ro --region x2:0:40:ro)
MP=(--outs "" --region x0:0:16 --region x1:0:16:ro --region x2:0:16:ro)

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

# Fiat's carry_mul (128-bit products: mul, umulh, adds/adc), its carry chain split off
# (fast25519.c) and the pre-shifted form without 128-bit additions (sh13.c, extr). -O1, -O3 and
# -Os are -O2's code but for sh13's -O3 (examples/rel/a64/gen.sh drops the copies).
run accept mul25519 w25519_O2.s w25519_a53.s "${FP[@]}"
run accept mul25519 w25519_O2.s w25519_n1.s "${FP[@]}"
run accept mul25519 w25519_a53.s w25519_n1.s "${FP[@]}"
run accept mul25519 fast25519_O2.s fast25519_a53.s "${FP[@]}"
run accept mul25519 fast25519_O2.s fast25519_n1.s "${FP[@]}"
run accept mul25519 sh13_O2.s sh13_O3.s "${FP[@]}"
run accept mul25519 sh13_O2.s sh13_a53.s "${FP[@]}"
run accept mul25519 sh13_O2.s sh13_n1.s "${FP[@]}"
[ ${#MODE[@]} -eq 0 ] && run accept mul25519 sh13_O0.s sh13_O2.s "${FP[@]}"
# -O0 calls fiat_25519_carry_mul (followed as part of the function)
run accept mul25519 w25519_O0.s w25519_O2.s "${FP[@]}"
run accept mul25519 fast25519_O0.s fast25519_O2.s "${FP[@]}"
# broken on purpose (bad1.c: column 1 adds H0 instead of the carry q0; bad2.c: a shift by 50)
run reject mul25519 sh13_O2.s bad1_O2.s "${FP[@]}"
run reject mul25519 sh13_O2.s bad2_O2.s "${FP[@]}"
# two-limb products and high halves
for l in O2:a53 O2:n1 O0:O2; do
    a=${l%%:*} b=${l##*:}
    run accept mul2 mul_$a.s mul_$b.s "${MP[@]}"
    run accept mulhi mul_$a.s mul_$b.s --outs x0
    run accept madd3 mul_$a.s mul_$b.s --outs x0
done
# different functions: the high half against the high half xor the low half plus c
run reject mulhi:madd3 mul_O2.s mul_O2.s --outs x0

echo "a64-fiat: $ok ok, $bad failed"
[ "$bad" -eq 0 ]
