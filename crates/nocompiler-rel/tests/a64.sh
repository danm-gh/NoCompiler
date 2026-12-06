#!/usr/bin/env bash
# AArch64 equivalence (`nocompiler equiv prove` on AArch64 pairs, docs/specification/equivalence.md "AArch64"): each case is
# two functions of examples/rel/a64 and the expected verdict. `accept` cases must end with a
# theorem whose axioms are the standard ones (and `native_decide`'s in native mode); `reject`
# cases must be rejected. The pairs: clang 15 at different levels and CPU models of the same C
# (src/pairs.c), hand-written rewrites, typed pairs (total equivalence from both signatures),
# -O0 against -O2 with the precondition that the buffer misses the -O0 frame, and wrong variants.
#
#   crates/nocompiler-rel/tests/a64.sh [--kernel] [FILTER]
#
# Budgets: each Lean run REL_CASE_SECS (default 120), memory REL_MEM (the driver's, default 8G).
# Exit 1 on any mismatch.
set -u
ROOT=$(cd "$(dirname "$0")/../../.." && pwd)
TARGET=${CARGO_TARGET_DIR:-$ROOT/target}
(cd "$ROOT" && cargo build --release -q -p nocompiler-rel -p nocompiler-typed) || exit 2
BIN=$TARGET/release/nocompiler-rel
export NOCOMPILER_TYPED=$TARGET/release/nocompiler-typed
command -v jq > /dev/null || { echo "a64: jq is missing" >&2; exit 2; }
MODE=()
if [ "${1:-}" = --kernel ]; then MODE=(--kernel); shift; fi
FILTER=${1:-}
CASE=${REL_CASE_SECS:-120}
TMP=$(mktemp -d)
trap 'rm -rf "$TMP"' EXIT
cd "$ROOT/examples/rel/a64" || exit 2
ok=0
bad=0
# -O0 against an optimised version: the -O0 frame (32 or 48 bytes) must miss the buffers
SEP1=(--pre "x1 <s 2**60" --pre "x0 <=u x0 + 8*x1" --pre "64 <=u sp"
  --pre "x0 + 8*x1 <=u sp - 64 || sp <=u x0")
# the same for copy's two buffers (x0, x1; the count in x2)
SEP2=(--pre "x2 <s 2**60" --pre "x0 <=u x0 + 8*x2" --pre "x1 <=u x1 + 8*x2" --pre "64 <=u sp"
  --pre "x0 + 8*x2 <=u sp - 64 || sp <=u x0" --pre "x1 + 8*x2 <=u sp - 64 || sp <=u x1")

run() {
    local expect=$1 l=$2 r=$3
    shift 3
    local name="${l} ~ ${r}"
    case "$name" in *"$FILTER"*) ;; *) return ;; esac
    local d=$TMP/$ok-$bad
    local t0=$SECONDS
    local j
    j=$(REL_TIMEOUT=$CASE timeout $((CASE * 3)) "$BIN" prove "$l" "$r" --prove --keep "$d" \
        "${MODE[@]}" "$@" 2> /dev/null | tail -1)
    local v p
    v=$(printf '%s' "$j" | jq -r '.verdict // "none"' 2> /dev/null)
    p=$(printf '%s' "$j" | jq -r '.proof // "-"' 2> /dev/null)
    local got=$v
    if [ "$v" = accept ] && [ "$p" != partial ] && [ "$p" != total ] && [ "$p" != total-left ]; then got="accept-unproved"; fi
    if [ "$got" = "$expect" ]; then
        ok=$((ok + 1))
        echo "ok   $name: $got ($p, $((SECONDS - t0)) s)"
    else
        bad=$((bad + 1))
        echo "FAIL $name: expected $expect, got $got: $(printf '%s' "$j" | jq -c '.why[0] // .error' 2> /dev/null | cut -c1-200)"
    fi
}

# hand-written: a pointer and a count down against an index and `cmp`
run accept pair_sum.s:sumL pair_sum.s:sumR
# typed: total equivalence under both signatures
run accept sum.s:sum sum_idx.s:sum
run reject sum.s:sum sum_wrong.s:sum
# typed, outputs that contradict (x0 = 1 against x0 = 2): `--outs ''` must not hide them (M1 of
# review-a64-trusted-base.md); the same function against itself is still accepted
run reject const1.s:cst const2.s:cst --outs ""
run accept const1.s:cst const1.s:cst --outs ""
# clang -O1 against -Os (the same C)
for f in sum dot fill absdiff clamp sel mul3add isum count_lt bytesum maxv copy; do
    run accept pairs_O1.s:$f pairs_Os.s:$f
done
# clang -O1 against -O3 -mcpu=neoverse-n1 and -O2 -mcpu=cortex-a53 (other scheduling and
# instruction choice; their loops are unrolled four times with a remainder loop, which the
# certificates do not express yet: docs/specification/equivalence.md)
for f in absdiff clamp sel mul3add; do
    run accept pairs_O1.s:$f pairs_n1.s:$f
    run accept pairs_O1.s:$f pairs_a53.s:$f
done
# clang -O0 (stack slots) against -O2, the buffers missing the -O0 frame; fill and copy are
# `void` (`--outs ''`)
run accept pairs_O0.s:sum pairs_O2.s:sum "${SEP1[@]}"
run accept pairs_O0.s:fill pairs_O2.s:fill "${SEP1[@]}" --outs ""
run accept pairs_O0.s:copy pairs_O2.s:copy "${SEP2[@]}" --outs ""
for f in absdiff clamp sel mul3add; do
    run accept pairs_O0.s:$f pairs_O2.s:$f
done
# calls into the image (-O0 calls the static helpers with `bl`, -O2 inlines them): the callees'
# code runs as part of the function (their regions are in the domain, their frames in the zone)
run accept calls_O0.s:sumsq calls_O2.s:sumsq
run accept calls_O0.s:addsq calls_O2.s:addsq --outs "" --pre "x0 <=u x0 + 8" \
    --pre "x0 + 8 <=u sp - 128 || sp <=u x0" --pre "128 <=u sp"
run reject calls_O0.s:sumsq pairs_O1.s:mul3add
# wrong: the functions differ
run reject pairs_O1.s:sum pairs_O1.s:isum
run reject pairs_O1.s:absdiff pairs_O1.s:clamp

# vector code (neon/neon.c): clang -O2's NEON against the same C with general registers only
# (neon_scalar.s), and SDOT/UDOT (-march=armv8.2-a+dotprod, neon_dot.s) against both; the
# output buffer misses the inputs where the scalar code stores before it has loaded them all
cd neon || exit 2
run accept ld1r.s:replicate ld1r.s:replicate_scalar --no-dag --outs ""
run accept ld1r.s:store_s32 ld1r.s:store_w32 --no-dag --outs ""
NSEP=(--pre "x0 <=u x0 + 32" --pre "x1 <=u x1 + 32" --pre "x2 <=u x2 + 32"
  --pre "x0 + 32 <=u x1 || x1 + 32 <=u x0" --pre "x0 + 32 <=u x2 || x2 + 32 <=u x0")
for f in add4 mla4; do
    run accept neon_O2.s:$f neon_scalar.s:$f --outs ""
done
for f in sub8h scale splat; do
    run accept neon_O2.s:$f neon_scalar.s:$f --outs "" "${NSEP[@]}"
done
# add16: native only (its kernel proof checks 16 byte loads past 16 byte stores on the scalar
# side, one refutation each, over the case budget)
[ ${#MODE[@]} -eq 0 ] && run accept neon_O2.s:add16 neon_scalar.s:add16 --outs "" "${NSEP[@]}"
for f in dot16 sum8 dot8 udot8; do
    run accept neon_O2.s:$f neon_scalar.s:$f
done
for f in dot8 udot8; do
    run accept neon_dot.s:$f neon_scalar.s:$f
    run accept neon_dot.s:$f neon_O2.s:$f
done
run reject neon_dot.s:dot8 neon_scalar.s:udot8
run reject neon_O2.s:dot16 neon_scalar.s:sum8
run reject neon_O2.s:add4 neon_scalar.s:mla4 --outs ""
# floating point (neon/fp.c): the operations as uninterpreted functions, so a pair whose
# floating-point operations are the same and whose integer code differs is checked bit for bit
# (-O2 against -mcpu=cortex-a53, -O0's stack slots against -O2); FMA contraction and swapped
# operands are rejected
for f in axpy3 sel fromint; do
    run accept fp_a53.s:$f fp_O2.s:$f --outs ""
done
run accept fp_a53.s:toint fp_O2.s:toint
run accept fp_O0.s:dbl fp_O2.s:dbl --outs "" --pre "x0 + 8 <=u sp - 32 || sp <=u x0" \
    --pre "x1 + 8*x2 + 8 <=u sp - 32 || sp <=u x1 + 8*x2" --pre "32 <=u sp" --pre "x0 <=u x0 + 8" \
    --pre "x1 + 8*x2 <=u x1 + 8*x2 + 8"
run reject fp_contract.s:axpy3 fp_O2.s:axpy3 --outs ""
run reject fp_swap.s:axpy3 fp_O2.s:axpy3 --outs ""
run reject fp_O2.s:sel fp_O2.s:axpy3 --outs ""
cd ..

echo "a64: $ok ok, $bad failed"
[ "$bad" -eq 0 ]
