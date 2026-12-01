#!/usr/bin/env bash
# Regression set for code with forward branches and int32 preconditions: TFLite Micro's
# MultiplyByQuantizedMultiplier (double rounding) and RoundingDivideByPOT (examples/rel/tflm,
# extracted at TFLM 57bd10c; hand rewrites by an LLM). Rewrites must be shown equal to clang's
# -O3 output under the contract (int32 arguments sign-extended, shift/exponent in range);
# broken ones and missing preconditions must not be.
#
#   crates/nocompiler-rel/tests/tflm.sh
#
# TFLM_LEAN=1 also has `nocompiler-rel prove --bv` (relcheck.py's engine) prove each pair in Lean (symbolic execution of both ELFs,
# then bv_decide per pair of paths, Rel/BvEquiv.lean): a theorem for the equal pairs, none for the
# others. One Lean job at a time, under REL_MEM (8G).
#
# SMT: nocompiler-rel races z3 and Bitwuzla (whichever are installed); REL_Z3=CMD overrides.
#
# Budgets (fail fast instead of waiting): each checker case gets REL_CASE_SECS (default 60; a
# case known to be slow names its own, CASE_BUDGET=… below), each Lean proof REL_LEAN_CASE_SECS
# (default 300), and the whole suite REL_SUITE_SECS (default 300, 600 with TFLM_LEAN). A case
# started after the suite's budget is spent fails as "suite budget", and no case runs past it.
set -u
ROOT=$(cd "$(dirname "$0")/../../.." && pwd)
EX=$ROOT/examples/rel/tflm
BIN=$ROOT/target/release/nocompiler-rel
(cd "$ROOT" && cargo build --release -q -p nocompiler-rel) || exit 2
TMP=$(mktemp -d)
trap 'rm -rf "$TMP"' EXIT
link() { # SRC.s:FUNC TAG -> elf:entry:size
  "$BIN" link "$1" "$TMP/$2" "$2"
}
export ROOT
CASE=${REL_CASE_SECS:-60}
LEAN_CASE=${REL_LEAN_CASE_SECS:-300}
SUITE=${REL_SUITE_SECS:-$([ -n "${TFLM_LEAN:-}" ] && echo 600 || echo 300)}
SECONDS=0
fail=0 nok=0 nfail=0
# budget CASE_SECS NAME: sets LIM, the seconds this case may take (its own budget, capped by
# what is left of the suite's); when the suite's budget is spent, a FAIL line and status 1
budget() {
  local left=$((SUITE - SECONDS))
  if [ "$left" -le 0 ]; then
    printf '%-4s %s (suite budget %ss spent)\n' FAIL "$2" "$SUITE"
    record 0
    return 1
  fi
  LIM=$(($1 < left ? $1 : left))
}
# record 1|0: count a passed / failed case
record() { if [ "$1" = 1 ]; then nok=$((nok + 1)); else nfail=$((nfail + 1)); fail=1; fi; }
# expect pair-left pair-right expected(equal|rejected) flags…
case_() {
  local fn=$1 l=$2 r=$3 want=$4; shift 4
  local L R out got t0 t1
  budget "${CASE_BUDGET:-$CASE}" "$l vs $r $*" || return
  L=$(link "$EX/$l:$fn" "L_${l%.s}") || { echo "FAIL link $l"; record 0; return; }
  R=$(link "$EX/$r:$fn" "R_${r%.s}_$want") || { echo "FAIL link $r"; record 0; return; }
  t0=$(date +%s.%N)
  out=$(timeout "$LIM" "$BIN" check --left "$L" --right "$R" --outs 10 --zone 512 "$@" 2>&1 | head -1)
  t1=$(date +%s.%N)
  # anything else (a timeout prints nothing, an error something else) fails either way
  case "$out" in equal*) got=equal ;; "not shown equal"*) got=rejected ;; *) got="error/timeout" ;; esac
  printf "%-4s %-18s vs %-22s %-9s %5.1fs  %s\n" "$([ "$got" = $want ] && echo ok || echo FAIL)" "$l" "$r" "$got" "$(echo "$t1 - $t0" | bc)" "$*"
  if [ "$got" = $want ]; then record 1; else record 0; fi
  if [ -n "${TFLM_LEAN:-}" ]; then
    local th
    budget "$LEAN_CASE" "$l vs $r (Lean theorem)" || return
    t0=$(date +%s.%N)
    th=$(timeout "$LIM" "$BIN" prove "$EX/$l:$fn" "$EX/$r:$fn" --outs a0 --bv "$@" 2>&1 | tail -1 |
      python3 -c 'import json,sys
try: print(json.loads(sys.stdin.read()).get("verdict"))
except Exception: print("error")')
    t1=$(date +%s.%N)
    local twant=reject; [ $want = equal ] && twant=accept
    printf "%-4s %-18s vs %-22s %-9s %5.1fs  (Lean theorem)\n" "$([ "$th" = $twant ] && echo ok || echo FAIL)" "$l" "$r" "$th" "$(echo "$t1 - $t0" | bc)"
    if [ "$th" = $twant ]; then record 1; else record 0; fi
  fi
}
RQ=MultiplyByQuantizedMultiplier
case_ $RQ requant_O3.s requant_sched.s       equal    --sext a0,a1,a2 --range a2:-31:31
# the slowest case (about 54 s): its own budget
CASE_BUDGET=120 case_ $RQ requant_O3.s requant_branchless.s  equal    --sext a0,a1,a2 --range a2:-31:31
case_ $RQ requant_O3.s requant_bad_nudge.s   rejected --sext a0,a1,a2 --range a2:-31:31
case_ $RQ requant_O3.s requant_bad_sat.s     rejected --sext a0,a1,a2 --range a2:-31:31
RD=rounding_divide_by_pot
case_ $RD rdpot_O3.s rdpot_widened.s  equal    --sext a0,a1 --range a1:0:31
case_ $RD rdpot_O3.s rdpot_rotate.s   equal    --sext a0,a1 --range a1:0:31
case_ $RD rdpot_O3.s rdpot_rotate.s   rejected --sext a0,a1
case_ $RD rdpot_O3.s rdpot_bad.s      rejected --sext a0,a1 --range a1:0:31
# libfixmath fix16_mul (examples/rel/fixmath; Q16.16, int32 arguments). The -O3 baseline has a
# backward jump to a shared return block: acyclic, so it is explored like a forward branch.
FX=fix16_mul
EX=$ROOT/examples/rel/fixmath
case_ $FX fix16_mul_O3.s fix16_mul_O3.s          equal    --sext a0,a1
case_ $FX fix16_mul_O3.s fix16_mul_branchless.s  equal    --sext a0,a1
case_ $FX fix16_mul_O3.s fix16_mul_compact.s     equal    --sext a0,a1
case_ $FX fix16_mul_O3.s fix16_mul_early.s       equal    --sext a0,a1
case_ $FX fix16_mul_O3.s fix16_mul_bad.s         rejected --sext a0,a1
echo "tflm: ok=$nok fail=$nfail in ${SECONDS}s (budgets: case ${CASE}s, Lean case ${LEAN_CASE}s, suite ${SUITE}s)"
exit $fail
