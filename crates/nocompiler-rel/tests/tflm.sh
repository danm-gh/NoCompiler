#!/usr/bin/env bash
# Regression set for code with forward branches and int32 preconditions: TFLite Micro's
# MultiplyByQuantizedMultiplier (double rounding) and RoundingDivideByPOT (examples/rel/tflm,
# extracted at TFLM 57bd10c; hand rewrites by an LLM). Rewrites must be shown equal to clang's
# -O3 output under the contract (int32 arguments sign-extended, shift/exponent in range);
# broken ones and missing preconditions must not be.
#
#   crates/nocompiler-rel/tests/tflm.sh
#
# Uses REL_Z3 when set (e.g. ~/.local/share/nocompiler/smt-portfolio), else z3 on PATH.
set -u
ROOT=$(cd "$(dirname "$0")/../../.." && pwd)
EX=$ROOT/examples/rel/tflm
BIN=$ROOT/target/release/nocompiler-rel
(cd "$ROOT" && cargo build --release -q -p nocompiler-rel) || exit 2
TMP=$(mktemp -d)
trap 'rm -rf "$TMP"' EXIT
link() { python3 - "$1" "$2" "$TMP" <<'PY'
import os, sys
sys.path.insert(0, os.path.join(os.environ["ROOT"], "lean/scripts"))
import relcheck
src, tag, tmp = sys.argv[1:4]
d = os.path.join(tmp, tag); os.makedirs(d, exist_ok=True)
info = relcheck.side(src, tag, d)
print(f"{info['elf']}:{info['entry']:#x}:{info['size']:#x}")
PY
}
export ROOT
fail=0
# expect pair-left pair-right expected(equal|rejected) flags…
case_() {
  local fn=$1 l=$2 r=$3 want=$4; shift 4
  local L R out got t0 t1
  L=$(link "$EX/$l:$fn" "L_${l%.s}") || { echo "FAIL link $l"; fail=1; return; }
  R=$(link "$EX/$r:$fn" "R_${r%.s}_$want") || { echo "FAIL link $r"; fail=1; return; }
  t0=$(date +%s.%N)
  out=$(timeout 300 "$BIN" check --left "$L" --right "$R" --outs 10 --zone 512 "$@" 2>&1 | head -1)
  t1=$(date +%s.%N)
  case "$out" in equal*) got=equal ;; *) got=rejected ;; esac
  printf "%-4s %-18s vs %-22s %-9s %5.1fs  %s\n" "$([ $got = $want ] && echo ok || echo FAIL)" "$l" "$r" "$got" "$(echo "$t1 - $t0" | bc)" "$*"
  [ $got = $want ] || fail=1
}
RQ=MultiplyByQuantizedMultiplier
case_ $RQ requant_O3.s requant_sched.s       equal    --sext a0,a1,a2 --range a2:-31:31
case_ $RQ requant_O3.s requant_branchless.s  equal    --sext a0,a1,a2 --range a2:-31:31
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
exit $fail
