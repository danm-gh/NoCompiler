#!/usr/bin/env bash
# Regression set for the relational checker on Fiat-Crypto field multiplication
# (examples/rel/fiat): hand-optimized variants must be shown equal to the compiler's output,
# broken ones must be rejected.
#
#   crates/nocompiler-rel/tests/fiat.sh            (from anywhere; builds the release binary)
#
# FIAT_LEAN=1 also has Lean check the lemmas' claimed proofs (--lean-check).
# Uses REL_Z3 when set (e.g. ~/.local/share/nocompiler/smt-portfolio), else z3 on PATH.
set -u
ROOT=$(cd "$(dirname "$0")/../../.." && pwd)
EX=$ROOT/examples/rel/fiat
LEM=$ROOT/examples/rel/lemmas
BIN=$ROOT/target/release/nocompiler-rel
LIMIT=${FIAT_TIMEOUT:-120}
(cd "$ROOT" && cargo build --release -q -p nocompiler-rel) || exit 2
TMP=$(mktemp -d)
trap 'rm -rf "$TMP"' EXIT

link() { # SRC.s:FUNC TAG -> elf:entry:size (signature lines dropped: only the bytes matter here,
         # and relcheck.side would run the memory-safety checker on a signed function)
    local src=${1%:*} fn=${1##*:}
    mkdir -p "$TMP/$2"
    grep -v '^#:' "$src" > "$TMP/$2/src.s"
    python3 - "$ROOT/lean/scripts" "$TMP/$2/src.s:$fn" "$2" "$TMP/$2" <<'EOF'
import sys, os
sys.path.insert(0, sys.argv[1])
import relcheck
os.makedirs(sys.argv[4], exist_ok=True)
i = relcheck.side(sys.argv[2], sys.argv[3], sys.argv[4])
print(f"{i['elf']}:{i['entry']:#x}:{i['size']:#x}")
EOF
}

fail=0
# expect  left  right  function  [lemma file]
# The precondition (buffers, input ranges) comes from the left function's `#:` signature
# (--sig); no --bound / --region flags.
run() {
    local want=$1 left=$2 right=$3 fn=$4 lem=${5:-}
    local L R args out t0 t1 got
    L=$(link "$EX/$left:$fn" "l_${right%.s}") || { echo "FAIL link $left"; fail=1; return; }
    R=$(link "$EX/$right:$fn" "r_${right%.s}") || { echo "FAIL link $right"; fail=1; return; }
    args=(check --left "$L" --right "$R" --outs '' --zone 512 --sig "$EX/$left:$fn")
    [ -n "$lem" ] && args+=(--lemmas "$LEM/$lem")
    [ -n "$lem" ] && [ -n "${FIAT_LEAN:-}" ] && args+=(--lean-check)
    t0=$(date +%s.%N)
    out=$(timeout "$LIMIT" "$BIN" "${args[@]}" 2>&1)
    t1=$(date +%s.%N)
    case "$out" in
        *$'\n'equal*|equal*) got=equal ;;
        *"not shown equal"*) got=rejected ;;
        *) got="error/timeout" ;;
    esac
    printf '%-8s %-14s vs %-14s %-9s %6.2fs\n' "$([ "$got" = "$want" ] && echo ok || echo FAIL)" "$left" "$right" "$got" "$(echo "$t1 - $t0" | bc)"
    [ "$got" = "$want" ] || { fail=1; echo "$out" | head -5 | cut -c1-300; }
}

run equal    w25519.O3.s w25519.u74.s mul25519
run equal    w25519.O3.s h1.s         mul25519
run equal    w25519.O3.s fast.s       mul25519
run equal    w25519.O3.s f1.s         mul25519
run equal    w25519.O3.s sh13.s       mul25519 preshift13.lem
run equal    w25519.O3.s s1.s         mul25519 preshift13.lem
run equal    w25519.O3.s s2.s         mul25519 preshift13.lem
run equal    w25519.O3.s r_p670.s     mul25519 preshift13.lem
run equal    w25519.O3.s r_x60.s      mul25519 preshift13.lem
run equal    w25519.O3.s sh13_rp550.s mul25519 preshift13.lem
run equal    w25519.O3.s s2_rp550.s   mul25519 preshift13.lem
run equal    w25519.O3.s s2_rp670.s   mul25519 preshift13.lem
run equal    wp256.O3.s  p1.s         mulp256
run rejected w25519.O3.s bad1.s       mul25519 preshift13.lem
run rejected w25519.O3.s bad2.s       mul25519 preshift13.lem
run rejected w25519.O3.s w25519.bad.s mul25519
run rejected w25519.O3.s bad_f1.s     mul25519
exit $fail
