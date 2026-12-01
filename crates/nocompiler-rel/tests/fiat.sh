#!/usr/bin/env bash
# Regression set for the relational checker on Fiat-Crypto field multiplication
# (examples/rel/fiat): hand-optimized variants must be shown equal to the compiler's output,
# broken ones must be rejected.
#
#   crates/nocompiler-rel/tests/fiat.sh            (from anywhere; builds the release binary)
#
# FIAT_LEAN=1 also has Lean check the lemmas' claimed proofs (--lean-check), and proves some
# pairs as Lean theorems with `nocompiler-rel prove` (the engine of nocompiler equiv prove; one Lean job at a time,
# REL_MEM cap).
# SMT: nocompiler-rel races z3 and Bitwuzla (whichever are installed); REL_Z3=CMD overrides.
#
# Budgets (fail fast instead of waiting): each checker case gets REL_CASE_SECS (default 60;
# FIAT_TIMEOUT is the old name), each Lean theorem REL_LEAN_CASE_SECS (default 300), and the
# whole suite REL_SUITE_SECS (default 300, 600 with FIAT_LEAN); a case started after the suite's
# budget is spent fails as "suite budget", and no case runs past it.
set -u
ROOT=$(cd "$(dirname "$0")/../../.." && pwd)
EX=$ROOT/examples/rel/fiat
LEM=$ROOT/examples/rel/lemmas
BIN=$ROOT/target/release/nocompiler-rel
CASE=${FIAT_TIMEOUT:-${REL_CASE_SECS:-60}}
LEAN_CASE=${REL_LEAN_CASE_SECS:-300}
SUITE=${REL_SUITE_SECS:-$([ -n "${FIAT_LEAN:-}" ] && echo 600 || echo 300)}
SECONDS=0
(cd "$ROOT" && cargo build --release -q -p nocompiler-rel) || exit 2
TMP=$(mktemp -d)
trap 'rm -rf "$TMP"' EXIT

link() { # SRC.s:FUNC TAG -> elf:entry:size (signature lines dropped: only the bytes matter here,
         # and linking a signed function would also run the memory-safety checker's export)
    local src=${1%:*} fn=${1##*:}
    mkdir -p "$TMP/$2"
    grep -v '^#:' "$src" > "$TMP/$2/src.s"
    "$BIN" link "$TMP/$2/src.s:$fn" "$TMP/$2" "$2"
}

fail=0 nok=0 nfail=0
# budget CASE_SECS NAME: sets LIM, the seconds this case may take (its own budget, capped by
# what is left of the suite's); when the suite's budget is spent, a FAIL line and status 1
budget() {
    local left=$((SUITE - SECONDS))
    if [ "$left" -le 0 ]; then
        printf '%-8s %s (suite budget %ss spent)\n' FAIL "$2" "$SUITE"
        record 0
        return 1
    fi
    LIM=$(($1 < left ? $1 : left))
}
# record 1|0: count a passed / failed case
record() { if [ "$1" = 1 ]; then nok=$((nok + 1)); else nfail=$((nfail + 1)); fail=1; fi; }
# expect  left  right  function  [lemma file]
# The precondition (buffers, input ranges) comes from the left function's `#:` signature
# (--sig); no --bound / --region flags.
run() {
    local want=$1 left=$2 right=$3 fn=$4 lem=${5:-}
    local L R args out t0 t1 got
    budget "$CASE" "$left vs $right" || return
    L=$(link "$EX/$left:$fn" "l_${right%.s}") || { echo "FAIL link $left"; record 0; return; }
    R=$(link "$EX/$right:$fn" "r_${right%.s}") || { echo "FAIL link $right"; record 0; return; }
    args=(check --left "$L" --right "$R" --outs '' --zone 512 --sig "$EX/$left:$fn")
    [ -n "$lem" ] && args+=(--lemmas "$LEM/$lem")
    [ -n "$lem" ] && [ -n "${FIAT_LEAN:-}" ] && args+=(--lean-check)
    t0=$(date +%s.%N)
    out=$(timeout "$LIM" "$BIN" "${args[@]}" 2>&1)
    t1=$(date +%s.%N)
    case "$out" in
        *$'\n'equal*|equal*) got=equal ;;
        *"not shown equal"*) got=rejected ;;
        *) got="error/timeout" ;;
    esac
    printf '%-8s %-14s vs %-14s %-9s %6.2fs\n' "$([ "$got" = "$want" ] && echo ok || echo FAIL)" "$left" "$right" "$got" "$(echo "$t1 - $t0" | bc)"
    if [ "$got" = "$want" ]; then record 1; else record 0; echo "$out" | head -5 | cut -c1-300; fi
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

# Lean theorems (`nocompiler-rel prove`): expect "accept". P-256 goes through signature-stripped copies with
# the regions given by --region: the memory-safety checker does not accept the P-256 signatures
# (PROGRESS.md, "P-256 investigation").
thm() { # left right function [relcheck args…]
    local left=$1 right=$2 fn=$3; shift 3
    local out t0 t1 got
    budget "$LEAN_CASE" "$(basename "$left") vs $(basename "$right") (Lean theorem)" || return
    t0=$(date +%s.%N)
    out=$(timeout "$LIM" "$BIN" prove "$left:$fn" "$right:$fn" --outs '' "$@" 2>&1 | tail -1)
    t1=$(date +%s.%N)
    # prove prints one line of JSON; its "verdict" (no verdict: an error)
    got=$(printf '%s' "$out" | grep -o '"verdict": *"[^"]*"' | head -1 | sed 's/.*: *"\(.*\)"/\1/')
    got=${got:-error}
    printf '%-8s %-14s vs %-14s %-9s %6.2fs (Lean theorem)\n' "$([ "$got" = accept ] && echo ok || echo FAIL)" \
        "$(basename "$left")" "$(basename "$right")" "$got" "$(echo "$t1 - $t0" | bc)"
    if [ "$got" = accept ]; then record 1; else record 0; echo "$out" | cut -c1-300; fi
}
if [ -n "${FIAT_LEAN:-}" ]; then
    for f in wp256.O3 p1; do grep -v '^#:' "$EX/$f.s" > "$TMP/$f.nosig.s"; done
    thm "$TMP/wp256.O3.nosig.s" "$TMP/p1.nosig.s" mulp256 --zone 96 \
        --region a0:0:32 --region a1:0:32 --region a2:0:32
    thm "$EX/w25519.O3.s" "$EX/sh13.s" mul25519 --lemmas "$LEM/preshift13.lem"
fi
echo "fiat: ok=$nok fail=$nfail in ${SECONDS}s (budgets: case ${CASE}s, Lean case ${LEAN_CASE}s, suite ${SUITE}s)"
exit $fail
