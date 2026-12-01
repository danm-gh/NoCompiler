#!/usr/bin/env bash
# The certificate format (`nocompiler-rel cert`, src/relcert.rs): conversions between the text
# notation and Lean `Cert` terms are consistent.
#   * on examples/rel/copysum.rel and on every candidate `nocompiler-rel infer` proposes for the
#     examples/rel pairs (with the pairs' labels): text -> Lean -> text -> Lean reaches a fixed
#     point (the second Lean term is the first, the second text is the first text printed back);
#   * the same on the cert.lean files relcheck runs leave (RELCERT_CORPUS), read as text first;
#   * explain turns a Lean term back into the notation;
#   * malformed text is refused.
# No Lean job. Exit 1 on any failure.
# Budgets: each nocompiler-rel call REL_CASE_SECS (default 60), the whole suite REL_SUITE_SECS
# (default 300).
set -u
ROOT=$(cd "$(dirname "$0")/../../.." && pwd)
BIN=$ROOT/target/release/nocompiler-rel
(cd "$ROOT" && cargo build --release -q -p nocompiler-rel) || exit 2
command -v jq > /dev/null || { echo "relcert: jq is missing" >&2; exit 2; }
TMP=$(mktemp -d)
trap 'rm -rf "$TMP"' EXIT
CASE=${REL_CASE_SECS:-60}
END=$((SECONDS + ${REL_SUITE_SECS:-300}))
ok=0
bad=0
fail() { bad=$((bad + 1)); echo "FAIL $*"; }

# cert MODE FILE [LABELS_L LABELS_R]: nocompiler-rel cert under the case budget
cert() {
    local mode=$1 f=$2
    shift 2
    local args=()
    [ $# -eq 2 ] && args=(--labels-left "$1" --labels-right "$2")
    timeout "$CASE" "$BIN" cert "$mode" "$f" "${args[@]}"
}

# roundtrip NAME TEXTFILE [LABELS_L LABELS_R]
roundtrip() {
    local name=$1 t=$2
    shift 2
    local d=$TMP/rt
    rm -rf "$d"; mkdir -p "$d"
    if ! cert to-lean "$t" "$@" > "$d/l1" 2> "$d/err"; then
        fail "$name: to-lean: $(tail -1 "$d/err")"; return
    fi
    if ! cert to-text "$d/l1" "$@" > "$d/t2" 2> "$d/err"; then
        fail "$name: to-text: $(tail -1 "$d/err")"; return
    fi
    if ! cert to-lean "$d/t2" "$@" > "$d/l2" 2> "$d/err"; then
        fail "$name: to-lean (printed back): $(tail -1 "$d/err")"; return
    fi
    cert to-text "$d/l2" "$@" > "$d/t3" 2> /dev/null
    if ! cmp -s "$d/l1" "$d/l2"; then
        fail "$name: the Lean term changes through text"; diff "$d/l1" "$d/l2" | head -4; return
    fi
    if ! cmp -s "$d/t2" "$d/t3"; then
        fail "$name: the text is not printed back the same"; diff "$d/t2" "$d/t3" | head -4; return
    fi
    # explain: the term's first line in the notation (any output, no error)
    if ! head -1 "$d/l1" | timeout "$CASE" "$BIN" cert explain /dev/stdin > /dev/null 2>&1; then
        fail "$name: explain"; return
    fi
    ok=$((ok + 1))
}

pairs="sum.s:sum_endptr.s sum.s:sum_spill.s sum.s:sum_wrong.s alias_l.s:alias_r.s
copysum_l.s:copysum_r.s sumalign_l.s:sumalign_r.s diamonds_l.s:diamonds_r.s"
for p in $pairs; do
    [ $SECONDS -lt $END ] || { fail "suite budget (${REL_SUITE_SECS:-300}s) used up"; break; }
    l=${p%%:*} r=${p##*:}
    d=$TMP/${l%.s}~${r%.s}
    mkdir -p "$d"
    # the sides (images, labels) without running a checker
    j=$(timeout "$CASE" "$BIN" prove "$ROOT/examples/rel/$l" "$ROOT/examples/rel/$r" --keep "$d/keep" \
        --no-dag --sides 2> /dev/null | tail -1)
    if ! printf '%s' "$j" | jq -e '.sides' > /dev/null 2>&1; then
        fail "$l ~ $r: no sides"; continue
    fi
    printf '%s' "$j" | jq '.sides.L.labels' > "$d/ll.json"
    printf '%s' "$j" | jq '.sides.R.labels' > "$d/lr.json"
    side() { printf '%s' "$j" | jq -r ".sides.$1 | \"\(.elf):\(.entry):\(.size)\"" |
        awk -F: '{ printf "%s:0x%x:0x%x\n", $1, $2, $3 }'; }
    if [ "$l" = copysum_l.s ]; then
        roundtrip copysum.rel "$ROOT/examples/rel/copysum.rel" "$d/ll.json" "$d/lr.json"
    fi
    timeout "$CASE" "$BIN" infer --left "$(side L)" --right "$(side R)" --outs 10 --zone 0 \
        > "$d/infer.txt" 2> /dev/null
    # candidates are separated by lines `---`
    awk -v d="$d" 'BEGIN { k = 0; f = d "/cand0.txt" } /^---$/ { k++; f = d "/cand" k ".txt"; next }
        { print > f }' "$d/infer.txt"
    for c in "$d"/cand*.txt; do
        [ -s "$c" ] && grep -q '[^[:space:]]' "$c" || continue
        roundtrip "infer $l~$r #$(basename "$c" .txt | tr -dc 0-9)" "$c" "$d/ll.json" "$d/lr.json"
    done
done

# the cert.lean files relcheck runs leave (RELCERT_CORPUS, default /tmp/relcheck-*/cert.lean, at
# most 50): Lean -> text, then the round trip
n=0
for f in ${RELCERT_CORPUS:-/tmp/relcheck-*/cert.lean}; do
    [ -f "$f" ] && [ $n -lt 50 ] && [ $SECONDS -lt $END ] || continue
    n=$((n + 1))
    if ! cert to-text "$f" > "$TMP/corpus.txt" 2> "$TMP/err"; then
        fail "to-text $f: $(tail -1 "$TMP/err")"; continue
    fi
    roundtrip "$f" "$TMP/corpus.txt"
done

# malformed text is refused
printf 'cut L .nowhere R .nowhere\n  L a0 = (\n' > "$TMP/bad.txt"
if cert to-lean "$TMP/bad.txt" > /dev/null 2>&1; then fail "malformed text accepted"; else ok=$((ok + 1)); fi

echo "relcert: $ok ok, $bad failed in ${SECONDS}s"
[ $bad -eq 0 ]
