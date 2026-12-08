#!/usr/bin/env bash
# Parity of the two certificate proposers (docs/implementation/relational-checker.md): every pair is proved with
# `--infer rust` and with `--infer lean`; the same Lean checker decides both certificates.
#   * a difference in outcome (proved / not proved) is a failure, unless the pair is listed in
#     KNOWN below with the side that is ahead (an extension landed in one proposer first);
#   * a difference in the certificates (cut points, visit ratios) is reported, not a failure.
# Pairs: the RV64 and AArch64 rows of benchmarks/equivalence/subset-small.txt and the F3 loop pairs
# (c1-loops-*), with the F3 automatic flags (benchmarks/equivalence/tools/run_f3.py `flags`).
# Usage: crates/nocompiler-rel/tests/infer-parity.sh [ID-FILTER...]
# Budget per checker run: REL_CASE_SECS (default 900). Heavy (Lean): run one at a time.
set -u
ROOT=$(cd "$(dirname "$0")/../../.." && pwd)
NC=${NOCOMPILER:-$ROOT/target/release/nocompiler}
command -v jq > /dev/null || { echo "infer-parity: jq is missing" >&2; exit 2; }
TMP=$(mktemp -d)
trap 'rm -rf "$TMP"' EXIT
CASE=${REL_CASE_SECS:-900}
# pairs whose outcome is known to differ: ID=SIDE-AHEAD (rust|lean) and why
declare -A KNOWN=(
)
# the pairs and their checker arguments (one line each: ID<TAB>LABEL<TAB>ARGS as JSON)
python3 - "$ROOT" "$@" > "$TMP/pairs.tsv" << 'PY'
import json, sys
root = sys.argv[1]; filters = sys.argv[2:]
sys.path.insert(0, root + "/benchmarks/equivalence/tools")
import run_f3
small = [x.split("#")[0].strip() for x in open(root + "/benchmarks/equivalence/subset-small.txt")]
for p in run_f3.load_pairs([], None):
    if not (p["id"] in small or "-c1-loops-" in p["id"]):
        continue
    if filters and not any(f in p["id"] for f in filters):
        continue
    fl, _ = run_f3.flags(p)
    args = [run_f3.side(p, "left"), run_f3.side(p, "right"), "--prove"] + fl
    print("%s\t%s\t%s" % (p["id"], p["label"], json.dumps(args)))
PY
ok=0; bad=0; diffs=0
while IFS=$'\t' read -r id label args; do
    declare -A st=() cuts=()
    for inf in rust lean; do
        mapfile -t argv < <(jq -r '.[]' <<< "$args")
        d=$TMP/$id-$inf
        out=$(cd "$ROOT" && timeout "$CASE" "$NC" equiv prove "${argv[@]}" --infer "$inf" --keep "$d" 2>/dev/null)
        st[$inf]=$(jq -r '.status // "error"' <<< "$out" 2>/dev/null || echo error)
        # the cut points and ratios of the certificate the check ran on
        cuts[$inf]=$(grep -E '^cut |^  k ' "$d/cert.txt" 2>/dev/null | sed 's/ *#.*//' | tr '\n' ' ')
    done
    pr() { [ "$1" = proved ] && echo proved || echo not-proved; }
    r=$(pr "${st[rust]}"); l=$(pr "${st[lean]}")
    if [ "$r" != "$l" ]; then
        known=${KNOWN[$id]:-}
        if [ -n "$known" ]; then
            echo "KNOWN $id ($label): rust $r, lean $l — $known"
        else
            bad=$((bad + 1)); echo "FAIL $id ($label): rust ${st[rust]}, lean ${st[lean]}"
        fi
    else
        ok=$((ok + 1)); echo "ok   $id ($label): $r"
    fi
    if [ "${cuts[rust]}" != "${cuts[lean]}" ]; then
        diffs=$((diffs + 1)); echo "     certificates differ: rust [${cuts[rust]}] lean [${cuts[lean]}]"
    fi
    # (two subset negatives are accepted for known reasons, F3.md §5: an inferred precondition,
    # callee-saved registers not observed; they are reported, the outcome comparison decides)
    if [ "$label" = semantic-negative ] && { [ "$r" = proved ] || [ "$l" = proved ]; }; then
        echo "     note: semantic negative accepted (rust $r, lean $l)"
    fi
done < "$TMP/pairs.tsv"
echo "infer-parity: $ok same outcome, $bad failures, $diffs certificate differences"
[ "$bad" -eq 0 ]
