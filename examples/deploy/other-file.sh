#!/usr/bin/env bash
# A level-2 proof must fail on another file (negative harness, tests/negative/cases.toml):
#   examples/deploy/other-file.sh BIN_DIR LEFT RIGHT FROM TO
# verifies LEFT RIGHT, then re-checks the module with the left file FROM replaced by TO.
# Exit 1: rejected at the binding (rvBind of the left code to the other file is false).
# Exit 0: the other file was accepted, or the setup failed (both must fail the harness loudly).
set -uo pipefail
bin=$1 left=$2 right=$3 from=$4 to=$5
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
status=$("$bin/nocompiler" verify "$left" "$right" --keep "$work/v" 2>/dev/null | tail -1 |
    sed -n 's/.*"status":"\([^"]*\)".*/\1/p')
if [[ "$status" != verified-l2 ]]; then
    echo "setup: $left $right is $status, not verified-l2"
    exit 0
fi
sed "s#/$from\"#/$to\"#" "$work/v/Deployed.lean" > "$work/swapped.lean"
if ! grep -q "/$to\"" "$work/swapped.lean"; then echo "setup: $from not in the module"; exit 0; fi
out=$(cd lean && ${LAKE:-lake} env lean "$work/swapped.lean" 2>&1)
if grep -q "rvBind imgL" <<<"$out" && grep -q "is false" <<<"$out"; then
    echo "rejected: the left code is not bound to $to"
    exit 1
fi
echo "accepted or failed elsewhere:"; head -5 <<<"$out"
exit 0
