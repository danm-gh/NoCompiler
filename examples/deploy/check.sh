#!/usr/bin/env bash
# `nocompiler verify` at level 2 on the linked pairs of build.sh, from the repository root:
#   examples/deploy/check.sh [BIN_DIR]   (default target/release)
# positive: RV64 ET_EXEC (Linux model, no hypothesis) and the dynamically linked AArch64 PIE, by
# symbol and by region of a stripped file; semantic negative: a pair that is not equivalent, and
# the proof module of one pair checked against another file (its binding must fail).
set -uo pipefail
bin=${1:-target/release}
dir=examples/deploy
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
fail=0
expect() { # STATUS NAME ARGS...
    local want=$1 name=$2; shift 2
    local out status
    out=$("$bin/nocompiler" verify "$@" --keep "$work/$name" 2>/dev/null | tail -1)
    status=$(printf '%s' "$out" | sed -n 's/.*"status":"\([^"]*\)".*/\1/p')
    if [[ "$status" == "$want" ]]; then echo "ok   $name: $status"; else echo "FAIL $name: $status (want $want)"; fail=1; fi
}
expect verified-l2 rv64-exec "$dir/rv64-add3_l.elf:add3" "$dir/rv64-add3_r.elf:add3"
expect verified-l2 a64-pie "$dir/a64-pie-sum.elf:sum" "$dir/a64-pie-sum_idx.elf:sum"
expect verified-l2 a64-pie-region "$dir/a64-pie-sum.elf:sum" "$dir/a64-pie-sum_idx-stripped.elf:0x1258:0x1288"
expect not-established rv64-wrong "$dir/rv64-add3_l.elf:add3" "$dir/rv64-add3_wrong.elf:add3"
expect not-established a64-pie-wrong "$dir/a64-pie-sum.elf:sum" "$dir/a64-pie-sum_wrong.elf:sum"
# the proof for one file must fail on another: the a64-pie module with its left file replaced
if [[ -f "$work/a64-pie/Deployed.lean" ]]; then
    sed 's#a64-pie-sum\.elf"#a64-pie-sum_wrong.elf"#' "$work/a64-pie/Deployed.lean" > "$work/Swapped.lean"
    if (cd lean && lake env lean "$work/Swapped.lean" 2>&1 | grep -q "error"); then
        echo "ok   a64-pie-other-file: rejected"
    else
        echo "FAIL a64-pie-other-file: accepted"; fail=1
    fi
else
    echo "FAIL a64-pie-other-file: no module"; fail=1
fi
exit $fail
