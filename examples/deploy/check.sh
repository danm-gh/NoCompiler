#!/usr/bin/env bash
# `nocompiler verify` at level 2 on the linked pairs of build.sh, from the repository root:
#   examples/deploy/check.sh [BIN_DIR]   (default target/release)
# positive: RV64 ET_EXEC (Linux model, no hypothesis) and the dynamically linked AArch64 PIE, by
# symbol and by region of a stripped file; semantic negative: a pair that is not equivalent, and
# the proof module of one pair checked against another file (its binding must fail); in place
# (`--in-place`): the slot replacement passes, a change to the data, the other code or the entry
# outside the slot is rejected.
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
for v in r rodata code entry; do
    want=not-established; [[ $v == r ]] && want=verified-l2
    expect $want in-place-$v "$dir/rv64-inplace_l.elf:add3" "$dir/rv64-inplace_$v.elf:add3" --in-place
done
expect verified-l2 a64-in-place-r "$dir/a64-inplace_l.elf:add3" "$dir/a64-inplace_r.elf:add3" --in-place
expect not-established a64-in-place-rodata "$dir/a64-inplace_l.elf:add3" "$dir/a64-inplace_rodata.elf:add3" --in-place
# the proof for one file must fail on another: a module with its left file replaced must fail at
# the binding (`boundL`: `decide` proves `rvBind imgL … codeL = true` false)
swap() { # NAME FROM TO
    local name=$1 from=$2 to=$3
    if [[ ! -f "$work/$name/Deployed.lean" ]]; then echo "FAIL $name-other-file: no module"; fail=1; return; fi
    sed "s#$from\"#$to\"#" "$work/$name/Deployed.lean" > "$work/$name-swapped.lean"
    local out
    out=$(cd lean && ${LAKE:-lake} env lean "$work/$name-swapped.lean" 2>&1)
    if grep -q "rvBind imgL" <<<"$out" && grep -q "is false" <<<"$out"; then
        echo "ok   $name-other-file: rejected at the binding"
    else
        echo "FAIL $name-other-file:"; head -5 <<<"$out"; fail=1
    fi
}
swap rv64-exec rv64-add3_l.elf rv64-add3_wrong.elf
swap a64-pie a64-pie-sum.elf a64-pie-sum_wrong.elf
exit $fail
