#!/usr/bin/env bash
# Run with a built nocompiler and a built Lean project.
# Usage: crates/nocompiler-rel/tests/a64-rust-infer.sh /path/to/nocompiler
set -euo pipefail
bin=$(realpath "${1:-target/release/nocompiler}")
root=$(cd "$(dirname "$0")/../../.." && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export REL_MEM=${REL_MEM:-4G} REL_TIMEOUT=${REL_TIMEOUT:-60}
cd "$root"

run() {
    local name=$1 expected=$2 assertion=$3
    shift 3
    local rc=0
    local route=(--no-dag)
    if [[ $name == dag-* ]]; then
        route=()
    fi
    /usr/bin/time -f '%e' -o "$tmp/$name.time" "$bin" equiv prove "$@" \
        "${route[@]}" --kernel --prove --keep "$tmp/$name" >"$tmp/$name.json" || rc=$?
    if [[ $rc != "$expected" ]] || ! jq -e "$assertion" "$tmp/$name.json" >/dev/null; then
        cat "$tmp/$name.json" >&2
        return 1
    fi
    jq --arg case "$name" --arg wall "$(tail -1 "$tmp/$name.time")" \
        '{case: $case, wall_seconds: ($wall | tonumber), status, proof, inference,
          candidates, inference_failure, propose_seconds, lean_search_seconds, infer_seconds, kernel_seconds}' \
        "$tmp/$name.json"
}

a64=examples/rel/a64
proved='.status == "proved" and .mode == "kernel"'
rust_loop="$proved and .inference == \"rust\" and .nodes > 0 and .candidates > 0"
run pair-rust 0 "$rust_loop" \
    "$a64/pair_sum.s:sumL" "$a64/pair_sum.s:sumR" --target aarch64 --infer rust
run pair-default 0 "$proved and .inference == \"lean\"" \
    "$a64/pair_sum.s:sumL" "$a64/pair_sum.s:sumR" --target aarch64
run spill-rust 0 "$rust_loop and .zone == 16" \
    "$a64/pair_spill.s:spill" "$a64/pair_spill.s:reg" --target aarch64 --infer rust --pre '16 <=u sp'
rg -q '^  slot L sp - 16 8 =' "$tmp/spill-rust/cert.txt"
run spill-lean 0 "$proved and .inference == \"lean\"" \
    "$a64/pair_spill.s:spill" "$a64/pair_spill.s:reg" --target aarch64 --infer lean --pre '16 <=u sp'
cat >"$tmp/cases.s" <<'ASM'
.text
.globl leaf
leaf:
    add x0, x0, #1
    ret
.size leaf, .-leaf

.globl stack_read
stack_read:
    ldr x0, [sp]
    ret
.size stack_read, .-stack_read

.globl spin
spin:
    b spin
.size spin, .-spin

.globl fp_loop
fp_loop:
    fadd d0, d0, d0
    b fp_loop
.size fp_loop, .-fp_loop

.globl unseeded_loop
unseeded_loop:
    ldr x0, [sp]
    cbnz x0, unseeded_loop
    ret
.size unseeded_loop, .-unseeded_loop

.globl count_up
count_up:
    mov x1, #2
1:
    add x0, x0, #1
    subs x1, x1, #1
    b.ne 1b
    ret
.size count_up, .-count_up

.globl count_down
count_down:
    mov x1, #2
1:
    sub x0, x0, #1
    subs x1, x1, #1
    b.ne 1b
    ret
.size count_down, .-count_down
ASM

leaf="$tmp/cases.s:leaf"
spin="$tmp/cases.s:spin"
fp_loop="$tmp/cases.s:fp_loop"
unseeded_loop="$tmp/cases.s:unseeded_loop"
for infer in rust lean; do
    run "dag-$infer" 0 "$proved and .checker == \"dag\" and .inference == null" \
        "$leaf" "$leaf" --target aarch64 --infer "$infer"
done
cut_free="$proved and .inference == \"rust\" and .candidates == 1 and .nodes == 0"
run leaf-path 0 "$cut_free and .dag_seconds == null" \
    "$leaf" "$leaf" --target aarch64 --infer rust
# The sampler seeds below sp, so a read at sp would yield no usable pairs.
run stack-read-path 0 "$cut_free" \
    "$tmp/cases.s:stack_read" "$tmp/cases.s:stack_read" --target aarch64 --infer rust
run fp-path 0 "$cut_free" \
    "$a64/neon/fp_O2.s:axpy3" "$a64/neon/fp_a53.s:axpy3" --target aarch64 --infer rust --outs ''

failure='.status == "unknown" and .verdict == "reject" and .inference == "rust"
    and .candidates == 0 and .infer_seconds == null and (.inference_failure.message | length > 0)'
run different-loops 1 "$failure and .inference_failure.code == \"different_loop_structures\"" \
    "$leaf" "$spin" --target aarch64 --infer rust
run unsupported-sampling 1 "$failure and .inference_failure.code == \"unsupported_sampling\"" \
    "$fp_loop" "$fp_loop" --target aarch64 --infer rust
run sampling-fuel 1 "$failure and .inference_failure.code == \"sampling_fuel_exhausted\"" \
    "$spin" "$spin" --target aarch64 --infer rust
run insufficient-samples 1 "$failure and .inference_failure.code == \"insufficient_usable_samples\"" \
    "$unseeded_loop" "$unseeded_loop" --target aarch64 --infer rust

run sampled-disagreement 1 "$failure and .inference_failure.code == \"insufficient_usable_samples\" and (has(\"counterexample\") | not)" \
    "$tmp/cases.s:count_up" "$tmp/cases.s:count_down" --target aarch64 --infer rust

reject='.status == "unknown" and .verdict == "reject" and .candidates == 1 and .inference == "rust"
    and .inference_failure == null and (.why | length > 0)'
# The typed observation includes x0 even with an empty explicit observation.
run wrong-typed 1 "$reject" \
    "$a64/const1.s:cst" "$a64/const2.s:cst" --target aarch64 --infer rust --outs ''
run wrong-fp 1 "$reject" \
    "$a64/neon/fp_swap.s:axpy3" "$a64/neon/fp_O2.s:axpy3" --target aarch64 --infer rust --outs ''
run rv64-default 0 "$proved and .candidates > 0" \
    examples/rel/sum.s:sum examples/rel/sum_endptr.s:sum_endptr --target riscv64
