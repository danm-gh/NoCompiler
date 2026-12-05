#!/bin/bash
# Inferred struct length invariants (Houdini) and template loop invariants.
set -euo pipefail
cd "$(dirname "$0")/../../.."
artifacts=$(mktemp -d)
echo "Invariant artifacts: $artifacts"
probe=(target/release/nocompiler compile --prove --locked --allow-assumptions
    --manifest-path benchmarks/memory-safety/rust-crates/probes/Cargo.toml --bin rust100_probe)

# Without inference the deque pop cannot bound its index; with it all three are proved.
status=0
"${probe[@]}" --function rust100_probe::deque_pop --artifacts "$artifacts/plain" || status=$?
test "$status" -eq 1
"${probe[@]}" --infer-type-invariants --function rust100_probe::deque_pop \
    --function rust100_probe::deque_push --function rust100_probe::deque_pop_wide \
    --artifacts "$artifacts/deque"
jq -e '.functions | all(.[]; .status == "proved")' "$artifacts/deque/current/report.json"
jq -e '.type_invariants["arraydeque::ArrayDeque"].preserved_by | length == 3' \
    "$artifacts/deque/current/report.json"

# A ring buffer's head update is a branchless select.
"${probe[@]}" --infer-type-invariants --function rust100_probe::ring_pop \
    --function rust100_probe::ring_push --artifacts "$artifacts/ring"
jq -e '.type_invariants["circular_buffer::FixedCircularBuffer"].source == "candidate" and
    (.type_invariants["circular_buffer::FixedCircularBuffer"].refuted == null)' \
    "$artifacts/ring/current/report.json"

# memrchr's word loop and tail loops get window and join templates.
target/release/nocompiler compile --prove \
    --manifest-path examples/rust-typed/fixtures/memchr_probe/Cargo.toml --bin memchr_probe \
    --function memchr_probe::find_last --artifacts "$artifacts/memrchr"
jq -e '.functions["memchr_probe::find_last"].status == "proved"' "$artifacts/memrchr/current/report.json"
