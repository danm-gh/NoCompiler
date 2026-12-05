#!/bin/bash
# Narrow integer arguments and results, calls that never return, or-then-mask
# alignment tests, and dependency callees checked with the selection.
set -euo pipefail
cd "$(dirname "$0")/../../.."
artifacts=$(mktemp -d)
echo "ABI and panic artifacts: $artifacts"
check=(target/release/nocompiler compile --prove --locked --allow-assumptions
    --manifest-path benchmarks/memory-safety/rust-crates/probes/Cargo.toml --bin rust100_probe)

"${check[@]}" --function rust100_probe::arrayvec_push_byte --function rust100_probe::deque_push \
    --function rust100_probe::cast_u64 --function rust100_probe::cast_u32 \
    --artifacts "$artifacts/abi"
jq -e '.functions | all(.[]; .status == "proved")' "$artifacts/abi/current/report.json"
# A u8 argument has the LP64 register range; a bool result needs no claim.
jq -e '.["rust100_probe::arrayvec_push_byte"] | test("0 <= x1 < 256")' "$artifacts/abi/current/entry-contracts.json"

# Bounds-check panics: the call ends the path under the noreturn assumption.
"${check[@]}" --function rust100_probe::ring_pop --function rust100_probe::ring_pop_wide \
    --artifacts "$artifacts/panics"
jq -e '.functions | all(.[]; .status == "proved_assuming")' "$artifacts/panics/current/report.json"
jq -e '.noreturn_assumptions | keys | any(test("panic_bounds_check"))' "$artifacts/panics/current/report.json"
jq -e '.functions[] | .evidence.assumes | any(test("panic_bounds_check"))' "$artifacts/panics/current/report.json"

# The itoa callee is checked with the selection; ryu's f64 argument is reported.
status=0
"${check[@]}" --function rust100_probe::decimal_length --function rust100_probe::ryu_length \
    --artifacts "$artifacts/closure" || status=$?
test "$status" -eq 1
jq -e '.dependency_callees | any(.path == "itoa::<u64 as Unsigned>::fmt")' "$artifacts/closure/current/report.json"
jq -e '.dependency_callees_unsupported | to_entries | any(.value | test("f64"))' \
    "$artifacts/closure/current/report.json"
jq -e '.functions["rust100_probe::ryu_length"].failure.class == "rejected/call-sig/linked_without_contract"' \
    "$artifacts/closure/current/report.json"
