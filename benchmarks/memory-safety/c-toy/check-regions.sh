#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/../../.."

driver=${NOCOMPILER_CLI:-target/release/nocompiler}
artifacts=$(mktemp -d)
echo "Clang pointer region proof artifacts: $artifacts"

cat > "$artifacts/arrays.cpp" <<'CPP'
extern "C" unsigned long lookup(const unsigned long (&words)[8], unsigned long index) {
    return index < 8 ? words[index] : 0;
}
extern "C" void clear(unsigned long (&words)[8], unsigned long index) {
    if (index < 8) words[index] = 0;
}
extern "C" unsigned long unchecked(const unsigned long (&words)[8], unsigned long index) {
    return words[index];
}
CPP

"$driver" compile --prove --source "$artifacts/arrays.cpp" --no-source-trace \
    --function lookup --function clear --artifacts "$artifacts/guarded"
jq -e '.functions.lookup.status == "proved" and .functions.clear.status == "proved"' \
    "$artifacts/guarded/current/report.json"
jq -e '
    (.functions.lookup.llvm_pointer_regions["0"] == {bytes:64,alignment:8,read_only:true})
    and (.functions.clear.llvm_pointer_regions["0"] == {bytes:64,alignment:8,read_only:false})
' "$artifacts/guarded/current/contracts.json"

status=0
"$driver" compile --prove --source "$artifacts/arrays.cpp" --no-source-trace \
    --function unchecked --artifacts "$artifacts/unguarded" || status=$?
test "$status" -eq 1
jq -e '.functions.unchecked.status == "rejected" and .functions.unchecked.error.rule == "mem-bounds"' \
    "$artifacts/unguarded/current/report.json"
