#!/bin/bash
# Same-module callees outside the selection: a callee returning a pointer is checked with
# the selection; a callee whose ABI is unsupported is reported with the reason.
set -euo pipefail
cd "$(dirname "$0")/../.."

driver=${NOCOMPILER_CARGO_DRIVER:-target/release/cargo-nocompiler}
artifacts=$(mktemp -d)
echo "Clang closure artifacts: $artifacts"

cat > "$artifacts/closure.c" <<'C'
#define NC(text) __attribute__((annotate("nocompiler." text)))
__attribute__((noinline))
const unsigned char *at(const unsigned char *p, unsigned long n, unsigned long i) {
    return i < n ? p + i : 0;
}
struct big { unsigned long w[4]; };
__attribute__((noinline)) struct big make(unsigned long x) {
    struct big b = {{x, x, x, x}};
    return b;
}
NC("borrow p n ro")
int present(const unsigned char *p, unsigned long n, unsigned long i) { return at(p, n, i) != 0; }
unsigned long first(unsigned long x) { return make(x).w[0]; }
C
status=0
"$driver" check-c --source "$artifacts/closure.c" --no-source-trace \
    --function present --function first --artifacts "$artifacts/out" || status=$?
test "$status" -eq 1
jq -e '(.functions | map(select(.name == "present"))[0].status == "proved") and
    (.functions | map(select(.name == "first"))[0].error.rule == "call-sig")' \
    "$artifacts/out/report.json"
jq -e 'any(.dependency_callees[]; .symbol == "at" and .status == "proved") and
    (.dependency_callees_unsupported.make | test("ABI attribute"))' "$artifacts/out/report.json"
