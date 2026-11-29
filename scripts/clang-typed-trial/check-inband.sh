#!/bin/bash
# A region whose length is a big-endian header field (decision I43): byte fields, the or of
# disjoint bits, calls that instantiate the byte variables, an explicit-length wrapper, and
# the source annotations `nocompiler.inband` / `nocompiler.ensures`.
set -euo pipefail
cd "$(dirname "$0")/../.."

driver=${NOCOMPILER_CARGO_DRIVER:-target/release/cargo-nocompiler}
checker=${NOCOMPILER_CHECKER:-target/release/nocompiler-typed}
artifacts=$(mktemp -d)
echo "In-band length artifacts: $artifacts"

# 1. Typed assembly: the Rust verdicts, then the Lean kernel proofs of the accepted file.
corpus=tests/typed/corpus
"$checker" check "$corpus/pos_byte_field.s"
for f in neg_byte_field_unchecked neg_byte_field_wrap neg_byte_field_rw; do
    if "$checker" check "$corpus/$f.s" > "$artifacts/$f.log" 2>&1; then
        echo "$f: accepted, but must be rejected" >&2
        exit 1
    fi
done
grep -q 'mem-bounds' "$artifacts/neg_byte_field_unchecked.log"
grep -q 'wrap: REJECTED.*call-cap' "$artifacts/neg_byte_field_wrap.log"
grep -q "a 'u8' field is only allowed on a read-only capability" "$artifacts/neg_byte_field_rw.log"
LD_LLD=${LD_LLD:-$(command -v ld.lld || command -v ld.lld-20)} \
    python3 lean/scripts/kernelcheck.py --checker "$checker" --out "$artifacts/kernel.jsonl" \
    "$corpus/pos_byte_field.s" > /dev/null
for fn in rd caller wrap; do
    jq -e --arg fn "$fn" 'select(.function == $fn) | .result == "proved" and
        .axioms == ["propext", "Classical.choice", "Quot.sound"]' "$artifacts/kernel.jsonl" > /dev/null
done

# 2. C: a blob whose header says how long it is, read through it and through a wrapper that
# lends only an explicit length.
cat > "$artifacts/blob.c" <<'C'
#define NC(text) __attribute__((annotate("nocompiler." text)))
static inline unsigned long be32(const unsigned char *p) {
    return (unsigned)p[0] << 24 | (unsigned)p[1] << 16 | (unsigned)p[2] << 8 | p[3];
}
NC("inband blob 16 be32@4 total")
NC("ensures result = 0 || (blob <= result && result + 1 <= blob + total)")
__attribute__((noinline)) const unsigned char *at(const unsigned char *blob, unsigned long i) {
    return i < be32(blob + 4) ? blob + i : 0;
}
NC("inband blob 16 be32@4 total")
unsigned get(const unsigned char *blob, unsigned long i) {
    const unsigned char *q = at(blob, i);
    return q ? *q : 0;
}
NC("borrow blob n ro")
unsigned get_checked(const unsigned char *blob, unsigned long n, unsigned long i) {
    if (n < 16 || be32(blob + 4) > n) return 0;
    return get(blob, i);
}
NC("inband blob 16 be32@4 total")
unsigned get_unchecked(const unsigned char *blob, unsigned long i) { return blob[i]; }
C
status=0
"$driver" check-c --source "$artifacts/blob.c" --no-source-trace \
    --function at --function get --function get_checked --function get_unchecked \
    --artifacts "$artifacts/blob" || status=$?
test "$status" -eq 1
jq -e '.functions.at.status == "proved" and .functions.get.status == "proved" and
    .functions.get_checked.status == "proved" and
    .functions.get_unchecked.status == "rejected" and
    .functions.get_unchecked.error.rule == "mem-bounds"' "$artifacts/blob/report.json"
jq -e '.functions.get.provenance["0"] == "source-annotation" and
    .functions.get_checked.provenance["0"] == "source-annotation"' "$artifacts/blob/contracts.json"
jq -e '(.get | test("bytes\\[16\\] ro \\{4: u8")) and (.get_checked | test("bytes\\[x1\\] ro"))' \
    "$artifacts/blob/entry-contracts.json"
