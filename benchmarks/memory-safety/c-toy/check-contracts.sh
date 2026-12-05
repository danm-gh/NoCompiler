#!/bin/bash
# Source annotations, C struct layouts with inferred length invariants, several
# translation units with an assumed C library function, and provenance.
set -euo pipefail
cd "$(dirname "$0")/../../.."

driver=${NOCOMPILER_CLI:-target/release/nocompiler}
artifacts=$(mktemp -d)
echo "Clang contract artifacts: $artifacts"

cat > "$artifacts/annotated.c" <<'C'
#define NC(text) __attribute__((annotate("nocompiler." text)))
NC("borrow p 8*n ro") NC("align p 8")
unsigned long last(const unsigned long *p, unsigned long n) { return n ? p[n - 1] : 0; }
NC("borrow p 8 ro")
unsigned long too_small(const unsigned long *p) { return p[1]; }
struct vec { unsigned long len; unsigned long items[8]; };
unsigned long vec_last(const struct vec *v) { return v->len ? v->items[v->len - 1] : 0; }
int vec_push(struct vec *v, unsigned long x) {
    if (v->len >= 8) return 0;
    v->items[v->len++] = x;
    return 1;
}
C
status=0
"$driver" compile --prove --source "$artifacts/annotated.c" --no-source-trace --infer-type-invariants \
    --function last --function too_small --function vec_last --function vec_push \
    --artifacts "$artifacts/single" || status=$?
test "$status" -eq 1
jq -e '.functions.last.status == "proved" and .functions.vec_last.status == "proved" and
    .functions.vec_push.status == "proved" and
    .functions.too_small.status == "rejected" and .functions.too_small.error.rule == "mem-bounds"' \
    "$artifacts/single/current/report.json"
jq -e '.type_invariants["struct vec"].fields == {"len": "items"}' "$artifacts/single/current/report.json"
jq -e '.functions.last.provenance["0"] == "source-annotation" and
    .functions.vec_last.provenance["0"] == "c-pointee-type"' "$artifacts/single/current/contracts.json"
jq -e '(.vec_last | test("bytes\\[72\\] ro")) and (.vec_push | test("bytes\\[72\\] rw"))' \
    "$artifacts/single/current/entry-contracts.json"

# Two translation units and a C library object with an assumed contract.
cat > "$artifacts/util.c" <<'C'
#define NC(text) __attribute__((annotate("nocompiler." text)))
NC("borrow p 8*n ro") NC("align p 8")
unsigned long sum_words(const unsigned long *p, unsigned long n) {
    unsigned long s = 0;
    for (unsigned long i = 0; i < n; ++i) s += p[i];
    return s;
}
C
cat > "$artifacts/main.c" <<'C'
#define NC(text) __attribute__((annotate("nocompiler." text)))
unsigned long sum_words(const unsigned long *p, unsigned long n);
void *memcpy(void *d, const void *s, unsigned long n);
NC("borrow p 64 ro") NC("align p 8")
unsigned long sum_eight(const unsigned long *p) { return sum_words(p, 8); }
NC("borrow dst 32 rw") NC("borrow src 32 ro")
void copy32(unsigned char *dst, const unsigned char *src) { memcpy(dst, src, 32); }
C
cat > "$artifacts/memcpy.c" <<'C'
void *memcpy(void *d, const void *s, unsigned long n) {
    unsigned char *o = d; const unsigned char *i = s;
    while (n--) *o++ = *i++;
    return d;
}
C
clang -target riscv64-unknown-none-elf -march=rv64ima -mabi=lp64 -mno-relax -mcmodel=medany \
    -ffreestanding -fno-builtin -O2 -c -o "$artifacts/memcpy.o" "$artifacts/memcpy.c"
"$driver" compile --prove --source "$artifacts/main.c" --source "$artifacts/util.c" \
    --link "$artifacts/memcpy.o" --extern-contracts examples/c-typed/libc.contracts \
    --allow-assumptions --no-source-trace --function sum_eight --function copy32 \
    --artifacts "$artifacts/units"
jq -e '.functions.sum_eight.status == "proved_assuming" and
    .functions.copy32.status == "proved_assuming" and
    (.functions.copy32.evidence.assumes | index("memcpy") != null) and
    any(.dependency_callees[]; .symbol == "sum_words" and .status == "proved_assuming")' \
    "$artifacts/units/current/report.json"
