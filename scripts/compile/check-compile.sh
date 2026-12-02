#!/bin/bash
# `nocompiler compile` end to end: a C file, a C++ file and a Cargo example; the contents
# of -o DIR; exit codes; a re-check of the emitted assembly with `nocompiler safe check`;
# the `cargo nocompiler check` alias and the deprecated `check-c`; one `--prove` run.
# Build first: cargo build --release -p cargo-nocompiler -p nocompiler-cli, and the Lean
# library (cd lean && lake build NoCompiler) for the three runs that prove.
set -euo pipefail
cd "$(dirname "$0")/../.."
root=$PWD
bin=$(cd "${NOCOMPILER_BIN_DIR:-target/release}" && pwd)
nc=$bin/nocompiler
tmp=$(mktemp -d)
echo "compile artifacts: $tmp"

# expect CODE COMMAND...: run COMMAND, keep its output in $tmp/out.txt and $tmp/err.txt,
# and fail unless it exits with CODE.
expect() {
    local want=$1 got=0
    shift
    "$@" > "$tmp/out.txt" 2> "$tmp/err.txt" || got=$?
    if [ "$got" -ne "$want" ]; then
        echo "FAIL: expected exit $want, got $got: $*"
        cat "$tmp/out.txt" "$tmp/err.txt"
        exit 1
    fi
}
has() { grep -qE -- "$1" "$tmp/out.txt" || { echo "FAIL: stdout lacks /$1/"; cat "$tmp/out.txt"; exit 1; }; }
err_has() { grep -qE -- "$1" "$tmp/err.txt" || { echo "FAIL: stderr lacks /$1/"; cat "$tmp/err.txt"; exit 1; }; }

mkdir -p "$tmp/src"
cat > "$tmp/src/t.c" <<'C'
#define NC(text) __attribute__((annotate("nocompiler." text)))
NC("borrow p 8*n ro") NC("align p 8")
unsigned long last(const unsigned long *p, unsigned long n) { return n ? p[n - 1] : 0; }
NC("borrow p 8 ro")
unsigned long too_small(const unsigned long *p) { return p[1]; }
C
cat > "$tmp/src/t.cpp" <<'CPP'
template <typename T> static T first(const T *p, unsigned long n) { return n ? p[0] : 0; }
extern "C" __attribute__((annotate("nocompiler.borrow p 8*n ro"), annotate("nocompiler.align p 8")))
unsigned long head(const unsigned long *p, unsigned long n) { return first(p, n); }
unsigned long twice(unsigned long x) { return 2 * x; }
CPP
printf 'int broken(void) { return }\n' > "$tmp/src/broken.c"
word_ops=(--manifest-path "$root/examples/rust-typed/fixtures/word_ops/Cargo.toml" --bin word_ops
    --function word_ops::write_first --function word_ops::read_word)

echo "== C: one checked, one rejected, one not found; exit 1"
out=$tmp/c
expect 1 "$nc" compile "$tmp/src/t.c" --function last --function too_small --function nosuch -o "$out"
has '^last: checked \([0-9]+ queries'
has "^too_small: REJECTED $out/annotated.s:[0-9]+: \[mem-bounds\]"
has '^nosuch: not checked \[unsupported\]'
if grep -q '^prove:' "$tmp/out.txt"; then echo "FAIL: a proof ran without --prove"; exit 1; fi
err_has "^Artifacts: $out$"
for file in verified.elf annotated.s report.json contracts.s ledger.json; do test -s "$out/$file"; done
test ! -e "$out/Proof.lean"
jq -e '.kernel_proof_requested == false and .frontend == "clang" and
    .functions.last.status == "checked" and (.functions.last | has("failure") | not) and
    .functions.too_small.status == "rejected" and .functions.too_small.error.rule == "mem-bounds" and
    .functions.nosuch.status == "unsupported"' "$out/report.json"
grep -E '^(last|too_small):' "$tmp/out.txt" | sed 's/(.*µs)//' > "$tmp/compile-lines.txt"

echo "== the emitted assembly checks again with safe check"
expect 1 "$nc" safe check "$out/annotated.s" --image "$out/verified.elf"
grep -E '^(last|too_small):' "$tmp/out.txt" | sed 's/(.*µs)//' | diff "$tmp/compile-lines.txt" -
out=$tmp/c-last
expect 0 "$nc" compile "$tmp/src/t.c" --function last -o "$out"
expect 0 "$nc" safe check "$out/annotated.s" --image "$out/verified.elf"
has '^last: checked'
expect 0 "$nc" safe check "$out/annotated.s"
has '^last: checked'

echo "== -o: a directory this command wrote is replaced, any other is refused"
touch "$out/stale"
expect 0 "$nc" compile "$tmp/src/t.c" --function last --artifacts "$out"
test ! -e "$out/stale" && test -s "$out/report.json"
mkdir "$tmp/mine" && echo keep > "$tmp/mine/notes.txt"
expect 2 "$nc" compile "$tmp/src/t.c" --function last -o "$tmp/mine"
err_has 'not written by `nocompiler compile`'
test "$(cat "$tmp/mine/notes.txt")" = keep

echo "== default output directory: nocompiler-out/ next to the source"
(cd "$tmp" && expect 0 "$nc" compile src/t.c --function last)
test -s "$tmp/src/nocompiler-out/report.json" && test -s "$tmp/src/nocompiler-out/verified.elf"

echo "== C++"
out=$tmp/cpp
expect 0 "$nc" compile "$tmp/src/t.cpp" --function head --function _Z5twicem -o "$out"
has '^head: checked' && has '^_Z5twicem: checked'
jq -e '.functions.head.status == "checked" and .functions._Z5twicem.status == "checked"' "$out/report.json"

echo "== Rust (Cargo): verdicts under the requested paths"
out=$tmp/rust
expect 0 "$nc" compile "${word_ops[@]}" -o "$out"
has '^word_ops::write_first: checked' && has '^word_ops::read_word: checked'
jq -e '.frontend == "rust" and ([.functions[].status] == ["checked", "checked"])' "$out/report.json"
for file in verified.elf annotated.s report.json; do test -s "$out/$file"; done
expect 0 "$nc" safe check "$out/annotated.s" --image "$out/verified.elf"
has 'write_first: checked' && has 'read_word: checked'

echo "== usage errors exit 2, bad input exits 3"
expect 2 "$nc" compile --function f
err_has 'no input; accepted inputs'
expect 2 "$nc" compile "$tmp/src/t.c"
expect 2 "$nc" compile lib.rs --function f
err_has 'accepted inputs'
expect 2 "$nc" compile notes.txt --function f
err_has 'unknown input kind'
expect 2 "$nc" compile foo.s --function f
err_has 'nocompiler safe check'
expect 2 "$nc" compile "$tmp/src/t.c" --bin word_ops --function f
err_has 'both source files and a Cargo project'
expect 2 "$nc" compile --manifest-path "$root/examples/rust-typed/fixtures/word_ops/Cargo.toml" --function f
err_has 'needs --bin'
expect 2 "$nc" compile "$tmp/src/t.c" --function f --profile dev
err_has '--profile applies to Cargo input only'
expect 2 "$nc" compile "$tmp/src/t.c" --function f --target aarch64
expect 0 "$nc" compile "$tmp/src/t.c" --function last --target riscv64 -o "$tmp/target-rv"
expect 3 "$nc" compile "$tmp/src/missing.c" --function f -o "$tmp/missing"
err_has 'no such file'
expect 3 "$nc" compile "$tmp/src/broken.c" --function broken -o "$tmp/broken"

echo "== --prove: the Lean record and the proof module"
out=$tmp/prove
expect 0 "$nc" compile "$tmp/src/t.c" --function last -o "$out" --prove
has '^last: checked' && has '^prove: prog_meets'
test -s "$out/Proof.lean" && test -s "$out/Proof.lean.certs.lean"
jq -e '.kernel_proof_requested == true and .functions.last.status == "proved"' "$out/report.json"

echo "== cargo nocompiler check: the alias proves, as before"
expect 0 env PATH="$bin:$PATH" cargo nocompiler check "${word_ops[@]}" --artifacts "$tmp/alias"
has '^Artifacts: ' && has '^word_ops::write_first: proved$' && has '^word_ops::read_word: proved$'
jq -e '[.functions[].status] == ["proved", "proved"]' "$tmp/alias/report.json"

echo "== cargo nocompiler check-c: still works, with one deprecation line"
expect 0 "$bin/cargo-nocompiler" check-c --source "$tmp/src/t.c" --function last --artifacts "$tmp/check-c"
has '^last: proved$'
test "$(grep -c 'deprecated' "$tmp/err.txt")" -eq 1
err_has '^cargo nocompiler check-c is deprecated: use `nocompiler compile FILE.c'
jq -e '.functions.last.status == "proved"' "$tmp/check-c/report.json"

echo "check-compile: all passed"
