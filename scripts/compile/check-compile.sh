#!/bin/bash
# `nocompiler compile` end to end: a C file, a C++ file and a Cargo example; the contents
# of -o DIR; exit codes; a re-check of the emitted assembly with `nocompiler safe check`;
# `--prove` on a C file and a Cargo project.
# Build first: cargo build --release -p nocompiler-cli, and the Lean library
# (cd lean && lake build NoCompiler) for the runs that prove.
set -euo pipefail
cd "$(dirname "$0")/../.."
root=$PWD
bin=$(cd "${NOCOMPILER_BIN_DIR:-target/release}" && pwd)
nc=$bin/nocompiler
# a binary older than the sources (e.g. another checkout's target/) gives failures that the
# current code does not have: say so before the first case
if [ -n "$(find crates -name '*.rs' -newer "$nc" -print -quit 2>/dev/null)" ]; then
    echo "WARNING: $nc is older than crates/ sources; rebuild (cargo build --release -p nocompiler-cli) or set NOCOMPILER_BIN_DIR" >&2
fi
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
has "^too_small: REJECTED $out/runs/run-[^/]+/annotated.s:[0-9]+: \[mem-bounds\]"
has '^nosuch: not checked \[unsupported\]'
if grep -q '^prove:' "$tmp/out.txt"; then echo "FAIL: a proof ran without --prove"; exit 1; fi
err_has "^Artifacts: $out/runs/run-[^/]+$"
for file in linked.elf annotated.s report.json contracts.s ledger.json; do test -s "$out/current/$file"; done
test ! -e "$out/current/Proof.lean"
jq -e '.kernel_proof_requested == false and .frontend == "clang" and
    .functions.last.status == "checked" and (.functions.last | has("failure") | not) and
    .functions.too_small.status == "rejected" and .functions.too_small.error.rule == "mem-bounds" and
    .functions.nosuch.status == "unsupported"' "$out/current/report.json"
grep -E '^(last|too_small):' "$tmp/out.txt" | sed -E 's| (.*)/annotated.s:| annotated.s:|; s/\(.*µs\)//' > "$tmp/compile-lines.txt"

echo "== the emitted assembly checks again with safe check"
expect 1 "$nc" safe check "$out/current/annotated.s" --image "$out/current/linked.elf"
grep -E '^(last|too_small):' "$tmp/out.txt" | sed -E 's| (.*)/annotated.s:| annotated.s:|; s/\(.*µs\)//' | diff "$tmp/compile-lines.txt" -
out=$tmp/c-last
expect 0 "$nc" compile "$tmp/src/t.c" --function last -o "$out"
expect 0 "$nc" safe check "$out/current/annotated.s" --image "$out/current/linked.elf"
has '^last: checked'
expect 0 "$nc" safe check "$out/current/annotated.s"
has '^last: checked'

echo "== -o: preserve reviewed contracts and the previous result on build failure"
cp "$out/current/entry-contracts.json" "$out/reviewed.json"
expect 0 "$nc" compile "$tmp/src/t.c" --function last --artifacts "$out" --entry-contracts "$out/reviewed.json"
test -s "$out/reviewed.json"
cp "$out/current/report.json" "$tmp/previous-report.json"
expect 3 "$nc" compile "$tmp/src/broken.c" --function broken -o "$out"
cmp "$tmp/previous-report.json" "$out/current/report.json"
test -s "$out/current/linked.elf"

printf '#!/bin/sh\nexit 2\n' > "$tmp/crash-checker"
chmod +x "$tmp/crash-checker"
expect 3 "$nc" compile "$tmp/src/t.c" --function last --checker "$tmp/crash-checker" -o "$out"
err_has 'without a usable ledger'
cmp "$tmp/previous-report.json" "$out/current/report.json"

echo "== occupied current path fails before compilation"
mkdir "$tmp/occupied"
echo keep > "$tmp/occupied/current"
expect 3 "$nc" compile "$tmp/src/broken.c" --function broken -o "$tmp/occupied"
err_has 'conflicts with the output link'
test "$(cat "$tmp/occupied/current")" = keep

echo "== concurrent runs publish complete, independently retained generations"
out=$tmp/concurrent
"$nc" compile "$tmp/src/t.c" --function last -o "$out" > "$tmp/parallel-a.log" 2>&1 &
first_pid=$!
"$nc" compile "$tmp/src/t.cpp" --function head -o "$out" > "$tmp/parallel-b.log" 2>&1 &
second_pid=$!
wait "$first_pid"
wait "$second_pid"
for log in "$tmp/parallel-a.log" "$tmp/parallel-b.log"; do
    generation=$(sed -n 's/^Artifacts: //p' "$log")
    test -s "$generation/annotated.s"
    test "$(jq -r .elf_sha256 "$generation/report.json")" = "$(sha256sum "$generation/linked.elf" | cut -d' ' -f1)"
done
test "$(jq -r .elf_sha256 "$out/current/report.json")" = "$(sha256sum "$out/current/linked.elf" | cut -d' ' -f1)"

mkdir "$tmp/mine" && echo keep > "$tmp/mine/notes.txt"
expect 0 "$nc" compile "$tmp/src/t.c" --function last -o "$tmp/mine"
test "$(cat "$tmp/mine/notes.txt")" = keep

echo "== default output directory: nocompiler-out/ next to the source"
(cd "$tmp" && expect 0 "$nc" compile src/t.c --function last)
test -s "$tmp/src/nocompiler-out/current/report.json" && test -s "$tmp/src/nocompiler-out/current/linked.elf"

echo "== C++"
out=$tmp/cpp
expect 0 "$nc" compile "$tmp/src/t.cpp" --function head --function _Z5twicem -o "$out"
has '^head: checked' && has '^_Z5twicem: checked'
jq -e '.functions.head.status == "checked" and .functions._Z5twicem.status == "checked"' "$out/current/report.json"

echo "== Rust (Cargo): verdicts under the requested paths"
out=$tmp/rust
expect 0 "$nc" compile "${word_ops[@]}" -o "$out"
has '^word_ops::write_first: checked' && has '^word_ops::read_word: checked'
jq -e '.frontend == "rust" and ([.functions[].status] == ["checked", "checked"])' "$out/current/report.json"
for file in linked.elf annotated.s report.json; do test -s "$out/current/$file"; done
expect 0 "$nc" safe check "$out/current/annotated.s" --image "$out/current/linked.elf"
has 'write_first: checked' && has 'read_word: checked'

echo "== checker retry dies after the first attempt writes a ledger"
out=$tmp/retry
cast_args=(--manifest-path "$root/benchmarks/memory-safety/rust-crates/probes/Cargo.toml" --bin rust100_probe
    --function rust100_probe::cast_u32 --locked --llvm-hints -o "$out")
expect 0 "$nc" compile "${cast_args[@]}"
before=$(readlink "$out/current")
cat > "$tmp/retry-checker" <<'SH'
#!/bin/sh
set -eu
for arg; do ledger=$arg; done
if test -f "$RETRY_LEDGER"; then
    first=$(cat "$RETRY_LEDGER")
    test "$first" != "$ledger"
    test ! -e "$first"
    printf 'second attempt reached\n' >&2
    kill -KILL "$$"
fi
printf '%s\n' "$ledger" > "$RETRY_LEDGER"
jq -n --arg name "$RETRY_SYMBOL" '{global_errors: [], functions: [{name: $name, status: "rejected", error: {rule: "ret-out"}}]}' > "$ledger"
exit 1
SH
chmod +x "$tmp/retry-checker"
RETRY_SYMBOL=$(jq -er '.functions["rust100_probe::cast_u32"].name' "$out/current/report.json")
export RETRY_SYMBOL RETRY_LEDGER="$tmp/first-ledger"
expect 3 "$nc" compile "${cast_args[@]}" --checker "$tmp/retry-checker"
err_has 'second attempt reached'
test "$(readlink "$out/current")" = "$before"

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
expect 2 "$nc" compile "$tmp/src/t.c" --function f --target x86_64
expect 0 "$nc" compile "$tmp/src/t.c" --function last --target riscv64 -o "$tmp/target-rv"

echo "== AArch64: C checked + rejected + C++ + --prove"
out=$tmp/a64-c
expect 1 "$nc" compile --target aarch64 "$tmp/src/t.c" --function last --function too_small --function nosuch -o "$out"
has '^last: checked \([0-9]+ queries'
has "^too_small: REJECTED $out/runs/run-[^/]+/annotated.s:[0-9]+: \[mem-bounds\]"
has '^nosuch: not checked \[unsupported\]'
jq -e '.target == "aarch64-unknown-none-elf" and .frontend == "clang" and
    .functions.last.status == "checked" and
    .functions.too_small.status == "rejected" and .functions.too_small.error.rule == "mem-bounds" and
    .functions.nosuch.status == "unsupported"' "$out/current/report.json"
expect 0 "$nc" compile --target aarch64 "$tmp/src/t.c" --function last -o "$tmp/a64-last"
expect 0 "$nc" safe check --target aarch64 "$tmp/a64-last/current/annotated.s" --image "$tmp/a64-last/current/linked.elf"
has '^last: checked'
out=$tmp/a64-cpp
expect 0 "$nc" compile --target aarch64 "$tmp/src/t.cpp" --function head --function _Z5twicem -o "$out"
has '^head: checked' && has '^_Z5twicem: checked'
out=$tmp/a64-prove
expect 0 "$nc" compile --target aarch64 "$tmp/src/t.c" --function last -o "$out" --prove
has '^last: checked' && has '^prove: '
test -s "$out/current/Proof.lean" && test -s "$out/current/Proof.lean.certs.lean"
jq -e '.kernel_proof_requested == true and .functions.last.status == "proved"' "$out/current/report.json"

if rustup +nightly-2026-09-17 target list --installed | grep -qE '^aarch64-unknown-none(-softfloat)?$'; then
    echo "== AArch64: Rust (Cargo) + --prove"
    out=$tmp/a64-rust
    expect 0 "$nc" compile --target aarch64 "${word_ops[@]}" -o "$out"
    has '^word_ops::write_first: checked' && has '^word_ops::read_word: checked'
    jq -e '.frontend == "rust" and ([.functions[].status] == ["checked", "checked"])' "$out/current/report.json"
    expect 0 "$nc" compile --target aarch64 "${word_ops[@]}" -o "$tmp/a64-rust-prove" --prove
    has '^word_ops::write_first: checked' && has '^prove: '
    jq -e '[.functions[].status] == ["proved", "proved"]' "$tmp/a64-rust-prove/current/report.json"
else
    echo "== AArch64: Rust skipped (install aarch64-unknown-none-softfloat for nightly-2026-09-17)"
    # CI installs the targets and sets this: a skip there is a failure, not a green run
    [ "${NOCOMPILER_REQUIRE_ORACLES:-}" != 1 ] || { echo "NOCOMPILER_REQUIRE_ORACLES=1: target missing" >&2; exit 1; }
fi

echo "== Thumb-2: C, C++, rejection, --prove, and Rust"
cat > "$tmp/src/thumb.c" <<'C'
#define NC(text) __attribute__((annotate("nocompiler." text)))
unsigned int add1(unsigned int x) { return x + 1; }
NC("borrow p 8 ro") NC("align p 4")
unsigned int get2(const unsigned int *p) { return p[1]; }
NC("borrow p 4 ro") NC("align p 4")
unsigned int too_small(const unsigned int *p) { return p[1]; }
C
cat > "$tmp/src/thumb.cpp" <<'CPP'
extern "C" unsigned int add3(unsigned int x) { return x + 3; }
extern "C" unsigned int twice32(unsigned int x) { return 2 * x; }
CPP
out=$tmp/thumb-c
expect 0 "$nc" compile --target thumb "$tmp/src/thumb.c" --function add1 --function get2 -o "$out"
has '^add1: checked' && has '^get2: checked'
jq -e '.target == "thumbv7em-none-eabi" and .frontend == "clang" and
    .functions.add1.status == "checked" and .functions.get2.status == "checked"' "$out/current/report.json"
expect 0 "$nc" safe check --target thumb "$out/current/annotated.s" --image "$out/current/linked.elf"
out=$tmp/thumb-rej
expect 1 "$nc" compile --target thumb "$tmp/src/thumb.c" --function too_small -o "$out"
has '^too_small: REJECTED .* \[mem-bounds\]'
jq -e '.functions.too_small.status == "rejected" and .functions.too_small.error.rule == "mem-bounds"' "$out/current/report.json"
out=$tmp/thumb-cpp
expect 0 "$nc" compile --target thumb "$tmp/src/thumb.cpp" --function add3 --function twice32 -o "$out"
has '^add3: checked' && has '^twice32: checked'
out=$tmp/thumb-prove
expect 0 "$nc" compile --target thumb "$tmp/src/thumb.c" --function get2 -o "$out" --prove
has '^get2: checked' && has '^prove: '
test -s "$out/current/Proof.lean"
jq -e '.kernel_proof_requested == true and .functions.get2.status == "proved"' "$out/current/report.json"

if rustup +nightly-2026-09-17 target list --installed | grep -qE '^thumbv7em-none-eabi(hf)?$'; then
    mkdir -p "$tmp/thumb-rust/src"
    cat > "$tmp/thumb-rust/Cargo.toml" <<'TOML'
[package]
name = "thumb_ops"
version = "0.1.0"
edition = "2024"

[workspace]
TOML
    cat > "$tmp/thumb-rust/src/main.rs" <<'RS'
#![no_std]
#![no_main]

#[inline(never)]
pub fn write_first(words: &mut [u32; 4], value: u32) {
    unsafe { words.as_mut_ptr().write(value) };
}

#[inline(never)]
pub fn read_word(word: &u32) -> u32 {
    unsafe { core::ptr::from_ref(word).read() }
}

#[unsafe(no_mangle)]
extern "C" fn _start() -> ! {
    let mut words = [0u32; 4];
    write_first(&mut words, core::hint::black_box(42));
    core::hint::black_box(read_word(&words[0]));
    loop {
        core::hint::spin_loop();
    }
}

#[panic_handler]
fn panic(_: &core::panic::PanicInfo<'_>) -> ! {
    loop {
        core::hint::spin_loop();
    }
}
RS
    thumb_rust=(--manifest-path "$tmp/thumb-rust/Cargo.toml" --bin thumb_ops
        --function thumb_ops::write_first --function thumb_ops::read_word)
    expect 0 "$nc" compile --target thumb "${thumb_rust[@]}" -o "$tmp/thumb-rust-out"
    has '^thumb_ops::write_first: checked' && has '^thumb_ops::read_word: checked'
    jq -e '.frontend == "rust" and ([.functions[].status] == ["checked", "checked"])' "$tmp/thumb-rust-out/current/report.json"
    expect 0 "$nc" compile --target thumb "${thumb_rust[@]}" -o "$tmp/thumb-rust-prove" --prove
    has '^thumb_ops::write_first: checked' && has '^prove: '
    jq -e '[.functions[].status] == ["proved", "proved"]' "$tmp/thumb-rust-prove/current/report.json"
else
    echo "== Thumb-2: Rust skipped (install thumbv7em-none-eabihf for nightly-2026-09-17)"
    # CI installs the targets and sets this: a skip there is a failure, not a green run
    [ "${NOCOMPILER_REQUIRE_ORACLES:-}" != 1 ] || { echo "NOCOMPILER_REQUIRE_ORACLES=1: target missing" >&2; exit 1; }
fi
expect 3 "$nc" compile "$tmp/src/missing.c" --function f -o "$tmp/missing"
err_has 'no such file'
expect 3 "$nc" compile "$tmp/src/broken.c" --function broken -o "$tmp/broken"

echo "== --prove: the Lean record and the proof module"
out=$tmp/prove
expect 0 "$nc" compile "$tmp/src/t.c" --function last -o "$out" --prove
has '^last: checked' && has '^prove: prog_meets'
test -s "$out/current/Proof.lean" && test -s "$out/current/Proof.lean.certs.lean"
jq -e '.kernel_proof_requested == true and .functions.last.status == "proved"' "$out/current/report.json"

proved_generation=$(sed -n 's/^Artifacts: //p' "$tmp/err.txt")
expect 0 "$nc" compile "$tmp/src/t.c" --function last -o "$out"
test ! -e "$out/current/Proof.lean"
test -s "$proved_generation/Proof.lean"
test "$(jq -r '.functions.last.evidence.lean_module' "$proved_generation/report.json")" = "$proved_generation/Proof.lean.certs.lean"

echo "== --prove on a Cargo project"
expect 0 "$nc" compile "${word_ops[@]}" -o "$tmp/rust-prove" --prove
has '^word_ops::write_first: checked' && has '^word_ops::read_word: checked' && has '^prove: '
jq -e '[.functions[].status] == ["proved", "proved"]' "$tmp/rust-prove/current/report.json"

echo "check-compile: all passed"
