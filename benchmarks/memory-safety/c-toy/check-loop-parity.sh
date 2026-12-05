#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/../../.."

driver=${NOCOMPILER_CLI:-target/release/nocompiler}
artifacts=$(mktemp -d)
echo "Rust and Clang loop proof artifacts: $artifacts"

cat > "$artifacts/loops.c" <<'C'
unsigned long sum(const unsigned long *p, unsigned long n) {
    unsigned long total = 0;
    for (unsigned long i = 0; i < n; ++i) total += p[i];
    return total;
}

void fill(unsigned long *p, unsigned long n, unsigned long value) {
    for (unsigned long i = 0; i < n; ++i) p[i] = value;
}

void copy(unsigned long *restrict dst, const unsigned long *restrict src, unsigned long n) {
    for (unsigned long i = 0; i < n; ++i) dst[i] = src[i];
}

unsigned long decode(const unsigned char *p, unsigned long n) {
    unsigned long value = 0;
    for (unsigned long i = 0; i < n; ++i) value = (value << 8) | p[i];
    return value;
}

unsigned long unchecked(const unsigned long *p, unsigned long n, unsigned long index) {
    unsigned long total = p[index];
    for (unsigned long i = 0; i < n; ++i) total += p[i];
    return total;
}
C

mkdir -p "$artifacts/rust-src/src"
cat > "$artifacts/rust-src/Cargo.toml" <<'TOML'
[package]
name = "loop_parity"
version = "0.1.0"
edition = "2024"

[workspace]
TOML

cat > "$artifacts/rust-src/src/main.rs" <<'RUST'
#![no_std]
#![no_main]

#[unsafe(no_mangle)]
extern "C" fn _start() -> ! { loop { core::hint::spin_loop(); } }

#[panic_handler]
fn panic(_: &core::panic::PanicInfo<'_>) -> ! { loop { core::hint::spin_loop(); } }

#[inline(never)]
pub fn sum(mut src: &[u64]) -> u64 {
    let mut total = 0u64;
    while let Some((first, rest)) = src.split_first() {
        total = total.wrapping_add(*first);
        src = rest;
    }
    total
}

#[inline(never)]
pub fn fill(mut dst: &mut [u64], value: u64) {
    while let Some((first, rest)) = dst.split_first_mut() {
        *first = value;
        dst = rest;
    }
}

#[inline(never)]
pub fn copy(mut dst: &mut [u64], mut src: &[u64]) {
    while let (Some((to, dst_rest)), Some((from, src_rest))) =
        (dst.split_first_mut(), src.split_first()) {
        *to = *from;
        dst = dst_rest;
        src = src_rest;
    }
}

#[inline(never)]
pub fn decode(mut src: &[u8]) -> u64 {
    let mut value = 0;
    while let Some((first, rest)) = src.split_first() {
        value = (value << 8) | u64::from(*first);
        src = rest;
    }
    value
}
RUST

clang_status=0
"$driver" compile --prove --source "$artifacts/loops.c" --no-source-trace \
    --function sum --function fill --function copy --function decode \
    --artifacts "$artifacts/clang" || clang_status=$?
rust_status=0
"$driver" compile --prove --manifest-path "$artifacts/rust-src/Cargo.toml" --bin loop_parity \
    --llvm-hints --no-source-trace --function loop_parity::sum --function loop_parity::fill \
    --function loop_parity::copy --function loop_parity::decode \
    --artifacts "$artifacts/rust" || rust_status=$?

jq -n \
    --slurpfile clang "$artifacts/clang/current/report.json" \
    --slurpfile rust "$artifacts/rust/current/report.json" \
    --slurpfile clang_contracts "$artifacts/clang/current/entry-contracts.json" \
    --slurpfile rust_contracts "$artifacts/rust/current/entry-contracts.json" '
    def result($entry; $contract):
        {status: $entry.status, reason: ($entry.error.rule // $entry.reason), contract: $contract};
    [("sum", "fill", "copy", "decode") as $name | ("loop_parity::" + $name) as $path |
        {function: $name,
         clang: result($clang[0].functions[$name]; $clang_contracts[0][$name]),
         rust: result($rust[0].functions[$path]; $rust_contracts[0][$path])}]
' > "$artifacts/comparison.json"
cat "$artifacts/comparison.json"
test "$clang_status" -eq 0
test "$rust_status" -le 1
# rustc can lower the slice copy to a memcpy call without a checked signature.
jq -e '
    all(.[]; .rust.status == "proved" or
        (.function == "copy" and .rust.status == "rejected" and .rust.reason == "call-sig"))'     "$artifacts/comparison.json"
jq -e '
    .functions.copy.llvm_loop_regions == {
        "0": {count_argument: 2, extra: 0, stride: 8, alignment: 8, write: true},
        "1": {count_argument: 2, extra: 0, stride: 8, alignment: 8, write: false}
    } and .functions.decode.llvm_loop_regions["0"].stride == 1'     "$artifacts/clang/current/contracts.json"

status=0
"$driver" compile --prove --source "$artifacts/loops.c" --no-source-trace --function unchecked \
    --artifacts "$artifacts/unchecked" || status=$?
test "$status" -eq 1
jq -e '.functions.unchecked.error.rule == "mem-bounds"' "$artifacts/unchecked/current/report.json"
jq -e '.functions.unchecked.llvm_loop_regions["0"].count_argument == 1' \
    "$artifacts/unchecked/current/contracts.json"
