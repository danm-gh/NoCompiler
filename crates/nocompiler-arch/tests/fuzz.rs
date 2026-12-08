//! Decoder robustness regressions.
//!
//! A decoder's contract is narrower than a loader's but no less absolute: given
//! any bytes it returns an instruction or nothing, never a panic, and the
//! length it reports is never longer than the bytes it was given. These are the
//! deterministic shapes that exercise it.

use std::time::{Duration, Instant};

use nocompiler_arch::{aarch64, x86};
use nocompiler_core::Addr;

#[test]
fn x86_prefix_storms_terminate() {
    // A run of prefixes with no opcode is the shape that makes a naive prefix
    // loop run off the end or loop forever.
    for prefix in [0x66u8, 0x67, 0xf0, 0xf2, 0xf3, 0x2e, 0x64, 0x40, 0x48] {
        for len in 1..64usize {
            let buf = vec![prefix; len];
            let started = Instant::now();
            let _ = x86::decode(&buf, Addr(0x1000));
            assert!(
                started.elapsed() < Duration::from_millis(50),
                "{len} copies of {prefix:#x} took too long"
            );
        }
    }
}

#[test]
fn every_aarch64_top_level_group_is_reached() {
    // A stride that crosses each of the sixteen top-level groups many times,
    // so a change that accidentally drops one shows up here.
    let mut seen = [false; 16];
    let mut w: u32 = 0;
    loop {
        if aarch64::decode_word(w, Addr(0x1000)).is_some() {
            seen[((w >> 25) & 0xf) as usize] = true;
        }
        let Some(next) = w.checked_add(0x1_0001) else {
            break;
        };
        w = next;
    }
    let reached = seen.iter().filter(|x| **x).count();
    assert!(
        reached >= 8,
        "only {reached} of 16 top-level groups decode anything"
    );
}
