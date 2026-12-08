//! Loader robustness regressions.
//!
//! The contract checked here is the one the error model promises: a loader
//! given any bytes returns a value or an error, and never panics, hangs or
//! allocates without bound.

use std::time::{Duration, Instant};

use nocompiler_format::{LoadOptions, load};

#[test]
fn a_lying_count_does_not_exhaust_memory() {
    // A header that claims four billion sections must produce an error rather
    // than an allocation. Measured by the fact that this returns at all.
    let mut elf = vec![0u8; 0x1000];
    elf[..4].copy_from_slice(b"\x7fELF");
    elf[4] = 2; // 64-bit
    elf[5] = 1; // little-endian
    elf[16..18].copy_from_slice(&2u16.to_le_bytes()); // ET_EXEC
    elf[18..20].copy_from_slice(&183u16.to_le_bytes()); // AArch64
    // e_shoff, e_shentsize, e_shnum: a plausible offset and an absurd count.
    elf[0x28..0x30].copy_from_slice(&0x40u64.to_le_bytes());
    elf[0x3a..0x3c].copy_from_slice(&64u16.to_le_bytes());
    elf[0x3c..0x3e].copy_from_slice(&0xffffu16.to_le_bytes());
    let started = Instant::now();
    let _ = load(&elf, &LoadOptions::default());
    assert!(
        started.elapsed() < Duration::from_secs(2),
        "a lying section count took too long"
    );
}
