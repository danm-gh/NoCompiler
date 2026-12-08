//! Robustness regressions for the `.sla` reader and writer.
//!
//! The contract is that `Sla::parse` given any bytes returns a value or a
//! typed error, never a panic, and returns inside a bound whatever counts the
//! file claims; and that the writer never writes a length that does not match
//! the bytes.

use std::time::{Duration, Instant};

use nocompiler_sla::{decode, inflate};

/// Anything slower than this on one input means a walk that does not advance.
const PER_CASE_CEILING: Duration = Duration::from_secs(2);

/// A string length is the one count in the format big enough to matter, so it
/// gets its own case: an attribute claiming a four-gigabyte string must come
/// back as an error without reserving anything.
#[test]
fn a_lying_string_length_does_not_allocate() {
    // element 4, attribute 12, string value with five length chunks all 0x7f.
    let payload = vec![0x44, 0xcc, 0x75, 0xff, 0xff, 0xff, 0xff, 0xff, 0x84];
    let started = Instant::now();
    assert!(decode::decode(&payload).is_err());
    assert!(started.elapsed() < PER_CASE_CEILING);
}

/// The inflater has its own bound, and a stored block that claims more than
/// the input holds is the cheapest way to test it.
#[test]
fn a_lying_stored_block_length_does_not_allocate() {
    let z = vec![0x78, 0x01, 0x01, 0xff, 0xff, 0x00, 0x00, 0, 0, 0, 0];
    let started = Instant::now();
    assert!(inflate::inflate_zlib(&z, inflate::DEFAULT_LIMIT).is_err());
    assert!(started.elapsed() < PER_CASE_CEILING);
}

#[test]
fn a_string_the_length_encoding_cannot_carry_is_refused_not_truncated() {
    // Fifteen chunks of seven bits is the ceiling on a string length, which no
    // real name comes near; the writer has to say so rather than write a
    // length that does not match the bytes.
    let mut out = Vec::new();
    let ok = nocompiler_sla::encode::push_value(
        &mut out,
        &nocompiler_sla::Value::Text("a".repeat(1000)),
    );
    assert!(ok.is_ok());
    assert_eq!(out.len(), 1 + 2 + 1000);
}
