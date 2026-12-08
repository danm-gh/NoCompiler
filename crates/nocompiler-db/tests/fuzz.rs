//! Robustness regressions for the signature reader.
//!
//! A signature library is the one file in this crate that somebody else wrote.
//! It is produced by a script run over packages nobody here chose, it travels
//! between machines, and it gets checked into other people's repositories, so
//! the reader has to treat it the way the loaders treat a binary: any bytes in,
//! a value or a skipped line out, never a panic, never a hang, and never an
//! allocation the file gets to choose the size of.

use std::time::{Duration, Instant};

use nocompiler_db::signature::{Library, MAX_SIGNATURES};

#[test]
fn a_field_that_cannot_fit_is_skipped_rather_than_wrapped() {
    // Each of these is one plausible-looking line with one impossible field.
    // Skipping the line is the answer; wrapping the value would put a
    // fabricated fingerprint in the library, which is worse than losing it.
    let text = concat!(
        "# nocompiler signatures v1\n",
        "ffffffffffffffffff 0000000000000002 20 too_wide_shape libc.a\n",
        "0000000000000001 zzzzzzzzzzzzzzzz 20 not_hex libc.a\n",
        "0000000000000001 0000000000000002 99999999999 too_many_insns libc.a\n",
        "0000000000000001 0000000000000002 -3 negative_insns libc.a\n",
        "0000000000000001 0000000000000002 20\n",
        "0000000000000003 0000000000000004 20 fine libc.a\n",
    );
    let library = Library::from_text(text);
    assert_eq!(library.len(), 1);
    assert_eq!(library.signatures[0].name, "fine");
    assert!(!library.truncated);
}

#[test]
fn a_file_longer_than_the_cap_stops_at_a_number() {
    // The text form carries no count for a hostile file to lie about, so the
    // bound is on the result. It has to be reported, because a silently
    // truncated library would answer "not found" for real code.
    let mut text = String::from("# nocompiler signatures v1\n");
    for n in 0..64u64 {
        text.push_str(&format!("{n:016x} {n:016x} 30 name{n} src\n"));
    }
    let full = Library::from_text_capped(&text, 1000);
    assert_eq!(full.len(), 64);
    assert!(!full.truncated);

    let capped = Library::from_text_capped(&text, 10);
    assert_eq!(capped.len(), 10);
    assert!(capped.truncated, "a truncated library did not say so");
    // And the ceiling the default reads with is one a real library lives
    // under: every static archive a distribution ships, together, is short of
    // it, so an ordinary file comes back whole.
    let default = Library::from_text_capped(&text, MAX_SIGNATURES);
    assert_eq!(default.len(), 64);
    assert!(!default.truncated);
}

#[test]
fn a_file_that_is_one_enormous_line_is_read_in_bounded_time() {
    // The reader splits on line breaks; a file with none of them is one field
    // a megabyte long, and it must not become quadratic in that length.
    let mut text = String::from("0000000000000001 0000000000000002 20 ");
    text.push_str(&"a".repeat(4 * 1024 * 1024));
    let started = Instant::now();
    let library = Library::from_text(&text);
    assert_eq!(library.len(), 1);
    assert!(
        started.elapsed() < Duration::from_secs(2),
        "one long line took {:?}",
        started.elapsed()
    );
}

#[test]
fn a_library_full_of_one_name_still_refuses_the_coin_flip() {
    // The shape a repeated chunk produces: many signatures, disagreeing. The
    // reader must not turn that into a confident answer downstream.
    let mut text = String::from("# nocompiler signatures v1\n");
    for n in 0..500u64 {
        text.push_str(&format!(
            "0000000000000001 0000000000000002 40 name{n} src\n"
        ));
    }
    let library = Library::from_text(&text);
    assert_eq!(library.len(), 500);
    let a = nocompiler_db::Anchor {
        shape: 1,
        bytes: 2,
        insns: 40,
        abs: nocompiler_core::Addr(0x1000),
        offset: 0,
    };
    assert!(library.identify(&a).is_none(), "500 names named one thing");
}
