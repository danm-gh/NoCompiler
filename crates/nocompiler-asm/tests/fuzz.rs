//! Robustness regressions for the assembler's text path.
//!
//! The contract checked here is the one the error model promises, and it is
//! the whole reason the parser has its own bounds: given any text at all, the
//! assembler returns bytes or a typed error, and never panics, hangs, or
//! allocates from a number the text chose.

use std::time::{Duration, Instant};

use nocompiler_asm::{assemble, assemble_all, error::MAX_TEXT, pad};
use nocompiler_core::{Addr, Arch};

fn arches() -> [Arch; 2] {
    [Arch::X86_64, Arch::AArch64]
}

/// Every input is bounded before anything is allocated from it, so the time
/// one line takes cannot depend on what the line says.
#[test]
fn a_hostile_line_is_bounded_in_time_and_length() {
    let cases = [
        "mov ".to_string() + &"rax, ".repeat(4000),
        "mov rax, 0x".to_string() + &"f".repeat(4000),
        "[".repeat(4000),
        "mov rax, ".to_string() + &"[".repeat(400),
        "b".to_string() + &".".repeat(4000),
        "\0".repeat(4000),
        "mov\trax, [rax + ".to_string() + &"1*rcx + ".repeat(1000) + "0]",
    ];
    for text in cases {
        for arch in arches() {
            let started = Instant::now();
            let r = assemble(&arch, &text, Addr(0x1000));
            assert!(
                started.elapsed() < Duration::from_millis(100),
                "{arch:?} took too long on {} bytes",
                text.len()
            );
            // Anything this long is refused, and the refusal says why.
            if text.len() > MAX_TEXT {
                assert!(r.is_err(), "{arch:?} accepted {} bytes", text.len());
            }
        }
    }
}

/// A multi-line paste is the same contract, once per line.
#[test]
fn a_block_of_text_assembles_line_by_line() {
    let block = "push\trbp\nmov\trbp, rsp\n# a note\n\nsub\trsp, 0x20\npop\trbp\nret\n";
    let bytes = assemble_all(&Arch::X86_64, block, Addr(0x1000)).expect("block");
    assert_eq!(
        bytes,
        [0x55, 0x48, 0x89, 0xe5, 0x48, 0x83, 0xec, 0x20, 0x5d, 0xc3]
    );

    let a64 = "stp\tx29, x30, [sp, #-16]!\nmov\tx29, sp\nldp\tx29, x30, [sp], #16\nret\n";
    let bytes = assemble_all(&Arch::AArch64, a64, Addr(0x1000)).expect("block");
    assert_eq!(bytes.len(), 16);
}

/// Padding is exact or it is refused; a patch that pads the wrong length has
/// left a hole in the middle of a function.
#[test]
fn padding_is_exactly_the_length_asked_for() {
    for n in 0..256usize {
        let p = pad(&Arch::X86_64, n).expect("x86 pads any length");
        assert_eq!(p.len(), n);
        match pad(&Arch::AArch64, n) {
            Ok(p) => {
                assert_eq!(n % 4, 0);
                assert_eq!(p.len(), n);
            }
            Err(_) => assert_ne!(n % 4, 0),
        }
    }
}
