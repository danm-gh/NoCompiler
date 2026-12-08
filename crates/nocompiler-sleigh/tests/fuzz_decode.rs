//! Decoding is given hostile input and must not misbehave.
//!
//! The **specification** is a file, and a corrupted one is the worse case: it
//! is the thing that says how far to read, how deep to recurse and how many of
//! everything there are. One that parses but describes a nonsense machine
//! reaches the decoder's own limits, and those must stop it with an error.

use std::time::{Duration, Instant};

use nocompiler_sleigh::{DecodeLimits, Decoder, Spec};

/// A decode must never take longer than this. Generous by three orders of
/// magnitude: a real one is under a microsecond.
const BUDGET: Duration = Duration::from_millis(200);

/// A specification that recurses into its own root table must be stopped by
/// the depth limit rather than by the stack running out.
#[test]
fn unbounded_recursion_is_an_error_rather_than_a_crash() {
    let spec = nocompiler_sleigh::parse_str(
        r#"
define endian=little;
define space ram type=ram_space size=4 default;
define space register type=register_space size=4;
define register offset=0x100 size=4 [ ctxreg ];
define context ctxreg flag=(0,0);
define token instr(8) op=(0,7);
:^instruction is flag=0 & instruction { build instruction; }
:halt is flag=1 & op=0xff { }
"#,
    )
    .expect("parses");
    let mut d = Decoder::new(&spec).with_limits(DecodeLimits {
        max_depth: 8,
        ..DecodeLimits::default()
    });
    // The wrapper never sets `flag`, so it matches itself for ever and the one
    // real constructor, which needs `flag=1`, is never reachable. The depth
    // limit is what stops it, and the caller is told which limit it was.
    let start = Instant::now();
    let err = d.decode(&[0xff], 0).unwrap_err();
    assert!(start.elapsed() < BUDGET);
    assert_eq!(err, nocompiler_sleigh::DecodeError::TooDeep);
}

/// A decoder that is handed a specification with no tables at all says so.
#[test]
fn a_specification_with_no_instruction_table_is_refused() {
    let spec = Spec::default();
    let mut d = Decoder::new(&spec);
    assert_eq!(
        d.decode(&[0, 1, 2, 3], 0).unwrap_err(),
        nocompiler_sleigh::DecodeError::NoRootTable
    );
}
