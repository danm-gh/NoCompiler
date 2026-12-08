//! Specification-parser robustness regressions.
//!
//! A `.slaspec` is input like an executable is input: it arrives from a
//! processor tree somebody else maintains, and a front end that panics or
//! spins on a bad one is a denial of service in whatever loaded it. The
//! contract is the same as the loaders': any bytes in, a value or a typed
//! error out, inside a bounded time and a bounded allocation.

use std::path::Path;
use std::time::{Duration, Instant};

/// No single input may take longer than this. A parser that hits it has a loop
/// that does not advance, which is the bug this catches.
const PER_INPUT: Duration = Duration::from_millis(400);

fn seeds() -> Vec<String> {
    let mut out = vec![
        std::fs::read_to_string(
            Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/data/toy.slaspec"),
        )
        .expect("the toy specification is checked in"),
    ];
    // A second seed that reaches the parts the toy does not: macros, a with
    // block, a disassembly action, labels, branches and unimpl.
    out.push(
        r#"
        @define SIZE "4"
        define endian=little;
        define space ram type=ram_space size=$(SIZE) default;
        define space register type=register_space size=4;
        define register offset=0 size=4 [ r0 r1 r2 sp pc statusreg ];
        define token base(16) op=(10,15) cc=(8,9) rd=(4,7) rs=(0,3) simm8=(0,7) signed;
        define token ext(16) imm16=(0,15);
        define context statusreg mode=(0,1) noflow;
        define pcodeop arctan;
        define bitrange zf=statusreg[10,1];
        attach variables [ rd rs ] [ r0 r1 r2 sp ];
        attach names [ cc ] [ "eq" "ne" "cs" "cc" ];
        macro flags(v) { zf = (v == 0); }
        dest: rel is simm8 [ rel = inst_next + simm8 * 4; ] { export *[ram]:4 rel; }
        with : mode=1 {
          :add rd,rs is op=1 & rd & rs { rd = rd + rs; flags(rd); }
          :ldi rd,imm16 is op=2 & rd; imm16 { rd = imm16:4; }
        }
        :b^cc dest is op=3 & cc & dest { if (zf != 0) goto dest; }
        :loop rd is op=4 & rd { <top> rd = rd - 1; if (rd s> 0) goto <top>; }
        :atan rd,rs is op=5 & rd & rs { rd = arctan(rs); }
        :cache rd is op=6 & rd unimpl
        "#
        .to_string(),
    );
    out
}

/// The checked-in specifications, and one that reaches the constructs the toy
/// does not, parse.
#[test]
fn the_seeds_themselves_parse() {
    for (i, seed) in seeds().iter().enumerate() {
        let spec = nocompiler_sleigh::parse_str(seed)
            .unwrap_or_else(|e| panic!("seed {i} should parse, but {e}"));
        assert!(!spec.constructors.is_empty(), "seed {i} produced nothing");
    }
}

/// An `@include` cycle terminates on the depth limit rather than the stack.
#[test]
fn an_include_cycle_stops_at_the_depth_limit() {
    let mut loader = nocompiler_sleigh::preprocess::MemoryLoader::new();
    loader.insert("a.slaspec", "@include \"b.sinc\"\n");
    loader.insert("b.sinc", "@include \"a.slaspec\"\n");
    let started = Instant::now();
    let result = nocompiler_sleigh::parse_with(
        Path::new("a.slaspec"),
        &mut loader,
        nocompiler_sleigh::Limits::default(),
        &[],
    );
    assert!(started.elapsed() < PER_INPUT);
    let error = result.expect_err("an include cycle is an error");
    assert!(error.message.contains("nests"), "{error}");
}
