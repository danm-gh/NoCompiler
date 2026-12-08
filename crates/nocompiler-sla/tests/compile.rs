//! The compiler over the committed fixture specifications: what it writes must
//! read back, with every symbol named and every constructor counted.

mod sleighc;

use std::path::Path;

use nocompiler_sla::Sla;

/// A compiled specification has to survive being written and read on the same
/// terms as one Ghidra produced: the fixtures are small enough to check by
/// hand and they are committed, so this is the fast gate.
#[test]
fn the_committed_fixtures_compile() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/data");
    let mut any = false;
    for name in ["minimal", "tokens", "subtable"] {
        let sinc = dir.join(format!("{name}.sinc"));
        if !sinc.is_file() {
            continue;
        }
        any = true;
        let text = std::fs::read_to_string(&sinc).expect("readable");
        let text = text.replace("$(ENDIAN)", "little");
        let spec = nocompiler_sleigh::parse_str(&text).expect("the fixture source parses");
        let (bytes, report) = sleighc::compile_to_bytes(&spec).expect("compiles");
        let back = Sla::parse(&bytes).expect("reads back");
        assert!(back.check().is_empty(), "{name}: {:?}", back.check());
        assert_eq!(
            back.program.constructor_count(),
            report.constructors,
            "{name}"
        );
        assert!(
            back.program.symbols.iter().all(|s| s.name.is_some()),
            "{name}"
        );
        println!(
            "{name}: {} symbols, {} constructors, {} bytes",
            back.program.symbols.len(),
            report.constructors,
            bytes.len()
        );
    }
    assert!(any, "the fixture sources should be present");
}

/// Write one compiled language to a file, for diffing against the reference
/// compiler's output by hand. `NOCOMPILER_SPEC` names the `.slaspec`, `NOCOMPILER_OUT` the
/// file to write. A diagnostic, not a gate.
#[test]
#[ignore = "diagnostic: writes one compiled language to NOCOMPILER_OUT"]
fn write_one_compiled_language() {
    let Ok(spec_path) = std::env::var("NOCOMPILER_SPEC") else {
        println!("set NOCOMPILER_SPEC and NOCOMPILER_OUT");
        return;
    };
    let out = std::env::var("NOCOMPILER_OUT").unwrap_or_else(|_| "out.sla".into());
    let spec = nocompiler_sleigh::parse_file(Path::new(&spec_path)).expect("parses");
    let (bytes, report) = sleighc::compile_to_bytes(&spec).expect("compiles");
    std::fs::write(&out, &bytes).expect("writes");
    println!(
        "{out}: {} bytes, {} constructors, {} without p-code",
        bytes.len(),
        report.constructors,
        report.without_semantics
    );
    for n in &report.notes {
        println!("  {n}");
    }
}
