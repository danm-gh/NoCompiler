//! Parse coverage of the specification checked in next to this file.

use std::path::{Path, PathBuf};

fn data_dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/data")
}

#[test]
fn a_toy_specification_from_the_manual_parses() {
    let path = data_dir().join("toy.slaspec");
    let spec = nocompiler_sleigh::parse_file(&path).expect("the toy specification parses");
    assert_eq!(spec.endian, nocompiler_sleigh::model::Endian::Big);
    let root = spec.table(spec.root());
    assert_eq!(root.constructors.len(), 3, "and, xor, or");
    // `op2` is a real subtable with three constructors.
    let op2 = match spec.lookup("op2") {
        Some(nocompiler_sleigh::model::Symbol::Table(id)) => id,
        other => panic!("op2 should be a table, found {other:?}"),
    };
    assert_eq!(spec.table(op2).constructors.len(), 3);
}
