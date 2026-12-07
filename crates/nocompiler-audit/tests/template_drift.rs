//! Template drift without Lean: every checked-in instance of a generated theorem in
//! docs/audit/statements.toml is emitted by a template in its listed generator file. Catches a
//! generator moved to another file (the `template` path) or a template changed without
//! regenerating its instances, before the Lean-backed audit runs.
use std::path::Path;

#[test]
fn checked_in_instances_match_their_templates() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let text = std::fs::read_to_string(root.join("docs/audit/statements.toml")).unwrap();
    let file = nocompiler_audit::parse_file(&text).unwrap();
    let drift: Vec<_> = file
        .theorems
        .iter()
        .filter_map(|t| nocompiler_audit::template_drift(&root, t))
        .collect();
    assert!(drift.is_empty(), "{}", drift.join("\n"));
}
