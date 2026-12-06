//! `--export-rejected` (hand-written region proofs, `--region-proof`): a function the checker
//! rejects keeps its definitions in `rejected_export`, never in `export` (acceptance unchanged).

use nocompiler_typed::{asm, check};

fn report(path: &str) -> check::Report {
    let dir = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../tests/typed/corpus");
    let src = std::fs::read_to_string(dir.join(path)).unwrap();
    let prog = asm::parse(&src).unwrap();
    check::check_program(&prog, true).1
}

#[test]
fn rejected_function_keeps_its_definitions() {
    let rep = report("neg_blt_index.s");
    let f = rep.funcs.iter().find(|f| f.name == "get").unwrap();
    assert!(f.error.is_some(), "the corpus expects a rejection");
    assert!(
        f.export.is_none(),
        "a rejected function is never exported as checked"
    );
    assert!(
        f.rejected_export.is_some(),
        "its definitions stay available for a hand proof"
    );
}

#[test]
fn accepted_function_has_no_rejected_export() {
    let rep = report("pos_give_taken.s");
    let accepted: Vec<_> = rep
        .funcs
        .iter()
        .filter(|f| f.error.is_none() && f.export.is_some())
        .collect();
    assert!(!accepted.is_empty());
    for f in accepted {
        assert!(f.rejected_export.is_none(), "{}", f.name);
    }
}
