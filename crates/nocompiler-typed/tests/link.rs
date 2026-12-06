//! `link`: the whole-program checks across files (S5 over all files, declarations against
//! definitions).

use nocompiler_typed::check::{Options, Rule};
use nocompiler_typed::link::link;

fn f(name: &str, src: &str) -> (String, String) {
    (name.to_string(), src.to_string())
}

const F: &str = "#: fn f [] stack 0\n#: fn g [] stack 0\nf:\n    tail g\n";
const G: &str = "#: fn g [] stack 0\n#: fn f [] stack 0\ng:\n    tail f\n";

#[test]
fn a_cycle_across_files_is_rejected() {
    let r = link(&[f("f.s", F), f("g.s", G)], Options::default());
    assert!(!r.ok());
    assert!(r.errors.iter().any(|(_, e)| e.rule == Rule::Recursion));
    // each file alone is fine
    assert!(
        link(&[f("f.s", F)], Options::default())
            .errors
            .iter()
            .any(|(_, e)| e.rule == Rule::Sig)
    );
}

#[test]
fn declarations_must_match_and_exist() {
    let def = "#: fn h [n] in a0: int(n) out a0: int(n) stack 0\nh:\n    ret\n";
    let ok = "#: fn h [n] in a0: int(n) out a0: int(n) stack 0\n#: fn k [] frame 16 slots 8 stack 16\nk:\n    addi sp, sp, -16\n    sd ra, 8(sp)\n    call h\n    ld ra, 8(sp)\n    addi sp, sp, 16\n    ret\n";
    let r = link(&[f("h.s", def), f("k.s", ok)], Options::default());
    assert!(r.ok(), "{:?}", r.errors);
    let bad = ok.replace("out a0: int(n)", "out a0: int(n + 1)");
    let r = link(&[f("h.s", def), f("k.s", &bad)], Options::default());
    assert!(
        r.errors
            .iter()
            .any(|(_, e)| e.rule == Rule::Sig && e.msg.contains("differs"))
    );
    let r = link(&[f("k.s", ok)], Options::default());
    assert!(
        r.errors
            .iter()
            .any(|(_, e)| e.msg.contains("defined in none"))
    );
}

#[test]
fn only_reachable_calls_require_a_contract() {
    use nocompiler_typed::{asm, check, export};

    let source = "#: fn f [x] in a0: int(x) where x = 0 stack 0
f:
    beq a0, zero, .Lreturn
    call missing
.Lreturn:
    ret
";
    let prog = asm::parse(source).unwrap();
    let (checker, report) = check::check_program_opts(&prog, Options::default());
    assert!(report.ok(), "{:?}", report.funcs[0].error);
    assert_eq!(export::callees_in(&prog, "f"), vec!["missing"]);
    assert!(export::checked_callees_in(&prog, &report, "f").is_empty());
    assert!(export::closed(&prog, &report));
    assert_eq!(
        export::externals(&prog, &checker, &report, &Default::default()),
        Some(vec![])
    );
    assert!(link(&[f("f.s", source)], Options::default()).ok());

    let reachable = source.replace("where x = 0 ", "");
    let report = link(&[f("f.s", &reachable)], Options::default());
    assert!(
        report
            .errors
            .iter()
            .any(|(_, e)| e.rule == Rule::CallSig && e.callee.as_deref() == Some("missing"))
    );
}

#[test]
fn thumb_direct_call_across_files() {
    let directory = tempfile::tempdir().unwrap();
    let caller = directory.path().join("caller.s");
    let callee = directory.path().join("callee.s");
    let source = include_str!("../../../tests/typed/corpus/thumb/direct_call.s");
    let (declarations, code) = source.split_once(".syntax unified").unwrap();
    let (caller_sig, callee_sig) = declarations.split_once("#: fn inc [x]").unwrap();
    let (caller_code, callee_code) = code.split_once(".globl inc").unwrap();
    std::fs::write(&caller, format!("{caller_sig}.syntax unified{caller_code}")).unwrap();
    std::fs::write(
        &callee,
        format!("#: fn inc [x]{callee_sig}.syntax unified\n.thumb\n.text\n.globl inc{callee_code}"),
    )
    .unwrap();

    let output = std::process::Command::new(env!("CARGO_BIN_EXE_nocompiler-typed"))
        .args(["link", "--target", "thumb"])
        .arg(&caller)
        .arg(&callee)
        .output()
        .unwrap();
    assert!(output.status.success(), "{output:?}");
    let report = String::from_utf8(output.stdout).unwrap();
    assert!(report.contains("inc: checked"));
    assert!(report.contains("call_inc: checked"));
}
