//! Command-line behaviour that needs no RV64 toolchain. The builds themselves are tested
//! by scripts/compile/check-compile.sh and the trial scripts.
use std::process::{Command, Output};

fn frontend(args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_cargo-nocompiler"))
        .args(args)
        .output()
        .unwrap()
}

#[test]
fn check_c_prints_one_deprecation_line() {
    let dir = tempfile::tempdir().unwrap();
    let artifacts = dir.path().join("a");
    let out = frontend(&[
        "nocompiler",
        "check-c",
        "--source",
        "/nonexistent/t.c",
        "--function",
        "f",
        "--artifacts",
        artifacts.to_str().unwrap(),
    ]);
    let stderr = String::from_utf8_lossy(&out.stderr);
    let lines: Vec<_> = stderr
        .lines()
        .filter(|l| l.contains("deprecated"))
        .collect();
    assert_eq!(lines.len(), 1, "{stderr}");
    assert!(lines[0].contains("nocompiler compile FILE.c"), "{stderr}");
}

#[test]
fn check_does_not_print_the_deprecation_line() {
    let out = frontend(&["nocompiler", "check", "--function", "f"]);
    assert_eq!(out.status.code(), Some(2));
    assert!(!String::from_utf8_lossy(&out.stderr).contains("deprecated"));
}

#[test]
fn compile_exit_codes_for_usage_and_input_errors() {
    for (args, code, needle) in [
        (&["compile", "--function", "f"][..], 2, "no input"),
        (
            &["compile", "a.rs", "--function", "f"][..],
            2,
            "accepted inputs",
        ),
        (
            &["compile", "a.c", "--bin", "x", "--function", "f"][..],
            2,
            "both",
        ),
        (
            &["compile", "a.c", "--function", "f", "--target", "aarch64"][..],
            2,
            "aarch64",
        ),
        (&["compile", "a.c"][..], 2, "--function"),
        (
            &["compile", "/nonexistent/a.c", "--function", "f"][..],
            3,
            "no such file",
        ),
    ] {
        let out = frontend(args);
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert_eq!(out.status.code(), Some(code), "{args:?}: {stderr}");
        assert!(stderr.contains(needle), "{args:?}: {stderr}");
    }
}

#[test]
fn compile_help_documents_the_output_directory() {
    let out = frontend(&["compile", "--help"]);
    assert_eq!(out.status.code(), Some(0));
    let help = String::from_utf8_lossy(&out.stdout);
    for item in [
        "nocompiler compile",
        "verified.elf",
        "annotated.s",
        "report.json",
        "Proof.lean",
        "--prove",
        "Exit codes",
    ] {
        assert!(help.contains(item), "{item}: {help}");
    }
}
