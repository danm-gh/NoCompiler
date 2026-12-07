//! `nocompiler compile`: the command line, without an RV64 toolchain. The builds themselves are
//! tested end to end by scripts/compile/check-compile.sh and the trial scripts, which need the
//! RV64 toolchains.
use std::process::{Command, Output};

fn nocompiler(args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_nocompiler"))
        .args(args)
        .output()
        .unwrap()
}

#[test]
fn compile_is_listed_in_the_help() {
    let out = nocompiler(&["--help"]);
    let text = String::from_utf8_lossy(&out.stdout);
    assert!(text.contains("compile"), "{text}");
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
            &["compile", "a.c", "--function", "f", "--target", "x86_64"][..],
            2,
            "x86_64",
        ),
        (&["compile", "a.c"][..], 2, "--function"),
        (
            &["compile", "/nonexistent/a.c", "--function", "f"][..],
            3,
            "no such file",
        ),
    ] {
        let out = nocompiler(args);
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert_eq!(out.status.code(), Some(code), "{args:?}: {stderr}");
        assert!(stderr.contains(needle), "{args:?}: {stderr}");
    }
}

#[test]
fn compile_help_documents_the_output_directory() {
    let out = nocompiler(&["compile", "--help"]);
    assert_eq!(out.status.code(), Some(0));
    let help = String::from_utf8_lossy(&out.stdout);
    for item in [
        "nocompiler compile",
        "riscv64",
        "aarch64",
        "thumb",
        "linked.elf",
        "annotated.s",
        "report.json",
        "Proof.lean",
        "--prove",
        "Exit codes",
    ] {
        assert!(help.contains(item), "{item}: {help}");
    }
}
