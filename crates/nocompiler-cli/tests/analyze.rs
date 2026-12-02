//! The namespace and legacy spellings share the binary analysis pipeline.

use std::process::Command;

#[test]
fn analyze_help_lists_toolkit_commands() {
    let help = Command::new(env!("CARGO_BIN_EXE_nocompiler"))
        .args(["analyze", "--help"])
        .output()
        .unwrap();
    assert!(help.status.success());
    let stdout = String::from_utf8(help.stdout).unwrap();
    for command in ["info", "funcs", "disasm", "decompile", "diff"] {
        assert!(stdout.contains(command), "{command}: {stdout}");
    }
    for command in ["safe", "verify", "compile", "project"] {
        assert!(
            !stdout
                .lines()
                .any(|line| { line.split_whitespace().next() == Some(command) }),
            "{command}: {stdout}"
        );
    }
}

#[test]
fn analyze_info_matches_the_top_level_command() {
    let bin = env!("CARGO_BIN_EXE_nocompiler");
    let legacy = Command::new(bin)
        .args(["info", bin, "--json"])
        .output()
        .unwrap();
    let namespaced = Command::new(bin)
        .args(["analyze", "info", bin, "--json"])
        .output()
        .unwrap();
    assert!(legacy.status.success(), "{:?}", legacy.stderr);
    assert_eq!(namespaced.status, legacy.status);
    assert_eq!(namespaced.stdout, legacy.stdout);
    assert_eq!(namespaced.stderr, legacy.stderr);
}
