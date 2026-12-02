//! `nocompiler compile` hands its arguments to the source frontend (`cargo-nocompiler
//! compile`) and returns its exit code. The frontend itself is tested end to end by
//! scripts/compile/check-compile.sh, which needs the RV64 toolchains.
use std::process::Command;

fn nocompiler() -> Command {
    Command::new(env!("CARGO_BIN_EXE_nocompiler"))
}

#[test]
fn compile_is_listed_in_the_help() {
    let out = nocompiler().arg("--help").output().unwrap();
    let text = String::from_utf8_lossy(&out.stdout);
    assert!(text.contains("compile"), "{text}");
}

#[cfg(unix)]
#[test]
fn compile_forwards_arguments_and_exit_code() {
    use std::os::unix::fs::PermissionsExt;
    let dir = std::env::temp_dir().join(format!("nocompiler-compile-test-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let fake = dir.join("cargo-nocompiler");
    let log = dir.join("args.txt");
    std::fs::write(
        &fake,
        format!(
            "#!/bin/sh\nprintf '%s\\n' \"$@\" > '{}'\necho verdicts\nexit 7\n",
            log.display()
        ),
    )
    .unwrap();
    std::fs::set_permissions(&fake, std::fs::Permissions::from_mode(0o755)).unwrap();
    let out = nocompiler()
        .args([
            "compile",
            "foo.c",
            "--function",
            "f",
            "-o",
            "out dir",
            "--help",
        ])
        .env("NOCOMPILER_FRONTEND", &fake)
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(7));
    assert_eq!(String::from_utf8_lossy(&out.stdout), "verdicts\n");
    assert_eq!(
        std::fs::read_to_string(&log).unwrap(),
        "compile\nfoo.c\n--function\nf\n-o\nout dir\n--help\n"
    );
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn compile_without_the_frontend_says_how_to_get_it() {
    let out = nocompiler()
        .args(["compile", "foo.c", "--function", "f"])
        .env("NOCOMPILER_FRONTEND", "/nonexistent/cargo-nocompiler")
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(2));
    let text = String::from_utf8_lossy(&out.stderr);
    assert!(
        text.contains("cargo build --release -p cargo-nocompiler"),
        "{text}"
    );
}
