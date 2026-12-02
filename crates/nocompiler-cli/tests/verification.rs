use serde_json::Value;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

fn nc(args: &[&str], code: i32) -> Output {
    let output = Command::new(env!("CARGO_BIN_EXE_nocompiler"))
        .args(args)
        .env("REL_MEM", "4G")
        .env("KERNEL_MEM", "4G")
        .output()
        .unwrap();
    assert_eq!(
        output.status.code(),
        Some(code),
        "{args:?}\n{}\n{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    output
}

fn report(output: &Output) -> Value {
    serde_json::from_slice(&output.stdout).unwrap()
}

struct Temp(PathBuf);

impl Temp {
    fn new(name: &str) -> Self {
        let dir =
            std::env::temp_dir().join(format!("nocompiler-cli-{name}-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        Self(dir)
    }

    fn path(&self, name: &str) -> String {
        self.0.join(name).into_os_string().into_string().unwrap()
    }
}

impl Drop for Temp {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

#[test]
fn verification_usage_is_checked_before_inputs_are_opened() {
    for name in ["safe", "equiv"] {
        let output = nc(&[name, "--help"], 0);
        let help = String::from_utf8(output.stdout).unwrap();
        assert!(help.contains("check") && help.contains("prove"), "{help}");
        assert!(
            String::from_utf8(nc(&[name, "prove", "-h"], 0).stdout)
                .unwrap()
                .contains("--mem")
        );
    }
    nc(&["safe", "check", "missing.s", "--prove"], 2);
    nc(
        &["safe", "prove", "missing.s", "--ledger-from", "rows.jsonl"],
        2,
    );
    nc(
        &[
            "safe",
            "prove",
            "missing.s",
            "--mem",
            "99999999999999999999G",
        ],
        2,
    );
    nc(&["equiv", "prove", "l.s", "r.s", "--no-dag=true"], 2);
    nc(&["equiv", "prove", "l.s", "r.s", "--timeout", "--keep"], 2);
    nc(&["equiv", "solvers", "extra"], 2);
    nc(&["equiv", "link", "l.s", "dir", "../tag"], 2);
    nc(&["equiv", "cert", "to-text", "file", "--labels-right"], 2);
    let pair = [
        "equiv",
        "check",
        "--left=missing:0:4",
        "--right=missing:0:4",
    ];
    for flag in [
        "--outs=10,nonsense",
        "--outs=32",
        "--range=a0:0:5:extra",
        "--bound=oops",
    ] {
        nc(&[&pair[..], &[flag]].concat(), 2);
    }
    nc(&pair, 3);
    nc(
        &[
            "equiv",
            "infer",
            "--left=missing:0xfffffffffffffff0:32",
            "--right=missing:0:4",
        ],
        2,
    );
    let result = report(&nc(
        &["equiv", "prove", "missing.s:f", "other.s", "--target=rv64"],
        3,
    ));
    assert_eq!(result["status"], "invalid-input");
}

#[test]
fn checker_ledgers_share_the_result_envelope() {
    let dir = Temp::new("ledger");
    let ledger = dir.path("ledger.json");
    let examples = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples/typed");
    for (source, alias, target) in [
        ("sum.s", "rv64", "riscv64"),
        ("a64/sum.s", "arm64", "aarch64"),
    ] {
        let source = examples.join(source);
        nc(
            &[
                "safe",
                "check",
                source.to_str().unwrap(),
                "--target",
                alias,
                "--ledger",
                &ledger,
            ],
            0,
        );
        let result: Value = serde_json::from_slice(&std::fs::read(&ledger).unwrap()).unwrap();
        assert_eq!(result["schema_version"], 1);
        assert_eq!(result["target"], target);
        assert_eq!(result["checker_status"], "accepted");
        assert_eq!(result["status"], "checker-accepted");
        assert!(result.get("proof_attempt").is_none());
    }
}

#[test]
fn safe_prove_reports_missing_input_and_output_errors() {
    let dir = Temp::new("prove-input");
    let missing = dir.path("missing.s");
    let result = report(&nc(&["safe", "prove", &missing], 3));
    assert_eq!(result["result"], "invalid-input");
    nc(
        &[
            "safe",
            "prove",
            &missing,
            "--out",
            &dir.path("absent/rows.jsonl"),
        ],
        3,
    );
    let rows = dir.path("rows.jsonl");
    std::fs::write(&rows, "{invalid}\n").unwrap();
    nc(
        &[
            "safe",
            "prove",
            &missing,
            "--ledger-from",
            &rows,
            "--ledger",
            &dir.path("ledger.json"),
        ],
        3,
    );
}

#[test]
fn linked_ranges_and_relational_reports() {
    if !["clang", "ld.lld"].iter().all(|tool| {
        Command::new(tool)
            .arg("--version")
            .output()
            .is_ok_and(|o| o.status.success())
    }) {
        eprintln!("SKIPPED: clang or ld.lld unavailable");
        return;
    }
    let dir = Temp::new("relational");
    let rv = dir.path("one.s");
    let different = dir.path("two.s");
    let arm = dir.path("arm.s");
    std::fs::write(
        &rv,
        ".text\n.globl f\n.type f,@function\nf:\naddi a0, zero, 1\nret\n.size f, .-f\n",
    )
    .unwrap();
    std::fs::write(
        &different,
        ".text\n.globl f\n.type f,@function\nf:\naddi a0, zero, 2\nret\n.size f, .-f\n",
    )
    .unwrap();
    std::fs::write(
        &arm,
        ".text\n.globl f\n.type f,@function\nf:\nmov x0, #1\nret\n.size f, .-f\n",
    )
    .unwrap();
    for (source, target) in [(&rv, "riscv64"), (&arm, "aarch64")] {
        let spec = format!("{source}:f");
        let result = report(&nc(
            &[
                "equiv",
                "prove",
                &spec,
                &spec,
                "--sides",
                "--keep",
                &dir.path(target),
            ],
            0,
        ));
        assert_eq!(result["target"], target);
        assert_eq!(result["status"], "sides");
        assert!(result["sides"]["L"]["entry"].is_number());
        let elf = result["sides"]["L"]["elf"].as_str().unwrap();
        let wrong_target = if target == "riscv64" { "arm64" } else { "rv64" };
        let mismatch = nc(
            &[
                "safe",
                "check",
                source,
                "--image",
                elf,
                "--target",
                wrong_target,
            ],
            3,
        );
        assert!(String::from_utf8_lossy(&mismatch.stderr).contains("expected"));
    }
    let link = |source: &str, tag: &str| {
        let out = nc(
            &[
                "equiv",
                "link",
                &format!("{source}:f"),
                &dir.path("linked"),
                tag,
            ],
            0,
        );
        String::from_utf8(out.stdout).unwrap().trim().to_owned()
    };
    let left = link(&rv, "left");
    let right = link(&different, "right");
    let check = |right: &str, code| {
        report(&nc(
            &[
                "equiv",
                "check",
                "--left",
                &left,
                "--right",
                right,
                "--outs=a0",
                "--json",
            ],
            code,
        ))
    };
    assert_eq!(check(&left, 0)["status"], "checker-accepted");
    assert_eq!(check(&right, 1)["status"], "unknown");
    let sampled = report(&nc(
        &[
            "equiv", "infer", "--left", &left, "--right", &right, "--json",
        ],
        1,
    ));
    assert_eq!(sampled["status"], "sampled-divergence");
    assert!(
        sampled["sampled_divergence"]
            .as_str()
            .unwrap()
            .contains("differs on")
    );
}
