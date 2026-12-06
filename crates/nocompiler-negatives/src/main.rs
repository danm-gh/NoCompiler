//! `nocompiler-negatives`: run tests/negative/cases.toml (tests/negative/README.md).

use nocompiler_negatives::{Env, Manifest, judge, lint, run_case};
use std::path::PathBuf;
use std::process::ExitCode;

const USAGE: &str = "usage: nocompiler-negatives [--root DIR] [--file FILE] [--bin DIR] [--only TEXT] [--lean] [--list]

Runs every case of tests/negative/cases.toml; exit 1 when a semantic negative is accepted, a
positive control is rejected, an xfail case is fixed, or a case cannot run.

--root DIR   repository root (default: .)
--file FILE  manifest (default: ROOT/tests/negative/cases.toml)
--bin DIR    the release binaries for `{bin}` (default: $CARGO_TARGET_DIR/release or ROOT/target/release)
--only TEXT  only cases whose id contains TEXT
--lean       also build the Lean modules of `lean` cases (CI's `lake build` already does)
--list       print the cases with their labels and exit";

fn main() -> ExitCode {
    let mut args = std::env::args().skip(1);
    let mut root = PathBuf::from(".");
    let (mut file, mut bin, mut only) = (None, None, None);
    let (mut lean, mut list) = (false, false);
    while let Some(a) = args.next() {
        match a.as_str() {
            "--root" => root = args.next().map(PathBuf::from).unwrap_or(root),
            "--file" => file = args.next().map(PathBuf::from),
            "--bin" => bin = args.next().map(PathBuf::from),
            "--only" => only = args.next(),
            "--lean" => lean = true,
            "--list" => list = true,
            "-h" | "--help" => {
                println!("{USAGE}");
                return ExitCode::SUCCESS;
            }
            _ => {
                eprintln!("{USAGE}");
                return ExitCode::from(2);
            }
        }
    }
    let file = file.unwrap_or_else(|| root.join("tests/negative/cases.toml"));
    let manifest: Manifest = match std::fs::read_to_string(&file)
        .map_err(|e| e.to_string())
        .and_then(|t| toml::from_str(&t).map_err(|e| e.to_string()))
    {
        Ok(m) => m,
        Err(e) => {
            eprintln!("{}: {e}", file.display());
            return ExitCode::from(2);
        }
    };
    let errs = lint(&manifest);
    if !errs.is_empty() {
        for e in errs {
            eprintln!("FAIL manifest: {e}");
        }
        return ExitCode::from(1);
    }
    let bin = bin.unwrap_or_else(|| {
        std::env::var("CARGO_TARGET_DIR")
            .map(PathBuf::from)
            .unwrap_or_else(|_| root.join("target"))
            .join("release")
    });
    let bin = std::fs::canonicalize(&bin).unwrap_or(bin);
    let env = Env {
        root: std::fs::canonicalize(&root).unwrap_or(root),
        bin,
        lean,
        default_timeout: manifest.timeout,
    };
    let cases = manifest
        .cases
        .iter()
        .filter(|c| only.as_ref().is_none_or(|o| c.id.contains(o.as_str())));
    let mut counts = std::collections::BTreeMap::<String, usize>::new();
    let mut failed = 0;
    for c in cases {
        *counts.entry(c.label.clone()).or_default() += 1;
        if list || c.label == "pending" {
            let extra = c
                .blocked_on
                .as_ref()
                .map(|b| format!(" — blocked on: {b}"))
                .unwrap_or_default();
            println!("     {:<18} {:<40} {}{extra}", c.label, c.id, c.what);
            continue;
        }
        let t = std::time::Instant::now();
        let outcome = run_case(&env, c);
        let secs = t.elapsed().as_secs_f32();
        match judge(c, &outcome) {
            Ok(note) => println!("ok   {:<18} {:<40} {note} ({secs:.1} s)", c.label, c.id),
            Err(e) => {
                failed += 1;
                println!("FAIL {:<18} {:<40} {e} ({secs:.1} s)", c.label, c.id);
            }
        }
    }
    let summary: Vec<String> = counts.iter().map(|(k, v)| format!("{v} {k}")).collect();
    println!(
        "negative tests: {}; {failed} failure(s)",
        summary.join(", ")
    );
    if failed == 0 {
        ExitCode::SUCCESS
    } else {
        ExitCode::from(1)
    }
}
