//! Runs every file of tests/typed/corpus and compares each function's verdict with the
//! `#! expect NAME: accept | assumed | external | reject RULE` lines in the file.

use nocompiler_typed::{asm, check};
use std::path::PathBuf;

fn corpus_dir() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../tests/typed/corpus")
}

#[test]
fn corpus() {
    let mut files: Vec<PathBuf> = walk(&corpus_dir());
    files.sort();
    assert!(!files.is_empty(), "no corpus files");
    let mut failures = Vec::new();
    let mut n = 0;
    for path in files {
        let src = std::fs::read_to_string(&path).unwrap();
        let name = path
            .strip_prefix(corpus_dir())
            .unwrap()
            .display()
            .to_string();
        let parse_expects = |tag: &str| -> Vec<(String, String)> {
            src.lines()
                .filter_map(|l| l.trim().strip_prefix(tag))
                .filter_map(|l| {
                    l.split_once(':')
                        .map(|(a, b)| (a.trim().to_string(), b.trim().to_string()))
                })
                .collect()
        };
        let expects = parse_expects("#! expect ");
        // the interval rule (S2 as first written, `--loops interval`), kept for comparison
        let expects_interval = parse_expects("#! expect-interval ");
        if expects.is_empty() {
            failures.push(format!("{name}: no '#! expect' line"));
            continue;
        }
        if nocompiler_typed::target::Target::detect(&src)
            == Some(nocompiler_typed::target::Target::Aarch64)
        {
            n += expects.len();
            failures.extend(a64_verdicts(&name, &src, &expects));
            continue;
        }
        if nocompiler_typed::target::Target::detect(&src)
            == Some(nocompiler_typed::target::Target::Thumb)
        {
            n += expects.len();
            failures.extend(thumb_verdicts(&name, &src, &expects));
            continue;
        }
        let prog = match asm::parse(&src) {
            Ok(p) => p,
            Err(e) => {
                for (f, want) in &expects {
                    n += 1;
                    if want != "reject syntax" {
                        failures.push(format!(
                            "{name}: {f}: expected {want}, got syntax error line {}: {}",
                            e.line, e.msg
                        ));
                    }
                }
                continue;
            }
        };
        let (ck, rep) = check::check_program(&prog, false);
        if !expects_interval.is_empty() {
            let (_, ri) = check::check_program_opts(
                &prog,
                check::Options {
                    record: false,
                    natural_loops: false,
                },
            );
            for (f, want) in &expects_interval {
                n += 1;
                let got = match ri
                    .funcs
                    .iter()
                    .find(|r| r.name == *f)
                    .and_then(|r| r.error.as_ref())
                {
                    Some(e) => format!("reject {}", e.rule.as_str()),
                    None => "accept".into(),
                };
                if got != *want {
                    failures.push(format!(
                        "{name}: {f} (interval): expected {want}, got {got}"
                    ));
                }
            }
        }
        for (f, want) in &expects {
            n += 1;
            let got = if let Some(g) = rep
                .global
                .iter()
                .find(|g| g.msg.contains(&format!("'{f}'")))
            {
                format!("reject {}", g.rule.as_str())
            } else if let Some(r) = rep.funcs.iter().find(|r| r.name == *f) {
                match (&r.error, r.kind) {
                    (Some(e), _) => format!("reject {}", e.rule.as_str()),
                    (None, Some(nocompiler_typed::syntax::FnKind::Safe)) => "accept".into(),
                    (None, Some(nocompiler_typed::syntax::FnKind::Unsafe)) => "assumed".into(),
                    (None, _) => "external".into(),
                }
            } else {
                match ck.sigs.get(f).map(|s| s.kind) {
                    Some(nocompiler_typed::syntax::FnKind::Unsafe) => "assumed".into(),
                    Some(nocompiler_typed::syntax::FnKind::Extern) => "external".into(),
                    _ => "missing".into(),
                }
            };
            if got != *want {
                let detail = rep
                    .funcs
                    .iter()
                    .find(|r| r.name == *f)
                    .and_then(|r| r.error.as_ref())
                    .map(|e| format!(" (line {}: {})", e.line, e.msg.lines().next().unwrap_or("")))
                    .unwrap_or_default();
                failures.push(format!("{name}: {f}: expected {want}, got {got}{detail}"));
            }
        }
    }
    assert!(
        failures.is_empty(),
        "{} of {n} corpus verdicts differ:\n{}",
        failures.len(),
        failures.join("\n")
    );
}

fn walk(d: &std::path::Path) -> Vec<PathBuf> {
    let mut out = Vec::new();
    for e in std::fs::read_dir(d).unwrap() {
        let p = e.unwrap().path();
        if p.is_dir() {
            out.extend(walk(&p));
        } else if p.extension().is_some_and(|x| x == "s") {
            out.push(p);
        }
    }
    out
}

/// An AArch64 corpus file: the same `#! expect` lines, through the AArch64 checker.
fn a64_verdicts(name: &str, src: &str, expects: &[(String, String)]) -> Vec<String> {
    use nocompiler_typed::a64;
    let mut out = Vec::new();
    let prog = match a64::parse::parse(src) {
        Ok(p) => p,
        Err(e) => {
            for (f, want) in expects {
                if want != "reject syntax" {
                    out.push(format!(
                        "{name}: {f}: expected {want}, got syntax error line {}: {}",
                        e.line, e.msg
                    ));
                }
            }
            return out;
        }
    };
    let rep = a64::check::check_program(&prog);
    for (f, want) in expects {
        let got = if let Some(g) = rep
            .global
            .iter()
            .find(|g| g.msg.contains(&format!("'{f}'")))
        {
            format!("reject {}", g.rule.as_str())
        } else {
            match rep.funcs.iter().find(|r| r.name == *f) {
                Some(r) => match (&r.error, r.kind) {
                    (Some(e), _) => format!("reject {}", e.rule.as_str()),
                    (None, nocompiler_typed::syntax::FnKind::Safe) => "accept".into(),
                    (None, nocompiler_typed::syntax::FnKind::Unsafe) => "assumed".into(),
                    (None, _) => "external".into(),
                },
                // a contract without a body: `extern` is external, `unsafe` assumed
                None => match prog.sigs.iter().find(|(s, _)| s.name == *f) {
                    Some((s, _)) if s.kind == nocompiler_typed::syntax::FnKind::Unsafe => {
                        "assumed".into()
                    }
                    Some((s, _)) if s.kind != nocompiler_typed::syntax::FnKind::Safe => {
                        "external".into()
                    }
                    _ => "missing".into(),
                },
            }
        };
        if got != *want {
            out.push(format!("{name}: {f}: expected {want}, got {got}"));
        }
    }
    out
}

fn thumb_verdicts(name: &str, src: &str, expects: &[(String, String)]) -> Vec<String> {
    use nocompiler_typed::{syntax::FnKind, thumb};
    let prog = match thumb::parse::parse(src) {
        Ok(prog) => prog,
        Err(error) => {
            return expects
                .iter()
                .filter(|(_, want)| want != "reject syntax")
                .map(|(function, want)| {
                    format!(
                        "{name}: {function}: expected {want}, got syntax error: {}",
                        error.msg
                    )
                })
                .collect();
        }
    };
    let report = thumb::check::check_program(&prog);
    expects
        .iter()
        .filter_map(|(function, want)| {
            let got = if let Some((_, error)) = report.errors.iter().find(|(f, _)| f == function) {
                format!("reject {}", error.rule.as_str())
            } else if report.functions.iter().any(|f| &f.name == function) {
                "accept".into()
            } else if let Some(sig) = report.assumptions.iter().find(|s| &s.name == function) {
                if sig.kind == FnKind::Extern {
                    "external".into()
                } else {
                    "assumed".into()
                }
            } else {
                "missing".into()
            };
            (got != *want).then(|| format!("{name}: {function}: expected {want}, got {got}"))
        })
        .collect()
}
