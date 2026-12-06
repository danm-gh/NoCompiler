//! Warnings about contracts that make a safety result say less than it seems to.
//!
//! A function whose precondition is unsatisfiable (`where false`, or constraints that contradict
//! each other or the input ranges) is accepted and proved vacuously: no call can meet it, so the
//! theorem is true of nothing. And a contract declared `extern` or `unsafe` is assumed, not
//! checked. Neither is an error — the checker is right — but both belong on the screen next to
//! "accepted".
//!
//! The test is the checker's own Presburger procedure, asked whether the precondition implies
//! `false`; an `Unknown` answer warns about nothing.

use nocompiler_typed::formula::Formula;
use nocompiler_typed::lin::Names;
use nocompiler_typed::presburger::{Verdict, prove};
use nocompiler_typed::sig::{Scope, resolve_for};
use nocompiler_typed::syntax::{FnKind, SSig};
use nocompiler_typed::target::Target;

/// What is worth saying about one declaration.
#[derive(Debug, PartialEq, Eq)]
pub enum Finding {
    /// The precondition implies `false`.
    Unsatisfiable { name: String, line: usize },
    /// The contract is assumed, not checked (`extern` or `unsafe`).
    Assumed { name: String, line: usize },
}

/// The declarations of a typed assembly source, `None` when it does not parse (the checker will
/// say why).
fn declarations(src: &str, target: Target) -> Option<Vec<(SSig, usize)>> {
    Some(match target {
        Target::Riscv64 => nocompiler_typed::asm::parse(src).ok()?.sigs,
        Target::Aarch64 => nocompiler_typed::a64::parse::parse(src).ok()?.sigs,
        Target::Thumb => nocompiler_typed::thumb::parse::parse(src).ok()?.sigs,
    })
}

/// The findings for one source, in source order.
pub fn findings(src: &str, target: Target) -> Vec<Finding> {
    let mut out = Vec::new();
    let Some(sigs) = declarations(src, target) else {
        return out;
    };
    for (ssig, line) in &sigs {
        let name = ssig.name.clone();
        if !matches!(ssig.kind, FnKind::Safe) {
            out.push(Finding::Assumed { name, line: *line });
            continue;
        }
        let mut names = Names::default();
        // A declaration that does not resolve (an unknown data symbol, say) is the checker's
        // to report.
        let Ok(sig) = resolve_for(ssig, *line, &mut names, &Scope::new(), target) else {
            continue;
        };
        if prove(&sig.pre, &Formula::False) == Verdict::Proved {
            out.push(Finding::Unsatisfiable { name, line: *line });
        }
    }
    out
}

/// Print the findings for the typed assembly files of a `safe check` or `safe prove` on stderr.
pub fn warn(files: &[String], target: Option<&str>, image: Option<&str>) {
    let assumed_target = target.and_then(Target::parse).or_else(|| {
        image
            .and_then(|i| std::fs::read(i).ok())
            .and_then(|bytes| Target::of_elf(&bytes))
    });
    for spec in files {
        // `FILE.s:F1,F2` names functions of FILE.s; a Lean module has no `where` to read.
        let path = match spec.rsplit_once(':') {
            Some((p, _)) if p.ends_with(".s") || p.ends_with(".S") => p,
            _ => spec.as_str(),
        };
        if path.ends_with(".lean") {
            continue;
        }
        let Ok(src) = std::fs::read_to_string(path) else {
            continue;
        };
        let target = assumed_target
            .or_else(|| Target::detect(&src))
            .unwrap_or(Target::Riscv64);
        let mut assumed = Vec::new();
        for f in findings(&src, target) {
            match f {
                Finding::Unsatisfiable { name, line } => eprintln!(
                    "{path}:{line}: warning: the precondition of `{name}` is unsatisfiable; \
                     every result about it holds vacuously (no call can meet it)"
                ),
                Finding::Assumed { name, .. } => assumed.push(name),
            }
        }
        if !assumed.is_empty() {
            eprintln!(
                "{path}: note: assumed, not checked: {} (extern/unsafe contracts)",
                assumed.join(", ")
            );
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn unsat(src: &str) -> Vec<String> {
        findings(src, Target::Riscv64)
            .into_iter()
            .filter_map(|f| match f {
                Finding::Unsatisfiable { name, .. } => Some(name),
                Finding::Assumed { .. } => None,
            })
            .collect()
    }

    fn func(name: &str, clauses: &str) -> String {
        format!("#: fn {name} [x] in a0: int(x) {clauses} out a0: int stack 0\n{name}:\n\tret\n")
    }

    #[test]
    fn a_satisfiable_precondition_is_quiet() {
        assert!(unsat(&func("ok", "")).is_empty());
        assert!(unsat(&func("f", "where x < 10")).is_empty());
    }

    #[test]
    fn where_false_and_contradictions_are_reported() {
        assert_eq!(unsat(&func("f", "where false")), ["f"]);
        assert_eq!(unsat(&func("g", "where x < 3, 5 < x")), ["g"]);
        let both = format!("{}{}", func("ok", ""), func("g", "where x < 3, 5 < x"));
        assert_eq!(unsat(&both), ["g"]);
    }

    #[test]
    fn extern_contracts_are_noted_as_assumed() {
        let src = format!("#: extern fn h [] stack 0\n{}", func("ok", ""));
        assert!(
            findings(&src, Target::Riscv64)
                .iter()
                .any(|f| matches!(f, Finding::Assumed { name, .. } if name == "h"))
        );
    }
}
