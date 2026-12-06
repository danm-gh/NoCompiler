//! Old spellings and implied flags, rewritten before the command line is parsed.
//!
//! The command tree has one spelling per command. What earlier releases accepted keeps working
//! by being rewritten here into that spelling, so an alias cannot drift from the command it
//! stands for and never shows up in `--help` or the completions:
//!
//! | written | runs |
//! | --- | --- |
//! | `verify …` | `replace prove …` |
//! | `equiv verify …` | `replace prove …` |
//! | `safe skeleton\|annotate\|verify-text\|image-proof …` | `typed …` |
//! | `safe link …` | `safe check …` |
//! | `safe check … --prove` | `safe prove …` |
//! | `equiv check --left … --right …` | the linked-range checker |
//! | `equiv check … --prove` | `equiv prove …` |
//! | `equiv prove … --sides` | `equiv check … --sides` (a report, not a proof) |
//! | `replace prove … --no-build` | `replace export …` |
//!
//! And the flags a verb implies: `equiv prove` requires the Lean theorem (the checker's
//! `--prove`), `replace export` does not build (`--no-build`). `equiv l4`, `--thumb-l4` and
//! `--a64-l4` are hidden in the commands themselves.

use std::ffi::{OsStr, OsString};

fn is(arg: Option<&OsString>, word: &str) -> bool {
    arg.is_some_and(|a| a == word)
}

/// Whether `--name` or `--name=…` occurs among the options (before a `--`).
fn has_flag(args: &[OsString], name: &str) -> bool {
    let long = format!("--{name}");
    let eq = format!("--{name}=");
    args.iter()
        .take_while(|a| a.as_os_str() != OsStr::new("--"))
        .any(|a| a == long.as_str() || a.to_str().is_some_and(|s| s.starts_with(&eq)))
}

/// Remove every plain `--name` (before a `--`).
fn drop_flag(args: &mut Vec<OsString>, name: &str) {
    let long = format!("--{name}");
    let end = args.iter().position(|a| a == "--").unwrap_or(args.len());
    let mut i = 0;
    args.retain(|a| {
        i += 1;
        i > end || a != long.as_str()
    });
}

/// The command line `nocompiler` runs for `args` (program name first).
pub fn normalize(mut args: Vec<OsString>) -> Vec<OsString> {
    if args.len() < 2 {
        return args;
    }
    let s = |w: &str| OsString::from(w);
    // Top-level renames.
    if is(args.get(1), "verify") {
        args.splice(1..2, [s("replace"), s("prove")]);
    }
    if is(args.get(1), "equiv") && is(args.get(2), "verify") {
        args.splice(1..3, [s("replace"), s("prove")]);
    }
    if is(args.get(1), "safe") {
        if let Some(w) = args.get(2).and_then(|a| a.to_str()) {
            match w {
                "skeleton" | "annotate" | "verify-text" | "image-proof" => args[1] = s("typed"),
                "link" => args[2] = s("check"),
                _ => {}
            }
        }
    }
    let (group, verb) = (args.get(1).cloned(), args.get(2).cloned());
    let (Some(group), Some(verb)) = (group, verb) else {
        return args;
    };
    let rest_has = |args: &[OsString], name: &str| has_flag(&args[3..], name);
    match (group.to_str(), verb.to_str()) {
        (Some("safe"), Some("check")) if rest_has(&args, "prove") => {
            args[2] = s("prove");
            drop_flag(&mut args, "prove");
        }
        (Some("equiv"), Some("check")) => {
            if rest_has(&args, "left") || rest_has(&args, "right") {
                args[2] = s("check-ranges");
            } else if rest_has(&args, "prove") {
                args[2] = s("prove");
            }
        }
        (Some("equiv"), Some("prove")) if rest_has(&args, "sides") => {
            args[2] = s("check");
        }
        (Some("replace"), Some("prove")) if rest_has(&args, "no-build") => {
            args[2] = s("export");
        }
        _ => {}
    }
    // The flags the verb implies, right after it so no option can take them as its value.
    match (args[1].to_str(), args[2].to_str()) {
        (Some("equiv"), Some("prove")) if !has_flag(&args[3..], "prove") => {
            args.insert(3, s("--prove"));
        }
        (Some("replace"), Some("export")) if !has_flag(&args[3..], "no-build") => {
            args.insert(3, s("--no-build"));
        }
        _ => {}
    }
    args
}

#[cfg(test)]
mod tests {
    use super::*;

    fn n(line: &str) -> String {
        let args = std::iter::once("nocompiler")
            .chain(line.split_whitespace())
            .map(OsString::from)
            .collect();
        let out: Vec<String> = normalize(args)
            .into_iter()
            .skip(1)
            .map(|a| a.into_string().unwrap())
            .collect();
        out.join(" ")
    }

    #[test]
    fn old_spellings_become_the_new_ones() {
        assert_eq!(n("verify a.elf:f c.s"), "replace prove a.elf:f c.s");
        assert_eq!(n("equiv verify a.elf:f c.s"), "replace prove a.elf:f c.s");
        assert_eq!(
            n("safe skeleton x.o --symbol f"),
            "typed skeleton x.o --symbol f"
        );
        assert_eq!(n("safe annotate s.s spec"), "typed annotate s.s spec");
        assert_eq!(n("safe verify-text a.s x.o"), "typed verify-text a.s x.o");
        assert_eq!(n("safe image-proof a.elf"), "typed image-proof a.elf");
        assert_eq!(n("safe link a.s b.s"), "safe check a.s b.s");
        assert_eq!(
            n("safe link a.s b.s --prove --image x.elf"),
            "safe prove a.s b.s --image x.elf"
        );
        assert_eq!(
            n("safe check a.s --prove --image a.elf --export-lean A.lean"),
            "safe prove a.s --image a.elf --export-lean A.lean"
        );
    }

    #[test]
    fn prove_always_asks_for_the_theorem() {
        assert_eq!(n("equiv prove l.s r.s"), "equiv prove --prove l.s r.s");
        assert_eq!(
            n("equiv prove l.s r.s --prove"),
            "equiv prove l.s r.s --prove"
        );
        // An option still missing its value stays an error rather than taking `--prove`.
        assert_eq!(
            n("equiv prove l.s r.s --timeout --keep"),
            "equiv prove --prove l.s r.s --timeout --keep"
        );
        assert_eq!(
            n("equiv check l.s r.s --prove"),
            "equiv prove l.s r.s --prove"
        );
    }

    #[test]
    fn check_never_asks_for_a_theorem() {
        assert_eq!(n("equiv check l.s r.s"), "equiv check l.s r.s");
        assert_eq!(
            n("equiv prove l.s r.s --sides"),
            "equiv check l.s r.s --sides"
        );
        assert_eq!(
            n("equiv check --left=a:0:4 --right=b:0:4"),
            "equiv check-ranges --left=a:0:4 --right=b:0:4"
        );
        assert_eq!(
            n("equiv check --left a:0:4 --right b:0:4"),
            "equiv check-ranges --left a:0:4 --right b:0:4"
        );
    }

    #[test]
    fn export_never_builds() {
        assert_eq!(
            n("replace prove a.elf:f,g c.s,d.s --no-build"),
            "replace export a.elf:f,g c.s,d.s --no-build"
        );
        assert_eq!(
            n("replace export a.elf:f c.s"),
            "replace export --no-build a.elf:f c.s"
        );
    }

    #[test]
    fn everything_else_is_left_alone() {
        for line in [
            "",
            "safe",
            "safe check a.s",
            "safe prove a.s:f",
            "analyze funcs a.elf --json",
            "equiv infer --left a:0:4 --right b:0:4",
            "replace prove a.elf:f c.s",
            "compile --prove x.c",
            // After `--` nothing is an option.
            "safe check -- --prove",
        ] {
            assert_eq!(n(line), line, "{line}");
        }
    }
}
