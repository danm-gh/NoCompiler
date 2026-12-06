//! Old spellings and implied flags, rewritten before the command line is parsed.
//!
//! The command tree has one spelling per command. What earlier releases accepted keeps working
//! by being rewritten here into that spelling, so an alias cannot drift from the command it
//! stands for and never shows up in `--help` or the completions:
//!
//! | written | runs |
//! | --- | --- |
//! | `verify …`, `replace prove …` | `equiv verify …` (the program-scope route) |
//! | `replace prove … --no-build`, `replace export …` | `equiv export …` |
//! | `safe skeleton\|annotate\|verify-text\|image-proof …` | `typed …` |
//! | `safe link …` | `safe check …` |
//! | `safe check … --prove` | `safe prove …` |
//! | `equiv check --left … --right …` | the linked-range checker |
//! | `equiv check … --prove` | `equiv prove …` |
//! | `equiv prove … --sides` | `equiv check … --sides` (a report, not a proof) |
//! | `equiv prove …` at program or deployment scope | `equiv verify …` |
//!
//! `equiv prove` covers every scope ([`program_scope`]): two functions go to the relational
//! checker; `--scope program|deployment`, `--function`, a whole ELF file as an input, or an
//! option only replacement proofs take (`--in-place`, `--certificate`, `--region-proof`) go to
//! the hidden `equiv verify`, the replacement route, with `--function F` folded into the inputs
//! (`ORIG.elf CAND --function F` is `ORIG.elf:F CAND`).
//!
//! And the flags a verb implies: `equiv prove` requires the Lean theorem (the checker's
//! `--prove`), `equiv export` does not build (`--no-build`). `equiv l4`, `--thumb-l4` and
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

/// Options of `equiv prove|export` that take a value: the relational checker's and the
/// replacement route's.
const EQUIV_VALUE_OPTIONS: &[&str] = &[
    "outs",
    "zone",
    "entry-zone",
    "pre",
    "sext",
    "range",
    "region",
    "keep",
    "lemmas",
    "hand",
    "goal-secs",
    "goal-rounds",
    "cert",
    "infer",
    "target",
    "mem",
    "timeout",
    "safe-secs",
    "sat-secs",
    "bv-secs",
    "lemma-secs",
    "certificate",
    "thumb-l4-certificate",
    "a64-l4",
    "region-proof",
    "name",
    "lean",
    "scope",
    "property",
    "function",
];

/// The indices of the positional arguments among `args[from..]`.
fn positionals(args: &[OsString], from: usize) -> Vec<usize> {
    let mut out = Vec::new();
    let mut i = from;
    let mut rest = false;
    while i < args.len() {
        let a = args[i].to_string_lossy();
        if rest {
            out.push(i);
        } else if a == "--" {
            rest = true;
        } else if let Some(name) = a.strip_prefix("--") {
            if !name.contains('=') && EQUIV_VALUE_OPTIONS.contains(&name) {
                i += 1;
            }
        } else if !(a.starts_with('-') && a.len() > 1) {
            out.push(i);
        }
        i += 1;
    }
    out
}

/// The value of `--name V` or `--name=V` (before a `--`).
fn value_of(args: &[OsString], name: &str) -> Option<String> {
    let long = format!("--{name}");
    let eq = format!("--{name}=");
    let end = args.iter().position(|a| a == "--").unwrap_or(args.len());
    let i = args[..end]
        .iter()
        .position(|a| a == long.as_str() || a.to_str().is_some_and(|s| s.starts_with(&eq)))?;
    let a = args[i].to_str()?;
    match a.strip_prefix(&eq) {
        Some(v) => Some(v.to_owned()),
        None => args.get(i + 1).and_then(|v| v.to_str()).map(str::to_owned),
    }
}

/// Remove `--name V` or `--name=V` (before a `--`).
fn drop_value(args: &mut Vec<OsString>, name: &str) {
    let long = format!("--{name}");
    let eq = format!("--{name}=");
    let end = args.iter().position(|a| a == "--").unwrap_or(args.len());
    if let Some(i) = args[..end]
        .iter()
        .position(|a| a == long.as_str() || a.to_str().is_some_and(|s| s.starts_with(&eq)))
    {
        let n = if args[i] == long.as_str() && i + 1 < args.len() {
            2
        } else {
            1
        };
        args.drain(i..i + n);
    }
}

/// A whole ELF file given as an input (no `:FUNCTION` or `:START:END` after it).
fn whole_elf(arg: &OsStr) -> bool {
    use std::io::Read;
    let mut head = [0u8; 4];
    !arg.to_string_lossy().contains(':')
        && std::fs::File::open(arg)
            .and_then(|mut f| f.read_exact(&mut head))
            .is_ok()
        && head == *b"\x7fELF"
}

/// Whether `equiv prove args[3..]` asks for more than two functions: a program or deployment
/// scope, functions of a program to replace, a whole ELF file, or an option of the replacement
/// route.
fn program_scope(args: &[OsString]) -> bool {
    let rest = &args[3..];
    matches!(
        value_of(rest, "scope").as_deref(),
        Some("program" | "deployment")
    ) || ["function", "in-place", "certificate", "region-proof"]
        .iter()
        .any(|f| has_flag(rest, f))
        || positionals(args, 3).iter().any(|&i| whole_elf(&args[i]))
}

/// Fold `--function F[,G…]` into the inputs: a whole ELF file `X.elf` becomes `X.elf:F,G`. An
/// item `L=R` names the original's function and the candidate's (a symbol or `0xSTART:0xEND`).
/// An input that already names its code keeps the option, which the command then rejects.
fn fold_functions(args: &mut Vec<OsString>) {
    let Some(v) = value_of(&args[3..], "function") else {
        return;
    };
    let pos = positionals(args, 3);
    let [l, r] = pos[..] else {
        return;
    };
    if !whole_elf(&args[l]) {
        return;
    }
    let items: Vec<(&str, &str)> = v
        .split(',')
        .map(|f| f.split_once('=').unwrap_or((f, f)))
        .collect();
    let lefts: Vec<&str> = items.iter().map(|p| p.0).collect();
    let rights: Vec<&str> = items.iter().map(|p| p.1).collect();
    let mut left = args[l].clone();
    left.push(format!(":{}", lefts.join(",")));
    args[l] = left;
    if whole_elf(&args[r]) {
        let mut right = args[r].clone();
        right.push(format!(":{}", rights.join(",")));
        args[r] = right;
    }
    drop_value(args, "function");
}

/// The command line `nocompiler` runs for `args` (program name first).
pub fn normalize(mut args: Vec<OsString>) -> Vec<OsString> {
    if args.len() < 2 {
        return args;
    }
    let s = |w: &str| OsString::from(w);
    // Top-level renames.
    if is(args.get(1), "verify") {
        args.splice(1..2, [s("equiv"), s("verify")]);
    }
    if is(args.get(1), "replace") {
        let verb = if is(args.get(2), "export") || has_flag(&args[2..], "no-build") {
            "export"
        } else {
            "verify"
        };
        if is(args.get(2), "prove") || is(args.get(2), "export") {
            args.splice(1..3, [s("equiv"), s(verb)]);
        }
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
        (Some("equiv"), Some("prove")) if program_scope(&args) => {
            args[2] = s("verify");
            fold_functions(&mut args);
        }
        (Some("equiv"), Some("verify" | "export")) => fold_functions(&mut args),
        _ => {}
    }
    // The flags the verb implies, right after it so no option can take them as its value.
    match (args[1].to_str(), args[2].to_str()) {
        (Some("equiv"), Some("prove")) if !has_flag(&args[3..], "prove") => {
            args.insert(3, s("--prove"));
        }
        (Some("equiv"), Some("export")) if !has_flag(&args[3..], "no-build") => {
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
        assert_eq!(n("verify a.elf:f c.s"), "equiv verify a.elf:f c.s");
        assert_eq!(n("equiv verify a.elf:f c.s"), "equiv verify a.elf:f c.s");
        assert_eq!(n("replace prove a.elf:f c.s"), "equiv verify a.elf:f c.s");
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
            "equiv export a.elf:f,g c.s,d.s --no-build"
        );
        assert_eq!(
            n("replace export a.elf:f c.s"),
            "equiv export --no-build a.elf:f c.s"
        );
        assert_eq!(
            n("verify a.elf:f c.s --no-build"),
            "equiv verify a.elf:f c.s --no-build"
        );
    }

    /// A scratch directory, removed when dropped.
    struct Scratch(std::path::PathBuf);

    impl Drop for Scratch {
        fn drop(&mut self) {
            let _ = std::fs::remove_dir_all(&self.0);
        }
    }

    /// Two files that start like ELF files, in a scratch directory (absolute paths).
    fn elves() -> (Scratch, String, String) {
        use std::sync::atomic::{AtomicU32, Ordering};
        static N: AtomicU32 = AtomicU32::new(0);
        let dir = std::env::temp_dir().join(format!(
            "nc-aliases-{}-{}",
            std::process::id(),
            N.fetch_add(1, Ordering::Relaxed)
        ));
        std::fs::create_dir_all(&dir).unwrap();
        let file = |name: &str| {
            let p = dir.join(name);
            std::fs::write(&p, b"\x7fELF....").unwrap();
            p.to_str().unwrap().to_owned()
        };
        let (a, b) = (file("o.elf"), file("c.elf"));
        (Scratch(dir), a, b)
    }

    #[test]
    fn program_scopes_take_the_replacement_route() {
        assert_eq!(
            n("equiv prove o.s c.s --scope program"),
            "equiv verify o.s c.s --scope program"
        );
        assert_eq!(
            n("equiv prove o.elf:f c.s --scope=deployment"),
            "equiv verify o.elf:f c.s --scope=deployment"
        );
        assert_eq!(
            n("equiv prove o.elf:f c.elf:f --in-place"),
            "equiv verify o.elf:f c.elf:f --in-place"
        );
        let (_d, o, c) = elves();
        assert_eq!(
            n(&format!("equiv prove {o} c.s --function f")),
            format!("equiv verify {o}:f c.s")
        );
        assert_eq!(
            n(&format!(
                "equiv prove {o} c1.s,c2.s --function f,g --scope program"
            )),
            format!("equiv verify {o}:f,g c1.s,c2.s --scope program")
        );
        assert_eq!(
            n(&format!("equiv prove {o} {c} --function=sum=0x10:0x20")),
            format!("equiv verify {o}:sum {c}:0x10:0x20")
        );
        assert_eq!(
            n(&format!(
                "equiv prove {o} {c} --scope deployment --certificate M"
            )),
            format!("equiv verify {o} {c} --scope deployment --certificate M")
        );
        assert_eq!(
            n(&format!("equiv export {o} c.s --function f")),
            format!("equiv export --no-build {o}:f c.s")
        );
        // A value of an option is not an input.
        assert_eq!(
            n(&format!("equiv prove l.s r.s --keep {o}")),
            format!("equiv prove --prove l.s r.s --keep {o}")
        );
        // An input that already names its code keeps --function, which the command rejects.
        assert_eq!(
            n("equiv prove o.elf:g c.s --function f"),
            "equiv verify o.elf:g c.s --function f"
        );
    }

    #[test]
    fn function_scope_stays_with_the_checker() {
        assert_eq!(
            n("equiv prove l.s r.s --scope function"),
            "equiv prove --prove l.s r.s --scope function"
        );
        assert_eq!(
            n("equiv prove l.s r.s --property equivalence"),
            "equiv prove --prove l.s r.s --property equivalence"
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
            "equiv verify a.elf:f c.s",
            "compile --prove x.c",
            // After `--` nothing is an option.
            "safe check -- --prove",
        ] {
            assert_eq!(n(line), line, "{line}");
        }
    }
}
