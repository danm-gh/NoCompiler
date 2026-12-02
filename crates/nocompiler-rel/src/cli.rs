//! nocompiler-rel: propose relational certificates for two RISC-V functions.
//!
//! ```text
//! nocompiler-rel infer|check --left L.elf:ENTRY:SIZE --right R.elf:ENTRY:SIZE
//!                      [--outs 10,11] [--zone N | --zone-auto] [--runs N] [--seed S]
//!                      [--sig FILE.s[:FN]] [--bound HEX] [--lemmas FILE.lem [--lean-check]]
//!                      (the last three: check only; --sig: regions and input ranges from
//!                      the function's typed signature, --bound then only an override)
//! nocompiler-rel lemmas FILE.lem [--lean-check] [--emit-lean OUT.lean] [--lean-rules]
//!                                    (--lean-rules: per lemma RULE, PROP and, if named, NAMED lines)
//! nocompiler-rel link FILE.s[:fn] DIR [TAG]   (assemble + link one side; prints ELF:ENTRY:SIZE)
//! nocompiler-rel prove LEFT.s[:fn] RIGHT.s[:fn] [--outs …] [--prove] …   (prove.rs)
//! nocompiler-rel cert to-text|to-lean|explain FILE   (relcert.rs: certificate text <-> Lean)
//! nocompiler-rel sig FILE.s[:FN]          (the signature's regions and input ranges, JSON)
//! ```
//!
//! `check`: a verdict on two straight-line functions from a shared term graph (check.rs).
//! `infer`: prints candidate certificates in the text notation of src/relcert.rs, best first,
//! separated by lines `---`. Nothing printed is trusted: `prove` has the Lean
//! checker decide (docs/typed/relational.md).

use crate::emu::Code;
use crate::{check, infer, prove, relcert, rules, sigpre, smt};
use std::process::ExitCode;

fn side(spec: &str) -> Result<(Code, u64), String> {
    let mut it = spec.rsplitn(3, ':');
    let size = it.next().ok_or("FILE:ENTRY:SIZE")?;
    let entry = it.next().ok_or("FILE:ENTRY:SIZE")?;
    let file = it.next().ok_or("FILE:ENTRY:SIZE")?;
    let num = |s: &str| -> Result<u64, String> {
        let s = s.trim();
        let r = if let Some(h) = s.strip_prefix("0x") {
            u64::from_str_radix(h, 16)
        } else {
            s.parse()
        };
        r.map_err(|e| format!("{s}: {e}"))
    };
    let (entry, size) = (num(entry)?, num(size)?);
    let hi = entry.checked_add(size).ok_or("function address range overflows u64")?;
    if size == 0 || entry % 4 != 0 || size % 4 != 0 {
        return Err("function range must contain whole aligned instructions".into());
    }
    let bytes = std::fs::read(file).map_err(|e| format!("{file}: {e}"))?;
    let t = nocompiler_rv::Text::of_elf(&bytes)?;
    let text_end = u128::from(t.text_addr) + t.text.len() as u128 * 4;
    if entry < t.text_addr || u128::from(hi) > text_end {
        return Err("function range falls outside .text".into());
    }
    Ok((
        Code {
            base: t.text_addr,
            words: t.text,
            lo: entry,
            hi,
        },
        entry,
    ))
}

/// The precondition of the signature in `FILE.s` or `FILE.s:FUNCTION`.
fn load_sig(spec: &str) -> Result<sigpre::SigPre, String> {
    let (f, name) = match spec.rsplit_once(':') {
        Some((f, n)) if !n.contains('/') && !n.is_empty() => (f, Some(n)),
        _ => (spec, None),
    };
    std::fs::read_to_string(f)
        .map_err(|e| e.to_string())
        .and_then(|t| sigpre::from_asm(&t, name))
}

/// Who vouches for a lemma, for the verdict.
fn provenance(l: &rules::Lemma) -> String {
    match (&l.proof, l.lean_ok, l.smt) {
        (Some((_, t)), true, _) => format!("proved in Lean: {t}"),
        (_, _, Some(true)) => "proved by SMT".into(),
        (Some((f, t)), false, _) => {
            format!("ASSUMED: Lean proof {t} in {f} claimed, not checked (pass --lean-check)")
        }
        _ => "ASSUMED: needs a Lean proof".into(),
    }
}

/// The Lean project for `--lean-check`: `REL_LEAN_DIR`, else the one every Lean-backed command
/// uses (`nocompiler_typed::prove::default_lean_dir`) when it is there, else a `lean/` above the
/// binary or the working directory.
fn lean_dir() -> std::path::PathBuf {
    if let Ok(d) = std::env::var("REL_LEAN_DIR") {
        return d.into();
    }
    let default = nocompiler_typed::prove::default_lean_dir();
    if default.join("lakefile.toml").exists() {
        return default;
    }
    let exe = std::env::current_exe().unwrap_or_default();
    let cwd = std::env::current_dir().unwrap_or_default();
    [exe, cwd]
        .iter()
        .find_map(|d| {
            d.ancestors()
                .find(|p| p.join("lean/lakefile.toml").exists())
                .map(|p| p.join("lean"))
        })
        .unwrap_or(default)
}

/// Read a lemma file, check its lemmas with the SMT solver, and (with `lean`) have Lean check
/// the claimed proofs. Prints the statements nobody vouches for.
fn load_lemmas(f: &str, lean: bool) -> Result<Vec<rules::Lemma>, String> {
    let src = std::fs::read_to_string(f).map_err(|e| format!("{f}: {e}"))?;
    let dir = std::path::Path::new(f)
        .parent()
        .unwrap_or(std::path::Path::new("."));
    let mut lemmas = rules::parse(&src, dir).map_err(|e| format!("{f}: {e}"))?;
    rules::check_lemmas(&mut lemmas);
    if lean {
        rules::lean_check(&mut lemmas, &lean_dir())
            .map_err(|e| format!("{f}: Lean rejected the claimed proofs:\n{e}"))?;
        let ax = rules::LEAN_AXIOMS.with(|a| a.borrow().clone());
        if !ax.is_empty() {
            println!(
                "Lean proofs of the lemmas use the axioms: {}",
                ax.join(", ")
            );
        }
    }
    for lm in lemmas
        .iter()
        .filter(|l| l.smt == Some(false) && l.proof.is_none())
    {
        println!(
            "lemma {}: not proved by the SMT solver; the verdict assumes it (Lean proof needed):",
            lm.name
        );
        println!(
            "{}",
            rules::lean_statement(lm)
                .lines()
                .map(|l| format!("    {l}"))
                .collect::<Vec<_>>()
                .join("\n")
        );
    }
    Ok(lemmas)
}

/// `nocompiler-rel lemmas FILE.lem [--lean-check] [--emit-lean OUT.lean]`: check a lemma file
/// alone, and print who vouches for each lemma.
fn lemmas_cmd(args: &[String]) -> ExitCode {
    let Some(f) = args.first() else {
        eprintln!("usage: nocompiler-rel lemmas FILE.lem [--lean-check] [--emit-lean OUT.lean]");
        return ExitCode::from(2);
    };
    let lean = args.iter().any(|a| a == "--lean-check");
    let emit = args
        .iter()
        .position(|a| a == "--emit-lean")
        .and_then(|i| args.get(i + 1));
    let lemmas = match load_lemmas(f, lean) {
        Ok(l) => l,
        Err(e) => {
            eprintln!("{e}");
            return ExitCode::from(1);
        }
    };
    if let Some(out) = emit {
        match rules::lean_check_file(&lemmas) {
            Ok(Some(t)) => {
                if let Err(e) = std::fs::write(out, t) {
                    eprintln!("{out}: {e}");
                    return ExitCode::from(2);
                }
            }
            Ok(None) => eprintln!("no lemma claims a Lean proof; {out} not written"),
            Err(e) => {
                eprintln!("{e}");
                return ExitCode::from(2);
            }
        }
    }
    if args.iter().any(|a| a == "--lean-rules") {
        // one Lean `Rule` term per line, for prove
        for l in &lemmas {
            match rules::lean_rule(l) {
                Ok(t) => {
                    println!("RULE {} {t}", l.name);
                    // the lemma's Lean statement, and whether the file names a Lean proof of it
                    println!("PROP {} {}", l.name, rules::lean_prop(l));
                    if l.proof.is_some() {
                        println!("NAMED {}", l.name);
                    }
                }
                Err(e) => {
                    eprintln!("{}: {e}", l.name);
                    return ExitCode::from(1);
                }
            }
        }
        return ExitCode::SUCCESS;
    }
    for l in &lemmas {
        println!("{}: {}", l.name, provenance(l));
    }
    ExitCode::SUCCESS
}

/// The `nocompiler-rel` command line (also `nocompiler equiv`): `args` without the program name.
pub fn run(args: Vec<String>) -> ExitCode {
    let cmd = args.first().cloned().unwrap_or_default();
    if cmd == "cert" {
        return relcert::main(&args[1..]);
    }
    if cmd == "link" {
        return prove::link_main(&args[1..]);
    }
    if cmd == "prove" {
        return prove::main(&args[1..]);
    }
    if cmd == "verify" {
        return prove::verify_main(&args[1..]);
    }
    if cmd == "solvers" {
        // the SMT solvers the checker races (smt.rs), e.g. `z3+bitwuzla`
        println!("{}", smt::describe());
        return ExitCode::SUCCESS;
    }
    if cmd == "lemmas" {
        return lemmas_cmd(&args[1..]);
    }
    if cmd == "sig" {
        // `nocompiler-rel sig FILE.s[:FN]`: the regions and input ranges the signature states, as
        // JSON (for prove)
        let Some(spec) = args.get(1) else {
            eprintln!("usage: nocompiler-rel sig FILE.s[:FN]");
            return ExitCode::from(2);
        };
        return match load_sig(spec) {
            Ok(p) => {
                let regions: Vec<String> = p
                    .regions
                    .iter()
                    .map(|(r, o, n, w)| format!("[{r}, {o}, {n}, {w}]"))
                    .collect();
                let mut b: Vec<_> = p.bounds.iter().collect();
                b.sort();
                let bounds: Vec<String> = b
                    .iter()
                    .map(|((r, o), m)| format!("[{r}, {o}, {m}]"))
                    .collect();
                println!(
                    "{{\"regions\": [{}], \"bounds\": [{}]}}",
                    regions.join(", "),
                    bounds.join(", ")
                );
                ExitCode::SUCCESS
            }
            Err(e) => {
                eprintln!("{spec}: {e}");
                ExitCode::from(1)
            }
        };
    }
    if cmd != "infer" && cmd != "check" {
        eprintln!(
            "usage: nocompiler-rel infer --left L.elf:ENTRY:SIZE --right R.elf:ENTRY:SIZE [--outs 10,11] [--zone N] [--runs N] [--seed S]"
        );
        return ExitCode::from(2);
    }
    let mut left = None;
    let mut right = None;
    let mut o = infer::Opts {
        outs: vec![10],
        zone: 0,
        zone_auto: false,
        runs: 48,
        seed: 0x9e3779b97f4a7c15,
        buffer_facts: true,
    };
    let mut bound: Option<u64> = None;
    let mut entry = check::EntryFacts::default();
    let mut lemma_file: Option<String> = None;
    let mut lean_check = false;
    let mut sig_file: Option<String> = None;
    let mut i = 1;
    while i < args.len() {
        let v = args.get(i + 1).cloned().unwrap_or_default();
        match args[i].as_str() {
            "--left" => left = Some(v),
            "--right" => right = Some(v),
            "--outs" => {
                o.outs = v
                    .split(',')
                    .filter(|s| !s.is_empty())
                    .filter_map(|s| s.parse().ok())
                    .collect()
            }
            "--zone" => o.zone = v.parse().unwrap_or(0),
            "--zone-auto" => {
                o.zone_auto = true;
                i += 1;
                continue;
            }
            "--no-buffer-facts" => {
                o.buffer_facts = false;
                i += 1;
                continue;
            }
            "--runs" => o.runs = v.parse().unwrap_or(48),
            "--lemmas" => lemma_file = Some(v.clone()),
            "--sig" => sig_file = Some(v.clone()),
            "--lean-check" => {
                lean_check = true;
                i += 1;
                continue;
            }
            "--sext" => {
                for r in v.split(',').filter(|x| !x.is_empty()) {
                    match reg_num(r) {
                        Some(n) => entry.sext.push(n),
                        None => {
                            eprintln!("--sext: unknown register {r}");
                            return ExitCode::from(2);
                        }
                    }
                }
            }
            "--range" => {
                // REG:LO:HI, signed
                let p: Vec<&str> = v.split(':').collect();
                match (
                    p.first().and_then(|r| reg_num(r)),
                    p.get(1).and_then(|x| x.parse::<i64>().ok()),
                    p.get(2).and_then(|x| x.parse::<i64>().ok()),
                ) {
                    (Some(r), Some(lo), Some(hi)) if lo <= hi => {
                        entry.range.insert(r, (lo, hi));
                    }
                    _ => {
                        eprintln!("--range: expected REG:LO:HI, got {v}");
                        return ExitCode::from(2);
                    }
                }
            }
            "--assume" => entry.assume.push(v.clone()),
            "--bound" => bound = u64::from_str_radix(v.trim_start_matches("0x"), 16).ok(),
            "--seed" => o.seed = v.parse().unwrap_or(o.seed),
            a => {
                eprintln!("unknown argument {a}");
                return ExitCode::from(2);
            }
        }
        i += 2;
    }
    let (Some(l), Some(r)) = (left, right) else {
        eprintln!("--left and --right are required");
        return ExitCode::from(2);
    };
    let ((cl, el), (cr, er)) = match (side(&l), side(&r)) {
        (Ok(a), Ok(b)) => (a, b),
        (Err(e), _) | (_, Err(e)) => {
            eprintln!("{e}");
            return ExitCode::from(2);
        }
    };
    if cmd == "check" {
        let t = std::time::Instant::now();
        let lemmas = match &lemma_file {
            None => vec![],
            Some(f) => match load_lemmas(f, lean_check) {
                Ok(l) => l,
                Err(e) => {
                    eprintln!("{e}");
                    return ExitCode::from(2);
                }
            },
        };
        let pre = match &sig_file {
            None => None,
            Some(spec) => match load_sig(spec) {
                Ok(p) => {
                    println!(
                        "precondition from the signature: regions {}; {} input words bounded",
                        p.regions
                            .iter()
                            .map(|(r, o, n, w)| format!(
                                "x{r}+{o}:{n}{}",
                                if *w { " rw" } else { "" }
                            ))
                            .collect::<Vec<_>>()
                            .join(", "),
                        p.bounds.len()
                    );
                    Some(p)
                }
                Err(e) => {
                    eprintln!("{spec}: {e}");
                    return ExitCode::from(2);
                }
            },
        };
        let lemmas = std::rc::Rc::new(lemmas);
        let v = check::check(
            &cl,
            el,
            &cr,
            er,
            &o.outs,
            o.zone,
            bound,
            pre,
            lemmas.clone(),
            entry.clone(),
        );
        println!(
            "{} ({} atoms, {} values, {:?})",
            if v.equal { "equal" } else { "not shown equal" },
            v.atoms,
            v.lins,
            t.elapsed()
        );
        for (n, k) in &v.used {
            let by = lemmas
                .iter()
                .find(|l| &l.name == n)
                .map(provenance)
                .unwrap_or_default();
            println!("  using lemma {n} ×{k} ({by})");
        }
        for r in &v.reasons {
            println!("  {r}");
        }
        return if v.equal {
            ExitCode::SUCCESS
        } else {
            ExitCode::from(1)
        };
    }
    let (cands, note) = infer::infer(&cl, el, &cr, er, &o);
    if let Some(n) = note {
        eprint!("{n}");
    }
    println!("{}", cands.join("---\n"));
    if cands.is_empty() {
        ExitCode::from(1)
    } else {
        ExitCode::SUCCESS
    }
}

/// A register by ABI name (`a2`) or number (`x12`, `12`).
fn reg_num(r: &str) -> Option<u8> {
    let r = r.trim();
    if let Some(i) = infer::ABI.iter().position(|x| *x == r) {
        return Some(i as u8);
    }
    r.trim_start_matches('x')
        .parse::<u8>()
        .ok()
        .filter(|n| *n < 32)
}
