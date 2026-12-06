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
use clap::{Args, Parser, Subcommand, ValueEnum};
use nocompiler_typed::target::Target;
use serde_json::{Map, Value, json};
use std::process::ExitCode;

const BAD_INPUT: u8 = 3;

pub(crate) fn memory_bytes(value: &str) -> Option<u64> {
    let (number, scale) = match value.as_bytes().last() {
        Some(b'K') => (&value[..value.len() - 1], 1 << 10),
        Some(b'M') => (&value[..value.len() - 1], 1 << 20),
        Some(b'G') => (&value[..value.len() - 1], 1 << 30),
        _ => (value, 1),
    };
    number
        .parse::<u64>()
        .ok()?
        .checked_mul(scale)
        .filter(|n| *n > 0)
}

pub(crate) fn memory_limit(value: &str) -> Result<String, &'static str> {
    memory_bytes(value)
        .map(|_| value.to_owned())
        .ok_or("expected a positive byte count with an optional K, M or G suffix")
}

fn input_error(error: impl std::fmt::Display) -> ExitCode {
    eprintln!("{error}");
    ExitCode::from(BAD_INPUT)
}

#[derive(Clone)]
struct LinkedSide {
    file: String,
    entry: u64,
    end: u64,
}

fn linked_side(spec: &str) -> Result<LinkedSide, String> {
    let mut parts = spec.rsplitn(3, ':');
    let size = parts.next().ok_or("expected FILE:ENTRY:SIZE")?;
    let entry = parts.next().ok_or("expected FILE:ENTRY:SIZE")?;
    let file = parts
        .next()
        .filter(|f| !f.is_empty())
        .ok_or("expected FILE:ENTRY:SIZE")?;
    let num = |s: &str| {
        let s = s.trim();
        match s.strip_prefix("0x") {
            Some(h) => u64::from_str_radix(h, 16),
            None => s.parse(),
        }
        .map_err(|e| format!("{s}: {e}"))
    };
    let (entry, size) = (num(entry)?, num(size)?);
    let end = entry
        .checked_add(size)
        .ok_or("function address range overflows u64")?;
    if size == 0 || entry % 4 != 0 || size % 4 != 0 {
        return Err("function range must contain whole aligned instructions".into());
    }
    Ok(LinkedSide {
        file: file.into(),
        entry,
        end,
    })
}

fn side(spec: &LinkedSide) -> Result<Code, String> {
    let LinkedSide {
        file,
        entry,
        end: hi,
    } = spec;
    let (entry, hi) = (*entry, *hi);
    let bytes = std::fs::read(file).map_err(|e| format!("{file}: {e}"))?;
    let t = nocompiler_rv::Text::of_elf(&bytes).map_err(|e| format!("{file}: {e}"))?;
    let text_end = u128::from(t.text_addr) + t.text.len() as u128 * 4;
    if entry < t.text_addr || u128::from(hi) > text_end {
        return Err(format!("{file}: function range falls outside .text"));
    }
    Ok(Code {
        base: t.text_addr,
        words: t.text,
        lo: entry,
        hi,
        extra: Vec::new(),
    })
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
            eprintln!(
                "Lean proofs of the lemmas use the axioms: {}",
                ax.join(", ")
            );
        }
    }
    for lm in lemmas
        .iter()
        .filter(|l| l.smt == Some(false) && l.proof.is_none())
    {
        eprintln!(
            "lemma {}: not proved by the SMT solver; the verdict assumes it (Lean proof needed):",
            lm.name
        );
        eprintln!(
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
fn lemmas_cmd(args: LemmaArgs) -> ExitCode {
    let f = &args.file;
    let lemmas = match load_lemmas(f, args.lean_check) {
        Ok(l) => l,
        Err(e) => {
            eprintln!("{e}");
            return ExitCode::from(1);
        }
    };
    if let Some(out) = args.emit_lean {
        match rules::lean_check_file(&lemmas) {
            Ok(Some(t)) => {
                if let Err(e) = std::fs::write(&out, t) {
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
    if args.lean_rules {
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

#[derive(Args)]
pub struct LemmaArgs {
    file: String,
    #[arg(long)]
    lean_check: bool,
    #[arg(long)]
    emit_lean: Option<String>,
    #[arg(long)]
    lean_rules: bool,
}

#[derive(Args)]
struct LinkedPair {
    #[arg(long, value_name = "FILE:ENTRY:SIZE", value_parser = linked_side)]
    left: LinkedSide,
    #[arg(long, value_name = "FILE:ENTRY:SIZE", value_parser = linked_side)]
    right: LinkedSide,
    /// RV64 output registers as a comma-separated list.
    #[arg(long, default_value = "10", value_parser = registers)]
    outs: RvRegisters,
    /// Unobserved stack bytes below the entry stack pointer.
    #[arg(long)]
    zone: Option<u64>,
}

impl LinkedPair {
    fn load(&self) -> Result<(Code, Code), String> {
        Ok((side(&self.left)?, side(&self.right)?))
    }
}

#[derive(Clone)]
struct RvRegisters(Vec<u8>);

fn registers(value: &str) -> Result<RvRegisters, String> {
    if value.is_empty() {
        return Ok(RvRegisters(vec![]));
    }
    value
        .split(',')
        .map(|r| reg_num(r).ok_or_else(|| format!("unknown RV64 register {r:?}")))
        .collect::<Result<_, _>>()
        .map(RvRegisters)
}

fn signed_range(value: &str) -> Result<(u8, (i64, i64)), &'static str> {
    let [reg, lo, hi] = value
        .split(':')
        .collect::<Vec<_>>()
        .try_into()
        .map_err(|_| "expected REG:LO:HI")?;
    match (reg_num(reg), lo.parse(), hi.parse()) {
        (Some(reg), Ok(lo), Ok(hi)) if lo <= hi => Ok((reg, (lo, hi))),
        _ => Err("expected REG:LO:HI with a valid RV64 register and LO <= HI"),
    }
}

#[derive(Args)]
pub struct CheckArgs {
    #[command(flatten)]
    pair: LinkedPair,
    #[arg(long, value_parser = |s: &str| u64::from_str_radix(s.strip_prefix("0x").unwrap_or(s), 16))]
    bound: Option<u64>,
    #[arg(long)]
    sig: Option<String>,
    #[arg(long)]
    lemmas: Option<String>,
    #[arg(long, requires = "lemmas")]
    lean_check: bool,
    #[arg(long, value_parser = registers)]
    sext: Option<RvRegisters>,
    #[arg(long = "range", value_parser = signed_range)]
    ranges: Vec<(u8, (i64, i64))>,
    #[arg(long = "assume")]
    assumptions: Vec<String>,
    /// Write the verdict and lemma provenance as one JSON object.
    #[arg(long)]
    json: bool,
}

#[derive(Args)]
pub struct InferArgs {
    #[command(flatten)]
    pair: LinkedPair,
    /// Functions the left side calls, run as part of it (ADDR:SIZE, repeatable).
    #[arg(long, value_parser = callee_range)]
    left_extra: Vec<(u64, u64)>,
    /// Functions the right side calls (ADDR:SIZE, repeatable).
    #[arg(long, value_parser = callee_range)]
    right_extra: Vec<(u64, u64)>,
    #[arg(long, conflicts_with = "zone")]
    zone_auto: bool,
    #[arg(long)]
    no_buffer_facts: bool,
    #[arg(long, default_value_t = 48, value_parser = clap::value_parser!(u64).range(1..))]
    runs: u64,
    #[arg(long, default_value_t = 0x9e3779b97f4a7c15)]
    seed: u64,
    /// Report candidates and any sampled divergence as JSON.
    #[arg(long)]
    json: bool,
}

#[derive(Clone, Copy, ValueEnum)]
enum Inference {
    Rust,
    Lean,
}

#[derive(Args)]
pub struct ProveArgs {
    #[arg(value_name = "LEFT.s[:FUNCTION]")]
    left: String,
    #[arg(value_name = "RIGHT.s[:FUNCTION]")]
    right: String,
    /// Output registers (default: a0 on RV64, x0 on AArch64).
    #[arg(long, default_value = "a0")]
    outs: String,
    /// Unobserved stack bytes below the entry stack pointer.
    #[arg(long)]
    zone: Option<u64>,
    /// Bytes below the entry stack pointer where the right function's entry memory may differ
    /// (RV64 general checker; emits `total_equiv_left_zone` with --kernel).
    #[arg(long, default_value_t = 0)]
    entry_zone: u64,
    /// Additional entry fact in the selected proof route’s term syntax (repeatable).
    #[arg(long)]
    pre: Vec<String>,
    /// RV64 entry registers that hold sign-extended 32-bit values.
    #[arg(long, default_value = "")]
    sext: String,
    /// RV64 signed entry range REG:LO:HI (repeatable).
    #[arg(long)]
    range: Vec<String>,
    /// DAG memory range REG:OFF:LEN (AArch64 also allows :ro).
    #[arg(long)]
    region: Vec<String>,
    /// Write proof artifacts under DIR.
    #[arg(long)]
    keep: Option<String>,
    /// RV64 normalization rules and their proof provenance; its `(goal …)` items are goals of
    /// the path checker proved by hand (docs/typed/relational.md, "Goals proved by hand").
    #[arg(long, alias = "hand")]
    lemmas: Option<String>,
    /// Report each path-checker goal still undecided after N seconds as a goal to prove by hand
    /// (0: off; default 60).
    #[arg(long)]
    goal_secs: Option<u64>,
    /// After a rejection with an open goal, assume it and check again, up to N times.
    #[arg(long, default_value_t = 0)]
    goal_rounds: u32,
    /// Request kernel-mode proof checking.
    #[arg(long)]
    kernel: bool,
    /// Require typed exports before running the RV64 equivalence checker.
    #[arg(long)]
    require_typed: bool,
    /// Skip the initial shared-graph checkers.
    #[arg(long, conflicts_with = "dag")]
    no_dag: bool,
    /// Legacy spelling retained for compatibility. Shared-graph routes are enabled by default.
    #[arg(long)]
    dag: bool,
    /// Use the RV64 bitvector path.
    #[arg(long)]
    bv: bool,
    /// Read a certificate from FILE.
    #[arg(long)]
    cert: Option<String>,
    /// Require an accepted Lean theorem.
    #[arg(long, conflicts_with = "sides")]
    prove: bool,
    /// Certificate proposer (default: Rust on RV64, Lean on AArch64).
    #[arg(long, value_enum)]
    infer: Option<Inference>,
    /// Use individual paths in the RV64 path checker.
    #[arg(long)]
    paths: bool,
    /// Omit the typed checker's unary facts at cuts (RV64 STy, AArch64 point types).
    #[arg(long)]
    no_sty: bool,
    /// Omit RV64 capability separation facts.
    #[arg(long)]
    no_cap: bool,
    /// Report the linked images and label mappings.
    #[arg(long, conflicts_with = "bv")]
    sides: bool,
    /// Select the architecture of the assembly pair.
    #[arg(long, value_parser = proof_target)]
    target: Option<Target>,
    /// Memory limit per Lean job (REL_MEM, default 4G).
    #[arg(long, value_parser = memory_limit)]
    mem: Option<String>,
    /// Default Lean job timeout in seconds (REL_TIMEOUT).
    #[arg(long, value_parser = clap::value_parser!(u64).range(1..=i64::MAX as u64))]
    timeout: Option<u64>,
    /// Time limit for the RV64 safety proof stage (REL_SAFE_SECS).
    #[arg(long, value_parser = clap::value_parser!(u64).range(1..=i64::MAX as u64))]
    safe_secs: Option<u64>,
    /// Time limit for certificate proof checking (REL_SAT_SECS).
    #[arg(long, value_parser = clap::value_parser!(u64).range(1..=i64::MAX as u64))]
    sat_secs: Option<u64>,
    /// Time limit for the RV64 bitvector proof stage (REL_BV_SECS).
    #[arg(long, value_parser = clap::value_parser!(u64).range(1..=i64::MAX as u64))]
    bv_secs: Option<u64>,
    /// Time limit for lemma proof search (REL_LEMMA_SECS).
    #[arg(long, value_parser = clap::value_parser!(u64).range(1..=i64::MAX as u64))]
    lemma_secs: Option<u64>,
}

fn proof_target(value: &str) -> Result<Target, &'static str> {
    match value {
        "riscv64-unknown-elf" => Ok(Target::Riscv64),
        "aarch64-unknown-elf" => Ok(Target::Aarch64),
        "thumbv7em-none-eabi" | "thumbv7m-none-eabi" => Ok(Target::Thumb),
        _ => Target::parse(value).ok_or("expected riscv64, aarch64, or thumb"),
    }
}

fn link_tag(tag: &str) -> Result<String, &'static str> {
    let path = std::path::Path::new(tag);
    match (path.components().next(), path.file_name()) {
        (Some(std::path::Component::Normal(part)), Some(name)) if part == tag && name == tag => {
            Ok(tag.into())
        }
        _ => Err("expected a single artifact name"),
    }
}

#[derive(Subcommand)]
pub enum EquivCommand {
    /// Run the RV64 straight-line Rust checker on linked ELF ranges.
    Check(CheckArgs),
    /// Propose RV64 certificates from linked ELF ranges.
    Infer(InferArgs),
    /// Check a certificate or request a Lean theorem for two assembly functions.
    Prove(ProveArgs),
    /// Convert or explain a relational certificate.
    Cert(relcert::CertArgs),
    /// Assemble and link a function and print ELF:ENTRY:SIZE.
    Link {
        source: String,
        dir: String,
        #[arg(value_parser = link_tag)]
        tag: Option<String>,
    },
    /// Print the active SMT solvers.
    Solvers,
    /// Check lemmas and report their provenance.
    Lemmas(LemmaArgs),
    /// Print the regions and input ranges of an RV64 signature as JSON.
    Sig { source: String },
    /// Prove that CANDIDATE may replace FUNC in ORIG.elf (`verify ORIG.elf:FUNC[,FUNC] CANDIDATE`):
    /// the ISA comes from the ELF, the strongest theorem available is built, and the JSON
    /// report gives the level reached and the remaining assumptions.
    Verify(prove::VerifyArgs),
    /// Deprecated alias: use `verify ORIG.elf:FUNC CANDIDATE`.
    #[command(hide = true)]
    L4(crate::l4gen::L4Args),
}

#[derive(Parser)]
#[command(name = "nocompiler-rel")]
struct Cli {
    #[command(subcommand)]
    command: EquivCommand,
}

pub fn run(args: Vec<String>) -> ExitCode {
    match Cli::try_parse_from(std::iter::once("nocompiler-rel".to_owned()).chain(args)) {
        Ok(cli) => cli.command.run(),
        Err(err) => {
            let code = err.exit_code();
            let _ = err.print();
            ExitCode::from(code as u8)
        }
    }
}

impl EquivCommand {
    pub fn run(self) -> ExitCode {
        match self {
            Self::Check(args) => args.run(),
            Self::Infer(args) => args.run(),
            Self::Prove(args) => args.run(),
            Self::Cert(args) => args.run(),
            Self::Link { source, dir, tag } => {
                let mut args = vec![source, dir];
                args.extend(tag);
                prove::link_main(&args)
            }
            Self::Solvers => {
                println!("{}", smt::describe());
                ExitCode::SUCCESS
            }
            Self::Lemmas(args) => lemmas_cmd(args),
            Self::Sig { source } => match load_sig(&source) {
                Ok(p) => {
                    let mut bounds: Vec<_> =
                        p.bounds.iter().map(|(&(r, o), &m)| (r, o, m)).collect();
                    bounds.sort();
                    println!("{}", json!({"regions": p.regions, "bounds": bounds}));
                    ExitCode::SUCCESS
                }
                Err(e) => input_error(format!("{source}: {e}")),
            },
            Self::Verify(args) => args.run(),
            Self::L4(args) => {
                eprintln!(
                    "nocompiler-rel: `l4` is deprecated; use `verify ORIG.elf:FUNC CANDIDATE`"
                );
                args.run()
            }
        }
    }
}

impl CheckArgs {
    fn run(self) -> ExitCode {
        let (cl, cr) = match self.pair.load() {
            Ok(sides) => sides,
            Err(e) => return input_error(e),
        };
        let entry = check::EntryFacts {
            sext: self.sext.map_or_else(Vec::new, |regs| regs.0),
            range: self.ranges.into_iter().collect(),
            assume: self.assumptions,
        };
        let outs: Vec<usize> = self.pair.outs.0.into_iter().map(usize::from).collect();
        let t = std::time::Instant::now();
        let lemmas = match &self.lemmas {
            None => vec![],
            Some(f) => match load_lemmas(f, self.lean_check) {
                Ok(l) => l,
                Err(e) => {
                    eprintln!("{e}");
                    return ExitCode::from(BAD_INPUT);
                }
            },
        };
        let pre = match &self.sig {
            None => None,
            Some(spec) => match load_sig(spec) {
                Ok(p) => {
                    eprintln!(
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
                    return ExitCode::from(BAD_INPUT);
                }
            },
        };
        let lemmas = std::rc::Rc::new(lemmas);
        let v = check::check(
            &cl,
            cl.lo,
            &cr,
            cr.lo,
            &outs,
            self.pair.zone.unwrap_or(0),
            self.bound,
            pre,
            lemmas.clone(),
            entry,
        );
        let used: Vec<_> = v
            .used
            .iter()
            .map(|(name, count)| {
                let by = lemmas
                    .iter()
                    .find(|l| &l.name == name)
                    .map(provenance)
                    .unwrap_or_default();
                (name, count, by)
            })
            .collect();
        if self.json {
            println!(
                "{}",
                json!({
                    "schema_version": 1,
                    "target": "riscv64",
                    "status": if v.equal { "checker-accepted" } else { "unknown" },
                    "atoms": v.atoms,
                    "values": v.lins,
                    "reasons": v.reasons,
                    "linked_region_candidates": crate::linked_region::report(&cl, &cr),
                    "lemmas": used.iter().map(|(name, count, by)| json!({
                        "name": name, "count": count, "provenance": by,
                    })).collect::<Vec<_>>(),
                })
            );
        } else {
            println!(
                "{} ({} atoms, {} values, {:?})",
                if v.equal {
                    "equal by the Rust checker"
                } else {
                    "not shown equal"
                },
                v.atoms,
                v.lins,
                t.elapsed()
            );
            for (name, count, by) in used {
                println!("  using lemma {name} ×{count} ({by})");
            }
            for reason in &v.reasons {
                println!("  {reason}");
            }
        }
        if v.equal {
            ExitCode::SUCCESS
        } else {
            ExitCode::from(1)
        }
    }
}

fn callee_range(s: &str) -> Result<(u64, u64), String> {
    let (a, n) = s.split_once(':').ok_or("expected ADDR:SIZE")?;
    let num = |s: &str| match s.trim().strip_prefix("0x") {
        Some(h) => u64::from_str_radix(h, 16).map_err(|e| e.to_string()),
        None => s
            .trim()
            .parse()
            .map_err(|e: std::num::ParseIntError| e.to_string()),
    };
    Ok((num(a)?, num(n)?))
}

impl InferArgs {
    fn run(self) -> ExitCode {
        let (mut cl, mut cr) = match self.pair.load() {
            Ok(sides) => sides,
            Err(e) => return input_error(e),
        };
        cl.extra = self.left_extra.clone();
        cr.extra = self.right_extra.clone();
        let Ok(runs) = usize::try_from(self.runs) else {
            eprintln!("--runs exceeds the platform limit");
            return ExitCode::from(2);
        };
        let o = infer::Opts {
            outs: self.pair.outs.0.into_iter().map(usize::from).collect(),
            zone: self.pair.zone.unwrap_or(0),
            zone_auto: self.zone_auto,
            runs,
            seed: self.seed,
            buffer_facts: !self.no_buffer_facts,
        };
        let (cands, note) = infer::infer(&cl, cl.lo, &cr, cr.lo, &o);
        if self.json {
            println!(
                "{}",
                json!({
                    "schema_version": 1,
                    "target": "riscv64",
                    "status": if cands.is_empty() {
                        if note.is_some() { "sampled-divergence" } else { "unknown" }
                    } else { "candidates" },
                    "candidates": cands,
                    "sampled_divergence": note,
                })
            );
        } else {
            if let Some(n) = note {
                eprint!("{n}");
            }
            println!("{}", cands.join("---\n"));
        }
        if cands.is_empty() {
            ExitCode::from(1)
        } else {
            ExitCode::SUCCESS
        }
    }
}

impl ProveArgs {
    // `Opts` fields are reachable here since the split (P10); the assignments stay as they were.
    #[allow(clippy::field_reassign_with_default)]
    fn run(self) -> ExitCode {
        let mut o = prove::Opts::default();
        o.left = self.left;
        o.right = self.right;
        o.outs = self.outs;
        o.zone = self.zone;
        o.entry_zone = self.entry_zone;
        o.pre = self.pre;
        o.sext = self.sext;
        o.range = self.range;
        o.region = self.region;
        o.keep = self.keep;
        o.lemmas = self.lemmas;
        o.goal_secs = self.goal_secs;
        o.goal_rounds = self.goal_rounds;
        o.kernel = self.kernel;
        o.require_typed = self.require_typed;
        o.no_dag = self.no_dag || self.sides;
        o.dag = self.dag;
        o.bv = self.bv;
        o.cert = self.cert;
        o.prove = self.prove;
        o.infer = match self.infer {
            None => "",
            Some(Inference::Rust) => "rust",
            Some(Inference::Lean) => "lean",
        }
        .into();
        o.paths = self.paths;
        o.no_sty = self.no_sty;
        o.no_cap = self.no_cap;
        o.sides = self.sides;
        o.target = self.target.map(|t| t.as_str().to_owned());

        if let Some(mem) = self
            .mem
            .or_else(|| std::env::var("REL_MEM").is_err().then(|| "4G".into()))
        {
            prove::set_setting("REL_MEM", mem);
        }
        for (key, value) in [
            ("REL_TIMEOUT", self.timeout),
            ("REL_SAFE_SECS", self.safe_secs),
            ("REL_SAT_SECS", self.sat_secs),
            ("REL_BV_SECS", self.bv_secs),
            ("REL_LEMMA_SECS", self.lemma_secs),
        ] {
            if let Some(value) = value {
                prove::set_setting(key, value.to_string());
            }
        }

        let requested_target = self
            .target
            .or_else(|| proof_target(&std::env::var("REL_TARGET").ok()?).ok());
        if let Some(target) = requested_target {
            prove::set_setting("REL_TARGET", target.as_str().into());
        }
        let preflight = [(&o.left, "left"), (&o.right, "right")].map(|(spec, side)| {
            if let Some(elf_path) = crate::deploy::elf_path(spec) {
                return std::fs::read(elf_path)
                    .map_err(|e| format!("{side}: {elf_path}: {e}"))
                    .and_then(|bytes| {
                        let detected = Target::of_elf(&bytes).ok_or_else(|| {
                            format!("{side}: {elf_path}: unsupported ELF machine")
                        })?;
                        if let Some(req) = requested_target
                            && req != detected
                        {
                            return Err(format!(
                                "{side}: --target {}, but {elf_path} is {}",
                                req.as_str(),
                                detected.as_str()
                            ));
                        }
                        Ok(detected)
                    });
            }
            let path = match spec.rsplit_once(':') {
                Some((path, name)) if !name.is_empty() && !name.contains('/') => path,
                _ => spec,
            };
            std::fs::read_to_string(path)
                .map(|text| {
                    requested_target
                        .or_else(|| Target::detect(&text))
                        .unwrap_or(Target::Riscv64)
                })
                .map_err(|e| format!("{side}: {path}: {e}"))
        });
        let (mut report, code) = match preflight {
            [Err(error), _] | [_, Err(error)] => {
                (Map::from_iter([("error".into(), json!(error))]), BAD_INPUT)
            }
            [Ok(left), Ok(right)] if left != right => (
                Map::from_iter([(
                    "error".into(),
                    json!(
                        "the two sources select different targets; use --target for an ambiguous source"
                    ),
                )]),
                BAD_INPUT,
            ),
            [Ok(target), Ok(_)] => {
                let (mut report, code) = match validate_prove_inputs(&o, target) {
                    Ok(()) => prove::prove(&o).unwrap_or_else(|error| {
                        (Map::from_iter([("error".into(), json!(error))]), 6)
                    }),
                    Err(error) => (Map::from_iter([("error".into(), json!(error))]), BAD_INPUT),
                };
                report
                    .entry("target")
                    .or_insert_with(|| json!(target.as_str()));
                (report, code)
            }
        };
        let (status, code) = prove_result(&report, code, self.prove, self.kernel);
        if status == "proof-mode-mismatch" {
            report.insert("requested_mode".into(), json!("kernel"));
        }
        report.insert("schema_version".into(), json!(1));
        report.insert("status".into(), json!(status));
        println!("{}", Value::Object(report));
        ExitCode::from(code)
    }
}

fn validate_prove_inputs(o: &prove::Opts, target: Target) -> Result<(), String> {
    if o.require_typed && target != Target::Riscv64 {
        return Err("--require-typed is only supported for RV64".into());
    }
    if target == Target::Aarch64 {
        let unsupported = [
            (o.bv, "--bv"),
            (!o.sext.is_empty(), "--sext"),
            (!o.range.is_empty(), "--range"),
            (o.lemmas.is_some(), "--lemmas"),
            (o.paths, "--paths"),
            (o.no_cap, "--no-cap"),
        ];
        if let Some((_, flag)) = unsupported.into_iter().find(|(specified, _)| *specified) {
            return Err(format!("{flag} is unavailable for AArch64"));
        }
        relcert::set_a64(true);
        crate::a64::outs(o)?;
    } else if target == Target::Thumb {
        let unsupported = [
            (o.bv, "--bv"),
            (!o.sext.is_empty(), "--sext"),
            (!o.range.is_empty(), "--range"),
            (o.lemmas.is_some(), "--lemmas"),
            (o.paths, "--paths"),
            (o.no_cap, "--no-cap"),
            (o.entry_zone != 0, "--entry-zone"),
        ];
        if let Some((_, flag)) = unsupported.into_iter().find(|(specified, _)| *specified) {
            return Err(format!("{flag} is unavailable for Thumb"));
        }
        relcert::set_thumb(true);
        crate::thumb::outs(o)?;
    } else {
        relcert::set_a64(false);
        for (flag, regs) in [("--outs", &o.outs), ("--sext", &o.sext)] {
            if !regs.is_empty() {
                for reg in regs.split(',') {
                    prove::reg(reg).map_err(|error| format!("{flag}: {error}"))?;
                }
            }
        }
        for region in &o.region {
            prove::region(region).map_err(|error| format!("--region: {error}"))?;
        }
    }
    for file in [&o.cert, &o.lemmas].into_iter().flatten() {
        std::fs::read_to_string(file).map_err(|error| format!("{file}: {error}"))?;
    }
    Ok(())
}

fn prove_result(
    report: &Map<String, Value>,
    code: u8,
    require_proof: bool,
    require_kernel: bool,
) -> (&'static str, u8) {
    let field = |key| report.get(key).and_then(Value::as_str);
    match (code, field("verdict"), field("proof")) {
        (3, Some("sides"), _) => ("sides", 0),
        (0, _, Some("partial" | "total" | "total-left")) => {
            if require_kernel && field("mode") != Some("kernel") {
                ("proof-mode-mismatch", 1)
            } else {
                ("proved", 0)
            }
        }
        (0, Some("accept" | "accept (checker)"), _) => {
            ("checker-accepted", u8::from(require_proof))
        }
        (1, _, _) => ("unknown", 1),
        (2, Some("cert-error"), _) | (BAD_INPUT, _, _) => ("invalid-input", BAD_INPUT),
        (5, _, _) => ("resource-limit", 5),
        (2, Some("lean-error"), _)
            if field("error").is_some_and(|error| {
                error.starts_with("error: timed out after ")
                    || error.starts_with("error: out of memory or stopped (REL_MEM=")
            }) =>
        {
            ("resource-limit", 5)
        }
        _ => ("tool-error", 6),
    }
}

/// A register by ABI name (`a2`) or number (`x12`, `12`).
fn reg_num(r: &str) -> Option<u8> {
    let r = r.trim();
    prove::reg(r)
        .ok()
        .or_else(|| r.parse::<u8>().ok().filter(|n| *n < 32))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_checker_acceptance_cannot_satisfy_a_proof_request() {
        let mut report = Map::from_iter([("verdict".into(), json!("accept (checker)"))]);
        assert_eq!(
            prove_result(&report, 0, false, false),
            ("checker-accepted", 0)
        );
        assert_eq!(
            prove_result(&report, 0, true, false),
            ("checker-accepted", 1)
        );
        report.insert("proof".into(), json!("failed"));
        assert_eq!(prove_result(&report, 1, true, false), ("unknown", 1));
        report.insert("proof".into(), json!("partial"));
        assert_eq!(prove_result(&report, 0, true, false), ("proved", 0));
        report.insert("mode".into(), json!("native"));
        assert_eq!(
            prove_result(&report, 0, true, true),
            ("proof-mode-mismatch", 1)
        );
        report.insert("mode".into(), json!("kernel"));
        assert_eq!(prove_result(&report, 0, true, true), ("proved", 0));
        report.insert("verdict".into(), json!("lean-error"));
        report.insert("error".into(), json!("error: timed out after 35 s"));
        assert_eq!(prove_result(&report, 2, true, false), ("resource-limit", 5));
    }
}
