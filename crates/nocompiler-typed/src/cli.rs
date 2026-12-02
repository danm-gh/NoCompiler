//! `nocompiler-typed check FILE.s [--ledger OUT.json] [--states] [--image LINKED.elf] …`
//!
//! Checks every safe function of a typed assembly file. Exit status 0 when all pass, 1 when
//! one is rejected or a requested proof is unavailable, 2 on usage, 3 on invalid input.

use crate::target::Target;
use crate::{asm, check, ledger};
use clap::{Args, Parser, Subcommand, ValueEnum};
use std::collections::BTreeMap;
use std::process::ExitCode;

pub(crate) struct Image {
    pub addresses: BTreeMap<String, u64>,
    pub sizes: Option<BTreeMap<String, u64>>,
    pub text: (u64, Vec<u32>),
}

fn read_elf(path: &str) -> Result<(Target, Vec<u8>), String> {
    let bytes = std::fs::read(path).map_err(|e| format!("{path}: {e}"))?;
    let target =
        Target::of_elf(&bytes).ok_or_else(|| format!("{path}: expected an RV64 or AArch64 ELF"))?;
    Ok((target, bytes))
}

fn load_image(bytes: &[u8]) -> Result<Image, String> {
    Ok(Image {
        addresses: crate::object::symbol_addresses(bytes)?,
        sizes: crate::object::symbol_sizes(bytes).ok(),
        text: crate::object::text_words(bytes)?,
    })
}

pub(crate) fn finish_ledger(
    mut report: serde_json::Value,
    target: Target,
    accepted: bool,
    proof_attempt: Option<serde_json::Value>,
) -> serde_json::Value {
    use serde_json::json;
    report["schema_version"] = json!(1);
    report["target"] = json!(target.as_str());
    report["checker_status"] = json!(if accepted { "accepted" } else { "rejected" });
    report["status"] = json!(match (accepted, proof_attempt.as_ref()) {
        (false, _) => "checker-rejected",
        (true, None) => "checker-accepted",
        (true, Some(attempt)) if attempt["status"] == "proved" => "proved",
        (true, Some(_)) => "unknown",
    });
    if let Some(attempt) = proof_attempt {
        report["proof_attempt"] = attempt;
    }
    report
}

pub(crate) fn input_error(error: impl std::fmt::Display) -> ExitCode {
    eprintln!("{error}");
    ExitCode::from(3)
}

#[derive(Clone, Copy, ValueEnum)]
enum LoopMode {
    Natural,
    Interval,
}

#[derive(Args)]
pub struct CheckArgs {
    file: String,
    #[arg(long, value_parser = parse_target)]
    target: Option<crate::target::Target>,
    #[arg(long)]
    pub(crate) ledger: Option<String>,
    #[arg(long)]
    pub(crate) states: bool,
    #[arg(long)]
    pub(crate) object: Option<String>,
    #[arg(long)]
    pub(crate) image: Option<String>,
    #[arg(long)]
    pub(crate) export_lean: Option<String>,
    #[arg(long)]
    pub(crate) export_json: Option<String>,
    #[arg(long, requires_all = ["image", "export_lean"])]
    pub(crate) prove: bool,
    #[arg(long)]
    pub(crate) certs: bool,
    #[arg(long)]
    pub(crate) lean_dir: Option<String>,
    #[arg(long, default_value = "natural")]
    loops: LoopMode,
}

impl CheckArgs {
    pub(crate) fn natural_loops(&self) -> bool {
        matches!(self.loops, LoopMode::Natural)
    }
}

pub fn parse_target(value: &str) -> Result<crate::target::Target, &'static str> {
    crate::target::Target::parse(value).ok_or("expected riscv64 or aarch64")
}

#[derive(Args)]
pub struct LinkArgs {
    #[arg(required = true)]
    files: Vec<String>,
    #[arg(long, default_value = "natural")]
    loops: LoopMode,
    #[arg(long)]
    image: Option<String>,
    #[arg(long, requires = "prove")]
    export_lean: Option<String>,
    #[arg(long, requires = "prove")]
    lean_dir: Option<String>,
    #[arg(long, requires = "image")]
    prove: bool,
}

#[derive(Subcommand)]
enum Command {
    /// Check the contracts of a typed assembly file.
    Check(CheckArgs),
    /// Check the contracts of a group of typed assembly files.
    Link(LinkArgs),
}

#[derive(Parser)]
#[command(name = "nocompiler-typed")]
struct Cli {
    #[command(subcommand)]
    command: Command,
}

/// The command line for the standalone checker and the top-level safety command.
pub fn run(args: Vec<String>) -> ExitCode {
    run_named("nocompiler-typed", args)
}

/// Parse the shared safety commands with a name appropriate to the entry point.
pub fn run_named(name: &str, args: Vec<String>) -> ExitCode {
    let cli = match Cli::try_parse_from(std::iter::once(name.to_owned()).chain(args)) {
        Ok(cli) => cli,
        Err(err) => {
            let code = err.exit_code();
            let _ = err.print();
            return ExitCode::from(code as u8);
        }
    };
    match cli.command {
        Command::Check(args) => check_file(args),
        Command::Link(args) => link(args),
    }
}

pub fn link(args: LinkArgs) -> ExitCode {
    let natural = matches!(args.loops, LoopMode::Natural);
    let mut files = Vec::new();
    for path in args.files {
        match std::fs::read_to_string(&path) {
            Ok(src) => {
                if Target::detect(&src) == Some(Target::Aarch64) {
                    return input_error(format!(
                        "{path}: safe link supports RV64; use safe check for AArch64"
                    ));
                }
                files.push((path, src));
            }
            Err(e) => {
                eprintln!("{path}: {e}");
                return ExitCode::from(3);
            }
        }
    }
    let r = crate::link::link(
        &files,
        check::Options {
            record: false,
            natural_loops: natural,
        },
    );
    for e in &r.functions {
        println!("{}: {} ({})", e.name, e.status, e.file);
    }
    let mut proved = !args.prove;
    if let (true, Some(img_file)) = (args.prove && r.ok(), &args.image) {
        let bytes = match std::fs::read(img_file) {
            Ok(b) => b,
            Err(e) => {
                eprintln!("{img_file}: {e}");
                return ExitCode::from(3);
            }
        };
        if Target::of_elf(&bytes) != Some(Target::Riscv64) {
            return input_error(format!("{img_file}: expected an RV64 linked image"));
        }
        let (Ok(image), Ok(text)) = (
            crate::object::symbol_addresses(&bytes),
            crate::object::text_words(&bytes),
        ) else {
            eprintln!("{img_file}: not a linked ELF with .text");
            return ExitCode::from(3);
        };
        let sizes = crate::object::symbol_sizes(&bytes).ok();
        let mut checked = Vec::new();
        for (path, src) in &files {
            let prog = match asm::parse(src) {
                Ok(p) => p,
                Err(e) => {
                    eprintln!("{path}:{}: [syntax] {}", e.line, e.msg);
                    return ExitCode::from(3);
                }
            };
            let (ck, rep) = check::check_program_opts(
                &prog,
                check::Options {
                    record: true,
                    natural_loops: natural,
                },
            );
            checked.push((path.clone(), prog, ck, rep));
        }
        let dir = args
            .lean_dir
            .clone()
            .map(std::path::PathBuf::from)
            .unwrap_or_else(crate::prove::default_lean_dir);
        let lean_dir = dir.as_path();
        let result = crate::export::to_lean_linked(&checked, &image, &text, sizes.as_ref())
            .and_then(|m| crate::prove::certgen_text(lean_dir, &m))
            .and_then(|m| {
                if let Some(out) = &args.export_lean {
                    std::fs::write(out, &m).map_err(|e| format!("{out}: {e}"))?;
                }
                crate::prove::run_lean(lean_dir, &m, "prog_meets")
            });
        match result {
            Ok(ax) if crate::prove::standard(&ax) => {
                proved = true;
                println!("prove: prog_meets (axioms: {})", ax.join(", "));
            }
            Ok(ax) => println!("prove: not proved: nonstandard axioms {}", ax.join(", ")),
            Err(e) => println!("prove: not proved: {e}"),
        }
    }
    for (f, e) in &r.errors {
        println!(
            "{f}:{}: [{}] {}",
            e.line,
            e.rule.as_str(),
            e.msg.lines().next().unwrap_or("")
        );
    }
    if r.errors
        .iter()
        .any(|(_, e)| matches!(e.rule, check::Rule::Syntax))
    {
        ExitCode::from(3)
    } else if r.ok() && proved {
        ExitCode::SUCCESS
    } else {
        ExitCode::from(1)
    }
}

pub fn check_file(args: CheckArgs) -> ExitCode {
    let file = &args.file;
    let src = match std::fs::read_to_string(file) {
        Ok(src) => src,
        Err(e) => {
            eprintln!("{file}: {e}");
            return ExitCode::from(3);
        }
    };
    let image_input = match args.image.as_deref().map(read_elf).transpose() {
        Ok(image) => image,
        Err(e) => return input_error(e),
    };
    let object_input = match args.object.as_deref().map(read_elf).transpose() {
        Ok(object) => object,
        Err(e) => return input_error(e),
    };
    let target = args
        .target
        .or_else(|| image_input.as_ref().map(|(target, _)| *target))
        .or_else(|| object_input.as_ref().map(|(target, _)| *target))
        .or_else(|| Target::detect(&src))
        .unwrap_or(Target::Riscv64);
    for (path, input) in [(&args.image, &image_input), (&args.object, &object_input)] {
        if let (Some(path), Some((actual, _))) = (path, input)
            && *actual != target
        {
            return input_error(format!(
                "{path}: expected {}, found {}",
                target.as_str(),
                actual.as_str()
            ));
        }
    }
    let image = match image_input {
        Some((_, bytes)) => match load_image(&bytes) {
            Ok(image) => Some(image),
            Err(e) => {
                return input_error(format!(
                    "{}: {e}",
                    args.image.as_deref().unwrap_or_default()
                ));
            }
        },
        None => None,
    };
    let object_bytes = match object_input {
        Some((_, bytes)) => {
            if let Err(e) = crate::object::validate_object(&bytes) {
                return input_error(format!(
                    "{}: {e}",
                    args.object.as_deref().unwrap_or_default()
                ));
            }
            Some(bytes)
        }
        None => None,
    };
    if target == Target::Aarch64 {
        return crate::a64::cli::check_file(
            file,
            &src,
            &args,
            image.as_ref(),
            object_bytes.as_deref(),
        );
    }
    let natural = args.natural_loops();
    let CheckArgs {
        ledger: ledger_out,
        prove,
        certs,
        lean_dir,
        states,
        export_lean,
        export_json,
        ..
    } = args;
    let prog = match asm::parse(&src) {
        Ok(p) => p,
        Err(e) => {
            eprintln!("{file}:{}: [syntax] {}", e.line, e.msg);
            return ExitCode::from(3);
        }
    };
    let sizes = image.as_ref().and_then(|image| image.sizes.as_ref());
    let text = image.as_ref().map(|image| &image.text);
    let image = image.as_ref().map(|image| &image.addresses);
    let mut resolved;
    let proof_program = if prove && let Some(image) = image {
        resolved = prog.clone();
        crate::indirect::resolve_register_calls(&mut resolved, image);
        &resolved
    } else {
        &prog
    };
    let (ck, mut rep) = check::check_program_opts(
        proof_program,
        check::Options {
            record: ledger_out.is_some()
                || states
                || export_lean.is_some()
                || export_json.is_some(),
            natural_loops: natural,
        },
    );
    if let Some(bytes) = &object_bytes {
        rep.global.extend(crate::object::compare(&prog, bytes));
    }
    for e in &rep.global {
        println!("{file}:{}: [{}] {}", e.line, e.rule.as_str(), e.msg);
    }
    for f in &rep.funcs {
        let kind = match f.kind {
            Some(crate::syntax::FnKind::Safe) => "safe",
            Some(crate::syntax::FnKind::Unsafe) => "unsafe",
            Some(crate::syntax::FnKind::Extern) => "extern",
            None => "?",
        };
        match &f.error {
            None if kind == "safe" => println!(
                "{}: checked ({} queries, {} µs)",
                f.name, f.nqueries, f.micros
            ),
            None => println!("{}: {kind} (contract assumed, body not checked)", f.name),
            Some(e) => println!(
                "{}: REJECTED {file}:{}: [{}] {}",
                f.name,
                e.line,
                e.rule.as_str(),
                e.msg
            ),
        }
        if states {
            for (ix, line, s) in &f.states {
                println!("  @{ix} line {line}: {s}");
            }
        }
    }
    let code = if prove { text } else { None };
    let stem = std::path::Path::new(file)
        .file_stem()
        .and_then(|s| s.to_str())
        .unwrap_or("prog");
    let module_id: String = stem
        .chars()
        .map(|c| if c.is_alphanumeric() { c } else { '_' })
        .collect();
    let module = format!("NoCompiler.Typed.Export.{module_id}");
    let mut proof = None;
    let mut proof_attempt = None;
    let mut record_proof = |status: &str, reason: Option<String>| {
        proof_attempt = Some(serde_json::json!({"status": status, "reason": reason}));
    };
    if let Some(out) = &export_lean {
        let text = crate::export::to_lean_text(
            proof_program,
            &ck,
            &rep,
            &module,
            image,
            code,
            text,
            sizes,
        );
        if let Err(e) = std::fs::write(out, &text) {
            eprintln!("{out}: {e}");
            return ExitCode::from(3);
        }
        if prove
            && (!rep.ok()
                || !rep
                    .funcs
                    .iter()
                    .any(|f| f.kind == Some(crate::syntax::FnKind::Safe) && f.error.is_none()))
        {
            record_proof(
                "blocked",
                Some(
                    "proof requires an accepted safe function and a passing checker report".into(),
                ),
            );
            println!(
                "prove: blocked (requires an accepted safe function and a passing checker report)"
            );
        } else if prove {
            let partial_fns: Vec<&str> = crate::export::callee_first(proof_program, &rep)
                .into_iter()
                .filter(|n| ck.sigs.get(n).is_some_and(|g| g.partial))
                .map(|n| {
                    ck.sigs
                        .get_key_value(&n)
                        .map(|(k, _)| k.as_str())
                        .unwrap_or("")
                })
                .collect();
            let ext = image.and_then(|img| crate::export::externals(proof_program, &ck, &rep, img));
            if ext.is_none() {
                record_proof(
                    "blocked",
                    Some("a callee has no verified or declared linked contract".into()),
                );
                println!(
                    "prove: not attempted (a callee is neither checked here nor declared with a signature and an address)"
                );
            } else if !partial_fns.is_empty() {
                record_proof(
                    "blocked",
                    Some(format!(
                        "total-program theorem does not cover partial functions: {}",
                        partial_fns.join(", ")
                    )),
                );
                println!(
                    "prove: not attempted (partial functions {}: theorem D covers total programs; I19)",
                    partial_fns.join(", ")
                );
            } else {
                let dir = lean_dir
                    .clone()
                    .map(std::path::PathBuf::from)
                    .unwrap_or_else(crate::prove::default_lean_dir);
                let lean_dir = dir.as_path();
                // --certs: the kernel checks recorded certificates, one theorem per point
                let assumes = ext.clone().unwrap_or_default();
                // theorem D, or relative to the external callees' contracts (P9)
                let thm = if assumes.is_empty() {
                    "prog_meets"
                } else {
                    "prog_meets_rel"
                };
                let (proof_text, theorem) = if certs {
                    (
                        crate::prove::certify(lean_dir, &text, &module),
                        thm.to_string(),
                    )
                } else {
                    (Ok(text.clone()), format!("{module}.{thm}"))
                };
                let attempt = match &proof_text {
                    Ok(t) => crate::prove::run_lean(lean_dir, t, &theorem),
                    Err(e) => Err(e.clone()),
                };
                let proof_text = proof_text.unwrap_or_default();
                if certs && !proof_text.is_empty() {
                    // the module the proof is in, next to the export
                    if let Err(e) = std::fs::write(format!("{out}.certs.lean"), &proof_text) {
                        return input_error(format!("{out}.certs.lean: {e}"));
                    }
                }
                match attempt {
                    Ok(ax) if crate::prove::standard(&ax) => {
                        record_proof("proved", None);
                        println!("prove: {theorem} (axioms: {})", ax.join(", "));
                        let order = crate::export::callee_first(proof_program, &rep);
                        proof = Some(crate::ledger::Proof {
                            module: if certs {
                                format!("{out}.certs.lean")
                            } else {
                                out.clone()
                            },
                            theorem,
                            axioms: ax,
                            assumes,
                            functions: order
                                .iter()
                                .map(|n| (n.clone(), crate::export::callees_in(proof_program, n)))
                                .collect(),
                        });
                    }
                    Ok(ax) => {
                        let reason = format!("nonstandard axioms {}", ax.join(", "));
                        println!("prove: not proved: {reason}");
                        record_proof("failed", Some(reason));
                    }
                    Err(e) => {
                        println!("prove: not proved: {e}");
                        record_proof("failed", Some(e));
                    }
                }
            }
        }
    }
    if let Some(out) = ledger_out {
        let j = finish_ledger(
            ledger::to_json_proof(file, &prog, &ck, &rep, proof.as_ref()),
            target,
            rep.ok(),
            proof_attempt,
        );
        if let Err(e) = std::fs::write(&out, serde_json::to_string_pretty(&j).unwrap()) {
            eprintln!("{out}: {e}");
            return ExitCode::from(3);
        }
    }
    if let Some(out) = export_json {
        let j = crate::export::to_json_image(&prog, &ck, &rep, image);
        if let Err(e) = std::fs::write(&out, serde_json::to_string_pretty(&j).unwrap()) {
            eprintln!("{out}: {e}");
            return ExitCode::from(3);
        }
    }
    if rep.ok() && (!prove || proof.is_some()) {
        ExitCode::SUCCESS
    } else {
        ExitCode::from(1)
    }
}
