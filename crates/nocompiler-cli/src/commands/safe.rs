//! `nocompiler safe …`: memory safety of typed assembly.
//!
//! `safe check` runs the Rust checker only and never reports a proof; `safe prove` asks Lean for
//! the safety theorems and exits 0 only when every requested theorem was established.
//!
//! Both are front ends: the checker's own parser (`nocompiler-typed check|link`) and the
//! per-function prover (`nocompiler_rel::kernel`) still define what each option means. This
//! module only decides which of them a command line goes to, so the same option keeps one name
//! across the routes.

use std::process::ExitCode;

use clap::{Args, Parser, Subcommand};

use crate::exit;

#[derive(Subcommand)]
pub enum SafeCommand {
    /// Run the Rust checker on typed assembly (one file, or a group linked by direct calls).
    ///
    /// Reports `checker-accepted` or `checker-rejected`; never a proof. Use `safe prove` for a
    /// Lean theorem.
    Check(CheckArgs),
    /// Prove memory safety in Lean; exits 0 only when every requested theorem is established.
    ///
    /// With `--image LINKED.elf --export-lean OUT.lean` the theorems are about the linked
    /// machine code (all targets); without `--image`, each function of `FILE.s[:F1,F2]` is
    /// proved on its own (RV64).
    Prove(ProveArgs),
}

/// Options of the typed checker shared by `safe check` and `safe prove`.
#[derive(Args, Default)]
pub struct CheckerOptions {
    /// Instruction set: riscv64, aarch64 or thumb (default: from --image or the source).
    #[arg(long)]
    pub target: Option<String>,
    /// Loop handling: natural (loop invariants and measures) or interval.
    #[arg(long, value_name = "MODE")]
    pub loops: Option<String>,
    /// The linked executable the assembly must match.
    #[arg(long, value_name = "LINKED.elf")]
    pub image: Option<String>,
    /// Write the Lean definitions for the checked functions to this file.
    #[arg(long, value_name = "OUT.lean")]
    pub export_lean: Option<String>,
    /// Check recorded point certificates against the linked image (writes OUT.lean.certs.lean).
    #[arg(long)]
    pub certs: bool,
    /// The Lean project (default: the installed or source-tree lean/).
    #[arg(long, value_name = "DIR")]
    pub lean_dir: Option<String>,
    /// Also export the functions the checker rejected (definitions only), for hand-written
    /// region proofs (`proof export`, `l4 --region-proof`, which call `safe check` with it).
    #[arg(long, hide = true, requires = "export_lean")]
    pub export_rejected: bool,
}

/// Options that only the single-file checker has.
#[derive(Args, Default)]
pub struct SingleFileOptions {
    /// Write a JSON ledger: checker status, per-function evidence and assumptions.
    #[arg(long, value_name = "FILE")]
    pub ledger: Option<String>,
    /// Print the abstract state at each instruction.
    #[arg(long)]
    pub states: bool,
    /// The relocatable object the assembly must match.
    #[arg(long, value_name = "FILE.o")]
    pub object: Option<String>,
    /// Write the checker's facts as JSON to this file.
    #[arg(long, value_name = "FILE")]
    pub export_json: Option<String>,
}

#[derive(Args)]
pub struct CheckArgs {
    /// Typed assembly files (`.s`; Thumb-2 also `.lean` `Armv7em.Fn` modules). Several files are
    /// checked as one group, with direct calls resolved across them.
    #[arg(required = true, value_name = "FILE")]
    pub files: Vec<String>,
    #[command(flatten)]
    pub checker: CheckerOptions,
    #[command(flatten)]
    pub single: SingleFileOptions,
}

#[derive(Args)]
pub struct ProveArgs {
    /// Typed assembly files; without --image, `FILE.s[:F1,F2]` selects functions.
    #[arg(required = true, value_name = "FILE")]
    pub files: Vec<String>,
    #[command(flatten)]
    pub checker: CheckerOptions,
    #[command(flatten)]
    pub single: SingleFileOptions,
    /// Without --image: append one JSON line per function to this file.
    #[arg(long, value_name = "FILE")]
    pub out: Option<String>,
    /// Without --image: rebuild the ledger from an existing JSON Lines file (needs --ledger).
    #[arg(long, value_name = "FILE")]
    pub ledger_from: Option<String>,
    /// Without --image: memory limit per Lean job, e.g. 4G (KERNEL_MEM).
    #[arg(long)]
    pub mem: Option<String>,
    /// Without --image: time limit per Lean job in seconds (KERNEL_TIMEOUT).
    #[arg(long, value_name = "SECONDS")]
    pub timeout: Option<String>,
    /// Without --image: directory for Lean logs (KERNEL_LOGDIR).
    #[arg(long, value_name = "DIR")]
    pub log_dir: Option<String>,
}

/// One option and its value, when it has one.
fn opt(argv: &mut Vec<String>, name: &str, value: &Option<String>) {
    if let Some(v) = value {
        argv.push(format!("--{name}"));
        argv.push(v.clone());
    }
}

fn flag(argv: &mut Vec<String>, name: &str, on: bool) {
    if on {
        argv.push(format!("--{name}"));
    }
}

impl CheckerOptions {
    fn push(&self, argv: &mut Vec<String>) {
        opt(argv, "target", &self.target);
        opt(argv, "loops", &self.loops);
        opt(argv, "image", &self.image);
        opt(argv, "export-lean", &self.export_lean);
        flag(argv, "certs", self.certs);
        opt(argv, "lean-dir", &self.lean_dir);
        flag(argv, "export-rejected", self.export_rejected);
    }
}

impl SingleFileOptions {
    fn push(&self, argv: &mut Vec<String>) {
        opt(argv, "ledger", &self.ledger);
        flag(argv, "states", self.states);
        opt(argv, "object", &self.object);
        opt(argv, "export-json", &self.export_json);
    }

    /// The first option given, by name, for the error that says a group cannot take it.
    fn first(&self) -> Option<&'static str> {
        [
            ("--ledger", self.ledger.is_some()),
            ("--states", self.states),
            ("--object", self.object.is_some()),
            ("--export-json", self.export_json.is_some()),
        ]
        .into_iter()
        .find_map(|(n, on)| on.then_some(n))
    }
}

/// The checker's own command line for these files: `check FILE …` for one, `link FILE…` for
/// several.
pub fn checker_argv(
    files: &[String],
    checker: &CheckerOptions,
    single: &SingleFileOptions,
    prove: bool,
) -> Result<Vec<String>, String> {
    let mut argv = Vec::new();
    if let [file] = files {
        argv.push("check".into());
        argv.push(file.clone());
        single.push(&mut argv);
    } else {
        if let Some(name) = single.first() {
            return Err(format!("{name} applies to a single file, not a group"));
        }
        argv.push("link".into());
        argv.extend(files.iter().cloned());
    }
    checker.push(&mut argv);
    flag(&mut argv, "prove", prove);
    Ok(argv)
}

fn usage(command: &str, message: impl std::fmt::Display) -> ExitCode {
    eprintln!("nocompiler safe {command}: {message}");
    ExitCode::from(exit::USAGE)
}

impl CheckArgs {
    pub fn run(self) -> ExitCode {
        match checker_argv(&self.files, &self.checker, &self.single, false) {
            Ok(argv) => nocompiler_typed::cli::run_named("nocompiler safe", argv),
            Err(e) => usage("check", e),
        }
    }
}

/// The per-function prover's arguments, parsed by its own definition.
#[derive(Parser)]
#[command(name = "nocompiler safe prove", no_binary_name = true)]
struct KernelCli {
    #[command(flatten)]
    args: nocompiler_rel::kernel::Args,
}

impl ProveArgs {
    /// Which prover the options select, as that prover's command line.
    pub fn route(&self) -> Result<Route, String> {
        let linked = self.checker.image.is_some() || self.checker.export_lean.is_some();
        if linked {
            let kernel_only = [
                ("--out", self.out.is_some()),
                ("--ledger-from", self.ledger_from.is_some()),
                ("--mem", self.mem.is_some()),
                ("--timeout", self.timeout.is_some()),
                ("--log-dir", self.log_dir.is_some()),
            ];
            if let Some((name, _)) = kernel_only.iter().find(|(_, on)| *on) {
                return Err(format!(
                    "{name} applies to the per-function route (without --image)"
                ));
            }
            if self.checker.image.is_none() || self.checker.export_lean.is_none() {
                return Err("a linked proof needs both --image and --export-lean".into());
            }
            return checker_argv(&self.files, &self.checker, &self.single, true).map(Route::Linked);
        }
        let c = &self.checker;
        let linked_only = [
            ("--target", c.target.is_some()),
            ("--loops", c.loops.is_some()),
            ("--certs", c.certs),
            ("--lean-dir", c.lean_dir.is_some()),
            ("--states", self.single.states),
            ("--object", self.single.object.is_some()),
            ("--export-json", self.single.export_json.is_some()),
        ];
        if let Some((name, _)) = linked_only.iter().find(|(_, on)| *on) {
            return Err(format!(
                "{name} applies to a linked proof (--image LINKED.elf --export-lean OUT.lean)"
            ));
        }
        let mut argv = Vec::new();
        opt(&mut argv, "out", &self.out);
        opt(&mut argv, "ledger", &self.single.ledger);
        opt(&mut argv, "ledger-from", &self.ledger_from);
        opt(&mut argv, "mem", &self.mem);
        opt(&mut argv, "timeout", &self.timeout);
        opt(&mut argv, "log-dir", &self.log_dir);
        argv.push("--".into());
        argv.extend(self.files.iter().cloned());
        Ok(Route::PerFunction(argv))
    }

    pub fn run(self) -> ExitCode {
        match self.route() {
            Ok(Route::Linked(argv)) => nocompiler_typed::cli::run_named("nocompiler safe", argv),
            Ok(Route::PerFunction(argv)) => match KernelCli::try_parse_from(argv) {
                Ok(cli) => cli.args.run(),
                Err(e) => {
                    let _ = e.print();
                    ExitCode::from(e.exit_code() as u8)
                }
            },
            Err(e) => usage("prove", e),
        }
    }
}

/// The prover a `safe prove` command line goes to.
#[derive(Debug, PartialEq, Eq)]
pub enum Route {
    /// `nocompiler-typed check|link … --prove`: theorems about the linked image.
    Linked(Vec<String>),
    /// `nocompiler_rel::kernel`: one theorem per function of the source.
    PerFunction(Vec<String>),
}

impl SafeCommand {
    pub fn run(self) -> ExitCode {
        let (files, checker) = match &self {
            Self::Check(a) => (&a.files, &a.checker),
            Self::Prove(a) => (&a.files, &a.checker),
        };
        crate::commands::precheck::warn(files, checker.target.as_deref(), checker.image.as_deref());
        match self {
            Self::Check(args) => args.run(),
            Self::Prove(args) => args.run(),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn prove(args: &[&str]) -> Result<Route, String> {
        #[derive(Parser)]
        struct P {
            #[command(flatten)]
            a: ProveArgs,
        }
        P::try_parse_from(std::iter::once("p").chain(args.iter().copied()))
            .map_err(|e| e.to_string())?
            .a
            .route()
    }

    #[test]
    fn prove_with_an_image_goes_to_the_linked_checker() {
        assert_eq!(
            prove(&["a.s", "--image", "a.elf", "--export-lean", "A.lean"]),
            Ok(Route::Linked(
                [
                    "check",
                    "a.s",
                    "--image",
                    "a.elf",
                    "--export-lean",
                    "A.lean",
                    "--prove"
                ]
                .map(String::from)
                .to_vec()
            ))
        );
        assert_eq!(
            prove(&["a.s", "b.s", "--image", "x.elf", "--export-lean", "X.lean"]),
            Ok(Route::Linked(
                [
                    "link",
                    "a.s",
                    "b.s",
                    "--image",
                    "x.elf",
                    "--export-lean",
                    "X.lean",
                    "--prove"
                ]
                .map(String::from)
                .to_vec()
            ))
        );
    }

    #[test]
    fn prove_without_an_image_goes_per_function() {
        assert_eq!(
            prove(&["a.s:f,g", "--mem", "4G"]),
            Ok(Route::PerFunction(
                ["--mem", "4G", "--", "a.s:f,g"].map(String::from).to_vec()
            ))
        );
    }

    #[test]
    fn options_of_the_other_route_are_refused() {
        assert!(
            prove(&[
                "a.s",
                "--image",
                "a.elf",
                "--export-lean",
                "A.lean",
                "--mem",
                "4G"
            ])
            .is_err()
        );
        assert!(prove(&["a.s", "--image", "a.elf"]).is_err());
        assert!(prove(&["a.s", "--certs"]).is_err());
        assert!(
            checker_argv(
                &["a.s".into(), "b.s".into()],
                &CheckerOptions::default(),
                &SingleFileOptions {
                    ledger: Some("l.json".into()),
                    ..Default::default()
                },
                false
            )
            .is_err()
        );
    }
}
