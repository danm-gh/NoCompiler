//! The `nocompiler` command line. Verification: `safe` (memory safety of typed RISC-V
//! assembly, crates/nocompiler-typed), `equiv` (equivalence of two functions,
//! crates/nocompiler-rel), `verify` (both, proved in Lean 4) and `compile` (C, C++ or Rust source in,
//! crates/nocompiler-frontend). And the binary analysis
//! toolkit: `info`, `funcs`, `disasm`, `decompile`, `diff`, `xrefs`, `repl`, ...
//!
//! A thin client: it parses arguments, calls the libraries, and prints. Every
//! toolkit command takes `--json`, and the JSON is the same facts the text
//! shows.

// One unsafe block, in `map_file`: memory-mapping a file is inherently
// unsafe because another process can truncate it underneath us. Denied rather
// than forbidden so that one audited call can opt in with a written reason.
#![deny(unsafe_code)]

mod addr;
mod annotate;
mod batch;
mod budget;
mod commands;
mod image_proof;
mod json;
mod out;
mod patch;
mod print;
mod progress;
mod projects;
mod repl;
mod shell;
mod skeleton;
mod work;

use std::process::ExitCode;

use clap::{Parser, Subcommand};

pub use commands::analyze::{
    AnalysisCommand, Annotation, Common, PatchCommand, ProjectCommand, SigCommand, dispatch, run,
    whoami,
};
pub use commands::compile::compile;
pub use commands::safe::SafeCommand;

/// Exit codes, so a script can branch on the outcome.
pub(crate) mod exit {
    /// Everything worked.
    pub const OK: u8 = 0;
    /// The command ran but found nothing matching.
    pub const NOT_FOUND: u8 = 1;
    /// The arguments did not make sense. clap exits with this itself; the
    /// constant is here so the documented set is complete.
    pub const USAGE: u8 = 2;
    /// The file could not be read or parsed.
    pub const BAD_INPUT: u8 = 3;
}

#[derive(Parser)]
#[command(
    name = "nocompiler",
    version,
    about = "Check and prove memory safety and equivalence of machine code, and analyze binaries",
    long_about = "Verification commands share three verbs: `check` runs the fast Rust checkers and \
                  never claims a proof, `infer` searches for certificates, and `prove` asks Lean \
                  for the theorem and exits 0 only when it is established.\n\n\
                  `safe` is memory safety of typed RV64, AArch64 and Thumb-2 assembly; `equiv` \
                  is equivalence or refinement of an original and a candidate at every scope: \
                  two functions, functions replaced inside a linked ELF (`--function`), two \
                  programs, launch to exit (`--scope deployment`), reporting the scope reached \
                  and the remaining assumptions; `proof` exports, checks and inspects Lean \
                  proofs; `typed` ties typed-assembly text to compiled objects \
                  (docs/reference/cli.md). \
                  Proofs use `native_decide`/`bv_decide` by default (they trust the Lean \
                  compiler; the extra axioms are reported); `--kernel-only`, anywhere on the \
                  command line, is the high-assurance mode: kernel checking, the standard axioms \
                  only (docs/trust.md). \
                  `compile` builds C, C++ or Rust source for RV64 and type-checks it.\n\n\
                  Use `analyze` to load a binary, recover functions, \
                  disassemble, decompile and diff, and report what was found and why. \
                  Nothing the toolkit computes is an input to a proof.\n\n\
                  Use COMMAND --help for command options."
)]
pub struct Cli {
    #[command(subcommand)]
    pub(crate) command: Command,
}

#[derive(Subcommand)]
pub enum Command {
    /// Memory safety of typed assembly: `check` (Rust checker), `prove` (Lean).
    Safe {
        #[command(subcommand)]
        command: SafeCommand,
    },
    /// Equivalence or refinement at every scope: `check`, `infer`, `prove`, `export`.
    Equiv {
        #[command(subcommand)]
        command: commands::equiv::EquivCommand,
    },
    /// Write Lean definitions of a program's region (and a candidate) with their binding to
    /// the ELF bytes, for use from Lean: `export ELF:FUNC [CAND.s] -o OUT.lean`.
    Export(commands::proof::ExportFileArgs),
    /// Lean proofs on their own: `export`, `check`, `inspect`.
    Proof {
        #[command(subcommand)]
        command: commands::proof::ProofCommand,
    },
    /// Tie typed-assembly text to compiled code: `skeleton`, `annotate`, `verify-text`.
    Typed {
        #[command(subcommand)]
        command: commands::typed::TypedCommand,
    },
    /// Build and type-check C, C++ or Rust for RV64.
    #[command(disable_help_flag = true)]
    Compile {
        #[arg(trailing_var_arg = true, allow_hyphen_values = true, num_args = 0..)]
        args: Vec<std::ffi::OsString>,
    },
    /// Inspect, disassemble, decompile, and compare binaries.
    Analyze {
        #[command(subcommand)]
        command: AnalysisCommand,
    },
    /// Write a completion script for a shell.
    ///
    /// Generated from the command tree, so it cannot describe a command that
    /// does not exist.
    Completions {
        /// Which shell.
        shell: shell::Shell,
    },
    /// Write the manual page, in roff.
    Manpage,
}

impl Command {
    /// Colour and paging for this command, or `None` when its output is meant
    /// for a program rather than for a person.
    fn terminal_options(&self) -> Option<(out::When, bool)> {
        match self {
            // Both writers are redirected into a file the first time and
            // never read on screen.
            Command::Completions { .. }
            | Command::Manpage
            | Command::Safe { .. }
            | Command::Compile { .. }
            | Command::Equiv { .. }
            | Command::Proof { .. }
            | Command::Export(_)
            | Command::Typed { .. } => None,
            Command::Analyze {
                command: AnalysisCommand::Project { .. },
            } => Some((out::When::Auto, false)),
            Command::Analyze { command } => {
                let c = command.common()?;
                (!c.json && !matches!(command, AnalysisCommand::Batch { .. }))
                    .then_some((c.color, !c.no_pager))
            }
        }
    }

    pub(crate) fn analysis(&self) -> Option<&AnalysisCommand> {
        match self {
            Self::Analyze { command } => Some(command),
            _ => None,
        }
    }
}

pub(crate) fn parse_u64(s: &str) -> Result<u64, String> {
    addr::parse_number(s).ok_or_else(|| format!("{s:?} is not a number"))
}

fn main() -> ExitCode {
    // `--kernel-only` anywhere: the high-assurance proof mode for this run and every tool it
    // starts (docs/trust.md "Proof modes")
    let args = nocompiler_proof::axioms::take_kernel_only_flag(std::env::args_os().collect());
    let cli = Cli::parse_from(commands::aliases::normalize(args));
    match cli.command {
        Command::Safe { command } => return command.run(),
        Command::Equiv { command } => return command.run(),
        Command::Proof { command } => return command.run(),
        Command::Export(args) => return args.run(),
        Command::Typed { command } => return command.run(),
        Command::Compile { args } => return ExitCode::from(compile(&args)),
        _ => {}
    }
    let mut w = out::Out::new();
    // JSON is for a program, so it is never coloured and never paged whatever
    // the terminal is.
    if let Some(c) = cli.command.terminal_options() {
        w.attach_terminal(c.0, c.1);
    }
    let result = run(&cli, &mut w);
    // A reader that went away is the normal end of `... | head`, not a failure.
    let piped_out = !w.finish();
    match result {
        Ok(code) => ExitCode::from(if piped_out { exit::OK } else { code }),
        Err(e) => {
            eprintln!("nocompiler: {e}");
            ExitCode::from(exit::BAD_INPUT)
        }
    }
}

/// Map the file read-only, so opening a 500 MB binary does not copy it.
///
/// The obligation is that nothing truncates the file while the mapping lives.
/// Nothing here writes to it, and the mapping is dropped when the command
/// ends; a truncation racing the read is a corrupted read, which the loaders
/// already treat as ordinary hostile input.
#[allow(unsafe_code)]
pub(crate) fn map_file(file: &std::fs::File) -> std::io::Result<memmap2::Mmap> {
    unsafe { memmap2::Mmap::map(file) }
}

#[cfg(test)]
mod tests {
    use clap::CommandFactory;

    use super::*;

    /// Every subcommand's parser is well formed.
    ///
    /// `clap` builds the parser at run time, so a definition that contradicts
    /// itself is not a compile error: it is a panic the first time someone
    /// runs the subcommand that contains it. `emulate` had one for its whole
    /// life -- a global `--budget` counting seconds and a subcommand
    /// `--budget` counting IR operations, two types under one name -- and
    /// `nocompiler analyze emulate` could not be run at all. Nothing noticed, because
    /// nothing ever built the parser outside of running the program.
    ///
    /// `debug_assert` is clap's own consistency check, and it is the same one
    /// that panics at parse time. Running it here turns "the first user to try
    /// this subcommand" into "the test run".
    #[test]
    fn the_command_tree_is_consistent() {
        Cli::command().debug_assert();
    }

    /// No subcommand names an option the global set already owns.
    ///
    /// The check above catches a redefinition with a different type, which is
    /// the panic that happened. It does not catch one with the *same* type:
    /// that parses, and quietly gives the subcommand's copy, so the same flag
    /// before and after the subcommand would mean two things with no error
    /// anywhere. A name is either global or it is not.
    #[test]
    fn no_subcommand_shadows_a_global_option() {
        let cli = Cli::command();
        let analyze = cli.find_subcommand("analyze").unwrap();
        // The global options live on `Common`, which is flattened into every
        // subcommand rather than declared on the root, so that is where they
        // are visible.
        let globals: std::collections::BTreeSet<String> = analyze
            .get_subcommands()
            .flat_map(|s| s.get_arguments())
            .filter(|a| a.is_global_set())
            .map(|a| a.get_id().to_string())
            .collect();
        assert!(!globals.is_empty(), "no global options were found at all");

        let mut clashes = Vec::new();
        for sub in analyze.get_subcommands() {
            for arg in sub.get_arguments() {
                let id = arg.get_id().to_string();
                if !arg.is_global_set() && globals.contains(&id) {
                    clashes.push(format!("{} --{id}", sub.get_name()));
                }
            }
        }
        assert!(
            clashes.is_empty(),
            "these subcommands redefine a global option: {}",
            clashes.join(", ")
        );
    }
}
