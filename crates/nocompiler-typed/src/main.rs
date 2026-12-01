//! `nocompiler-typed check FILE.s [--ledger OUT.json] [--states] [--image LINKED.elf] …`
//!
//! Checks every safe function of a typed assembly file. Exit status 0 when all pass, 1 when
//! one is rejected, 2 on a usage or parse error. The same command line is `nocompiler safe`.

fn main() -> std::process::ExitCode {
    nocompiler_typed::cli::run(std::env::args().skip(1).collect())
}
