//! The `nocompiler-rel` binary; the same command line is `nocompiler equiv` (see `cli.rs`).

fn main() -> std::process::ExitCode {
    nocompiler_rel::cli::run(std::env::args().skip(1).collect())
}
