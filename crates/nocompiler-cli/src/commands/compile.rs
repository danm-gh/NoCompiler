//! `nocompiler compile …`: the source frontend.

/// `compile ARGS`: the source frontend (`nocompiler-frontend`), which defines the command line.
pub fn compile(args: &[std::ffi::OsString]) -> u8 {
    nocompiler_frontend::compile(args.to_vec())
}
