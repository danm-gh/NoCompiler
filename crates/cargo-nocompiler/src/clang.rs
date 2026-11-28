use crate::{Result, build, llvm};
use std::{
    fs,
    path::{Path, PathBuf},
    process::Command,
};

pub const TARGET: &str = "riscv64-unknown-none-elf";

#[derive(clap::Args)]
pub struct ClangArgs {
    /// C or C++ translation unit. Clang selects the language by file extension.
    #[arg(long)]
    pub source: PathBuf,
    #[arg(long, default_value = "clang")]
    compiler: PathBuf,
    /// Add a header search directory.
    #[arg(short = 'I', value_name = "DIR")]
    include: Vec<PathBuf>,
    /// Define a preprocessor macro.
    #[arg(short = 'D', value_name = "MACRO")]
    define: Vec<String>,
}

pub fn compile(args: &ClangArgs, debug: bool, dir: &Path) -> Result<build::Build> {
    let (_, sysroot, llvm_bin) = build::toolchain()?;
    let version = build::output(Command::new(&args.compiler).arg("--version"))?;
    let ir = dir.join("clang.ll");
    let mut clang = Command::new(&args.compiler);
    clang.args([
        "-target",
        TARGET,
        "-march=rv64ima",
        "-mabi=lp64",
        "-mno-relax",
        "-ffreestanding",
        "-fno-pic",
        "-O2",
        "-S",
        "-emit-llvm",
        "-fno-discard-value-names",
    ]);
    if debug {
        clang.arg("-g");
    }
    for path in &args.include {
        clang.arg("-I").arg(path);
    }
    for definition in &args.define {
        clang.arg("-D").arg(definition);
    }
    build::output(clang.arg("-o").arg(&ir).arg("--").arg(&args.source))?;

    let assembly = dir.join("clang.s");
    let object = dir.join("clang.o");
    // Use the same backend and options as post-allocation hint capture.
    // The checker compares the selected assembly against the linked ELF.
    for (kind, path) in [("asm", &assembly), ("obj", &object)] {
        build::output(
            Command::new(llvm_bin.join("llc"))
                .args(["-O3", "--asm-verbose=false"])
                .arg(format!("--filetype={kind}"))
                .arg("-o")
                .arg(path)
                .arg(&ir),
        )?;
    }
    let image = dir.join("verified.elf");
    build::output(
        Command::new(llvm_bin.join("rust-lld"))
            .args(["-flavor", "gnu", "--no-relax", "-e", "0", "-o"])
            .arg(&image)
            .arg(object),
    )?;
    Ok(build::Build {
        assembly: fs::read_to_string(assembly)?,
        symbols: build::symbols(&llvm_bin, &image)?,
        llvm_hints: llvm::capture(&sysroot, &llvm_bin, &ir, dir)?,
        image,
        version: version.lines().next().unwrap_or_default().into(),
    })
}
