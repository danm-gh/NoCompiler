//! Every function of the AArch64 corpus that the Rust checker accepts is accepted by the Lean
//! checker too, on the assembled and linked code: `check --image --export-lean --prove`, which
//! kernel-checks `A64.Fn.check` and derives `A64.Meets` with the standard axioms only.
//!
//! Needs clang, ld.lld and lake (with the Lean project built); prints SKIPPED without them.

mod oracle;

use std::path::{Path, PathBuf};
use std::process::Command;

fn have(tool: &str) -> bool {
    Command::new(tool)
        .arg("--version")
        .output()
        .is_ok_and(|o| o.status.success())
}

#[test]
fn a64_corpus_proves() {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..");
    let lean = root.join("lean");
    if !have("clang") || !have("ld.lld") || !have("lake") || !lean.join(".lake/build").exists() {
        oracle::skipped("needs clang, ld.lld, lake and a built lean/ project");
        return;
    }
    let bin = PathBuf::from(env!("CARGO_BIN_EXE_nocompiler-typed"));
    let dir = root.join("tests/typed/corpus/a64");
    let tmp = tempfile::tempdir().unwrap();
    let mut failures = Vec::new();
    let mut proved = 0;
    let mut files: Vec<PathBuf> = std::fs::read_dir(&dir)
        .unwrap()
        .map(|e| e.unwrap().path())
        .filter(|p| p.extension().is_some_and(|x| x == "s"))
        .collect();
    files.sort();
    for f in files {
        let src = std::fs::read_to_string(&f).unwrap();
        if !src
            .lines()
            .any(|l| l.starts_with("#! expect") && l.ends_with(": accept"))
        {
            continue;
        }
        let stem = f.file_stem().unwrap().to_string_lossy().to_string();
        let obj = tmp.path().join(format!("{stem}.o"));
        let elf = tmp.path().join(format!("{stem}.elf"));
        let ok = |c: &mut Command| c.output().is_ok_and(|o| o.status.success());
        // a `#: extern fn` callee (e.g. o2_crc32's get_crc_table) is not in the file: link a
        // one-instruction stub so the callee is present in the image with a known size
        let externs: Vec<&str> = src
            .lines()
            .filter_map(|l| l.strip_prefix("#: extern fn "))
            .filter_map(|l| l.split_whitespace().next())
            // one the file defines itself (pos_tail_panic's panic stub) needs no stub
            .filter(|e| !src.lines().any(|l| l.trim() == format!("{e}:")))
            .collect();
        let mut objs = vec![obj.clone()];
        if !externs.is_empty() {
            let stub = tmp.path().join(format!("{stem}_stubs.s"));
            let stub_obj = tmp.path().join(format!("{stem}_stubs.o"));
            let text: String = externs
                .iter()
                .map(|e| {
                    format!(
                        "\t.text\n\t.globl {e}\n\t.p2align 2\n\t.type {e},@function\n{e}:\n\tret\n\t.size {e}, .-{e}\n"
                    )
                })
                .collect();
            std::fs::write(&stub, text).unwrap();
            if !ok(Command::new("clang")
                .args(["--target=aarch64-unknown-elf", "-c"])
                .arg(&stub)
                .arg("-o")
                .arg(&stub_obj))
            {
                failures.push(format!("{stem}: assembling extern stubs failed"));
                continue;
            }
            objs.push(stub_obj);
        }
        if !ok(Command::new("clang")
            .args([
                "--target=aarch64-unknown-elf",
                "-march=armv8.2-a+dotprod",
                "-c",
            ])
            .arg(&f)
            .arg("-o")
            .arg(&obj))
            || !ok(Command::new("ld.lld")
                .args([
                    "--entry=0",
                    "--no-relax",
                    "--unresolved-symbols=ignore-all",
                    "-o",
                ])
                .arg(&elf)
                .args(&objs))
        {
            failures.push(format!("{stem}: assemble or link failed"));
            continue;
        }
        // `#! prove certs`: a function whose kernel search alone needs more than a few GB
        // (-O0 code with many facts) is proved by the certificate path
        let certs = src.lines().any(|l| l.trim() == "#! prove certs");
        let mut cmd = Command::new(&bin);
        cmd.arg("check")
            .arg(&f)
            .arg("--image")
            .arg(&elf)
            .arg("--export-lean")
            .arg(tmp.path().join(format!("{stem}.lean")))
            .arg("--prove");
        if certs {
            cmd.arg("--certs");
        }
        let out = cmd.arg("--lean-dir").arg(&lean).output().unwrap();
        let text = String::from_utf8_lossy(&out.stdout);
        let n = text
            .lines()
            .filter(|l| {
                l.starts_with("prove: NoCompiler.A64") || (certs && l.starts_with("prove: meets_"))
            })
            .count();
        if !out.status.success() || n == 0 {
            failures.push(format!("{stem}: {}", text.trim()));
        }
        proved += n;
    }
    let _ = Path::new("");
    assert!(failures.is_empty(), "not proved:\n{}", failures.join("\n"));
    assert!(proved > 0, "nothing proved");
    println!("{proved} AArch64 corpus functions proved");
}

/// `--certs`: the certificates are recorded by compiled evaluation and the kernel only checks
/// them, one theorem per point; the result is the same `A64.Meets` with the standard axioms.
/// Run on corpus files with loops, branches, indexed loads and an extended 32-bit index.
#[test]
fn a64_corpus_certs() {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..");
    let lean = root.join("lean");
    if !have("clang") || !have("ld.lld") || !have("lake") || !lean.join(".lake/build").exists() {
        oracle::skipped("needs clang, ld.lld, lake and a built lean/ project");
        return;
    }
    let bin = PathBuf::from(env!("CARGO_BIN_EXE_nocompiler-typed"));
    let tmp = tempfile::tempdir().unwrap();
    let mut failures = Vec::new();
    for stem in [
        "o1_dot",
        "o1_idx",
        "o1_maxv",
        "o1_clamp_idx",
        "o1_static_tab",
    ] {
        let f = root.join(format!("tests/typed/corpus/a64/{stem}.s"));
        let obj = tmp.path().join(format!("{stem}.o"));
        let elf = tmp.path().join(format!("{stem}.elf"));
        let ok = |c: &mut Command| c.output().is_ok_and(|o| o.status.success());
        assert!(ok(Command::new("clang")
            .args([
                "--target=aarch64-unknown-elf",
                "-march=armv8.2-a+dotprod",
                "-c"
            ])
            .arg(&f)
            .arg("-o")
            .arg(&obj)));
        assert!(ok(Command::new("ld.lld")
            .args([
                "--entry=0",
                "--no-relax",
                "--unresolved-symbols=ignore-all",
                "-o"
            ])
            .arg(&elf)
            .arg(&obj)));
        let rec = tmp.path().join(format!("{stem}.lean"));
        let out = Command::new(&bin)
            .arg("check")
            .arg(&f)
            .arg("--image")
            .arg(&elf)
            .arg("--export-lean")
            .arg(&rec)
            .args(["--prove", "--certs", "--lean-dir"])
            .arg(&lean)
            .output()
            .unwrap();
        let text = String::from_utf8_lossy(&out.stdout);
        let module =
            std::fs::read_to_string(format!("{}.certs.lean", rec.display())).unwrap_or_default();
        // per-point theorems over recorded tables, not the search
        let per_point = module.contains("theorem chk_") && module.contains(": CertMode := .table");
        if !out.status.success() || !text.contains("prove: meets_") || !per_point {
            failures.push(format!("{stem}: {}", text.trim()));
        }
    }
    assert!(
        failures.is_empty(),
        "--certs not proved:\n{}",
        failures.join("\n")
    );
}

/// `--object` on clang's own output (with `.size`): the object agrees; with an instruction
/// added to the source after assembling, the counts differ and the check fails.
#[test]
fn a64_object_compare() {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..");
    if !have("clang") {
        oracle::skipped("needs clang");
        return;
    }
    let bin = PathBuf::from(env!("CARGO_BIN_EXE_nocompiler-typed"));
    let src = root.join("examples/typed/a64/set.s");
    let tmp = tempfile::tempdir().unwrap();
    let obj = tmp.path().join("set.o");
    let ok = Command::new("clang")
        .args([
            "--target=aarch64-unknown-elf",
            "-march=armv8.2-a+dotprod",
            "-c",
        ])
        .arg(&src)
        .arg("-o")
        .arg(&obj)
        .status()
        .unwrap();
    assert!(ok.success());
    let run = |s: &Path| {
        Command::new(&bin)
            .args(["check"])
            .arg(s)
            .arg("--object")
            .arg(&obj)
            .output()
            .unwrap()
    };
    let good = run(&src);
    assert!(
        good.status.success(),
        "{}",
        String::from_utf8_lossy(&good.stdout)
    );
    let text = std::fs::read_to_string(&src).unwrap();
    let bad = tmp.path().join("bad.s");
    std::fs::write(&bad, text.replacen("\tret\n", "\tnop\n\tret\n", 2)).unwrap();
    let out = run(&bad);
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(
        !out.status.success() && stdout.contains("bytes in the object"),
        "{stdout}"
    );
}

/// Generated programs (audit addendum 3a): random straight-line code over the value rules
/// (add/sub at both widths, shifts, bitfields, masks, constants, multiply, compares with a
/// conditional branch, tbz), ending in a masked byte load. The Rust checker must accept each
/// one, and the Lean checker must accept the Rust record on the linked code: a Rust rule more
/// precise than Lean's, or a different fresh-variable numbering, makes Lean reject it.
#[test]
fn a64_generated_agree() {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..");
    let lean = root.join("lean");
    if !have("clang") || !have("ld.lld") || !have("lake") || !lean.join(".lake/build").exists() {
        oracle::skipped("needs clang, ld.lld, lake and a built lean/ project");
        return;
    }
    let bin = PathBuf::from(env!("CARGO_BIN_EXE_nocompiler-typed"));
    let tmp = tempfile::tempdir().unwrap();
    let mut seed: u64 = 0x9e37_79b9_7f4a_7c15;
    let mut next = move |n: u64| {
        seed = seed
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        (seed >> 33) % n
    };
    let mut failures = Vec::new();
    let mut accepted = 0;
    for p in 0..24 {
        let mut body = Vec::new();
        for _ in 0..8 {
            let d = 8 + next(5);
            let s = [1, 2, 8, 9, 10, 11, 12][next(7) as usize];
            let t = [1, 2, 8, 9, 10][next(5) as usize];
            let k = 1 + next(62);
            let l = next(32);
            let w = 1 + next(32);
            body.push(match next(16) {
                0 => format!("add x{d}, x{s}, #{}", next(4096)),
                1 => format!("sub x{d}, x{s}, x{t}, lsl #{}", next(8)),
                2 => format!("add w{d}, w{s}, w{t}"),
                3 => format!("sub w{d}, w{s}, #{}", next(4096)),
                4 => format!("lsl x{d}, x{s}, #{k}"),
                5 => format!("lsr x{d}, x{s}, #{k}"),
                6 => format!("asr x{d}, x{s}, #{k}"),
                7 => format!("lsr w{d}, w{s}, #{}", next(32)),
                8 => format!("ubfx x{d}, x{s}, #{l}, #{w}"),
                9 => format!("ubfiz x{d}, x{s}, #{l}, #{w}"),
                10 => format!("and x{d}, x{s}, #0xfffffffffffffff0"),
                11 => format!("mov x{d}, #{}", next(65536)),
                12 => format!("mul x{d}, x{s}, x{t}"),
                13 => format!("cmp x{s}, #{}\n\tb.hs .Lend", next(4096)),
                14 => format!("tbz x{s}, #{}, .Lend", next(64)),
                _ => format!("uxtb w{d}, w{s}"),
            });
        }
        let s = [1, 2, 8, 9, 10, 11, 12][next(7) as usize];
        let src = format!(
            "#: fn g [ρ, a, b]\n#:   in     x0: int(ρ), x1: int(a), x2: int(b)\n#:   borrow ρ ↦ bytes[256] ro\n#:   out    x0: int\n#:   stack  0\n\t.text\ng:\n\tmov x8, x1\n\tmov x9, x2\n\tmov x10, #5\n\tmov x11, x1\n\tmov x12, x2\n\t{}\n\tand x9, x{s}, #0xff\n\tldrb w0, [x0, x9]\n\tret\n.Lend:\n\tmov x0, xzr\n\tret\n",
            body.join("\n\t")
        );
        let f = tmp.path().join(format!("g{p}.s"));
        std::fs::write(&f, &src).unwrap();
        let obj = tmp.path().join(format!("g{p}.o"));
        let elf = tmp.path().join(format!("g{p}.elf"));
        let ok = |c: &mut Command| c.output().is_ok_and(|o| o.status.success());
        assert!(ok(Command::new("clang")
            .args([
                "--target=aarch64-unknown-elf",
                "-march=armv8.2-a+dotprod",
                "-c"
            ])
            .arg(&f)
            .arg("-o")
            .arg(&obj)));
        assert!(ok(Command::new("ld.lld")
            .args([
                "--entry=0",
                "--no-relax",
                "--unresolved-symbols=ignore-all",
                "-o"
            ])
            .arg(&elf)
            .arg(&obj)));
        let out = Command::new(&bin)
            .arg("check")
            .arg(&f)
            .arg("--image")
            .arg(&elf)
            .arg("--export-lean")
            .arg(tmp.path().join(format!("g{p}.lean")))
            .arg("--prove")
            .arg("--lean-dir")
            .arg(&lean)
            .output()
            .unwrap();
        let text = String::from_utf8_lossy(&out.stdout);
        // a Rust rejection (an unknown value reaches the load) is no disagreement
        if text.contains("REJECTED") {
            continue;
        }
        accepted += 1;
        if !out.status.success() || !text.contains("prove: NoCompiler.A64") {
            failures.push(format!("program {p}:\n{src}\n{}", text.trim()));
        }
    }
    assert!(
        failures.is_empty(),
        "disagreements:\n{}",
        failures.join("\n")
    );
    assert!(
        accepted >= 12,
        "only {accepted} of 24 generated programs accepted"
    );
}
