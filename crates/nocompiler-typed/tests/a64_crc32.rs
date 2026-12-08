//! The AArch64 CRC32 instructions (`CRC32{B,H,W,X}`, `CRC32C{B,H,W,X}`, FEAT_CRC32) in
//! nocompiler's profile (`A64.access` gives them no memory access, `dpDest` havocs `Rd`) against
//! QEMU:
//!
//! * semantics: QEMU user mode (`qemu-aarch64-static -cpu max` and `-cpu cortex-a76`) runs a
//!   static program that loads x0 to x30 from a table, executes one CRC32 instruction, and writes
//!   x0 to x30 back. The same word, at a code address, is one step of `A64.Step` in `a64exec`
//!   (decode, `InstrOk`, upstream's `evalCrc32`); the 31 registers must agree, case by case.
//!   Every variant: both polynomials, the four data sizes, random register numbers with 31
//!   (`wzr`/`xzr`) and aliased operands forced, and register values that are random, 0, all
//!   ones or `0xffff_ffff` in the low word with random high bits (the accumulator is the low
//!   word of `Rn`, the data the low 8/16/32/64 bits of `Rm`).
//! * the test has teeth: the driver's `crcmut` mutants (the other polynomial; the next wider data
//!   size) must disagree with QEMU.
//!
//! Needs clang, ld.lld, llvm-mc, qemu-aarch64(-static) and lake; prints SKIPPED without them (fails instead with
//! NOCOMPILER_REQUIRE_ORACLES=1).

mod oracle;

use std::io::{BufRead, BufReader, Write};
use std::path::{Path, PathBuf};
use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};

/// QEMU user mode for AArch64 (see `oracle::qemu_aarch64`), looked up once.
fn qemu() -> Option<&'static str> {
    static Q: std::sync::OnceLock<Option<String>> = std::sync::OnceLock::new();
    Q.get_or_init(oracle::qemu_aarch64).as_deref()
}
/// Where the word under test sits in `a64exec`'s image.
const BASE: u64 = 0x40_0000;

fn have(tool: &str) -> bool {
    Command::new(tool)
        .arg("--version")
        .output()
        .is_ok_and(|o| o.status.success())
}

fn root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..")
}

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
    fn below(&mut self, n: u64) -> u64 {
        self.next() % n.max(1)
    }
}

/// `lean/.lake/build/bin/a64exec`, built; `None` without the tools. Built once per test
/// binary: the tests run in parallel, and two `lake build`s of one workspace at once fail.
fn setup() -> Option<PathBuf> {
    static BIN: std::sync::OnceLock<Option<PathBuf>> = std::sync::OnceLock::new();
    BIN.get_or_init(build_a64exec).clone()
}

fn build_a64exec() -> Option<PathBuf> {
    let lean = root().join("lean");
    for t in ["clang", "ld.lld", "llvm-mc", "lake"] {
        if !have(t) {
            return None;
        }
    }
    if qemu().is_none() || !lean.join(".lake/build").exists() {
        return None;
    }
    let built = Command::new("lake")
        .args(["build", "a64exec"])
        .current_dir(&lean)
        .output()
        .expect("lake runs");
    assert!(
        built.status.success(),
        "lake build a64exec failed:\n{}\n{}",
        String::from_utf8_lossy(&built.stdout),
        String::from_utf8_lossy(&built.stderr)
    );
    Some(lean.join(".lake/build/bin/a64exec"))
}

struct Driver {
    child: Child,
    stdin: ChildStdin,
    out: BufReader<ChildStdout>,
}

impl Driver {
    fn start(bin: &Path) -> Driver {
        let mut child = Command::new(bin)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .expect("a64exec");
        let stdin = child.stdin.take().unwrap();
        let out = BufReader::new(child.stdout.take().unwrap());
        Driver { child, stdin, out }
    }
    fn send(&mut self, l: &str) {
        writeln!(self.stdin, "{l}").unwrap();
    }
    fn ask(&mut self, l: &str) -> String {
        self.send(l);
        self.stdin.flush().unwrap();
        let mut s = String::new();
        self.out.read_line(&mut s).unwrap();
        assert!(
            !s.starts_with("error") && !s.is_empty(),
            "a64exec: {s} (after {l})"
        );
        s.trim().to_string()
    }
    fn quit(mut self) {
        let _ = writeln!(self.stdin, "quit");
        let _ = self.stdin.flush();
        let _ = self.child.wait();
    }
}

/// The text of each variant: polynomial × size × registers.
fn variants(rng: &mut Rng, per_form: usize) -> Vec<String> {
    let mut v = Vec::new();
    for c in ["", "c"] {
        for sz in ["b", "h", "w", "x"] {
            for k in 0..per_form {
                let r = |rng: &mut Rng| rng.below(32) as u8;
                let (rd, rn, rm) = match k {
                    0 => (31, r(rng), r(rng)),
                    1 => (r(rng), 31, r(rng)),
                    2 => (r(rng), r(rng), 31),
                    3 => {
                        let x = r(rng) % 31;
                        (x, x, x)
                    }
                    4 => {
                        let x = r(rng) % 31;
                        (x, x, r(rng))
                    }
                    _ => (r(rng), r(rng), r(rng)),
                };
                let w = |n: u8| {
                    if n == 31 {
                        "wzr".into()
                    } else {
                        format!("w{n}")
                    }
                };
                let m = if sz == "x" {
                    if rm == 31 {
                        "xzr".into()
                    } else {
                        format!("x{rm}")
                    }
                } else {
                    w(rm)
                };
                v.push(format!("crc32{c}{sz} {}, {}, {m}", w(rd), w(rn)));
            }
        }
    }
    v
}

/// `llvm-mc`'s encoding of each line.
fn assemble(lines: &[String]) -> Vec<u32> {
    let mut child = Command::new("llvm-mc")
        .args(["--triple=aarch64", "-show-encoding", "-mattr=+crc"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("llvm-mc");
    {
        let mut i = child.stdin.take().unwrap();
        for l in lines {
            writeln!(i, "{l}").unwrap();
        }
    }
    let out = child.wait_with_output().unwrap();
    assert!(
        out.stderr.is_empty(),
        "llvm-mc: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let words: Vec<u32> = String::from_utf8_lossy(&out.stdout)
        .lines()
        .filter_map(|l| {
            let e = l.split("encoding: [").nth(1)?.split(']').next()?;
            let b: Vec<u8> = e
                .split(',')
                .map(|t| u8::from_str_radix(t.trim().trim_start_matches("0x"), 16))
                .collect::<Result<_, _>>()
                .ok()?;
            Some(u32::from_le_bytes(b.try_into().ok()?))
        })
        .collect();
    assert_eq!(words.len(), lines.len());
    words
}

/// x0 to x30.
type Regs = [u64; 31];

fn random_regs(rng: &mut Rng) -> Regs {
    let mut r = [0u64; 31];
    for v in r.iter_mut() {
        *v = match rng.below(16) {
            0 => 0,
            1 => u64::MAX,
            2 => (rng.next() & !0xffff_ffff) | 0xffff_ffff,
            3 => rng.next() & 0xff,
            _ => rng.next(),
        };
    }
    r
}

/// Runs the cases on QEMU (`cpu`): x0 to x30 after each case's instruction. Each case's block
/// is 256 bytes in (x0..x30) and 256 bytes out, walked by `sp` (never an operand: register 31
/// of a CRC32 instruction is the zero register).
fn qemu_run(tmp: &Path, cpu: &str, words: &[u32], ins: &[Regs]) -> Vec<Regs> {
    let mut s = String::from(
        "\t.text\n\t.globl _start\n_start:\n\tadrp x0, buf\n\tadd x0, x0, :lo12:buf\n\tmov sp, x0\n",
    );
    let walk = |s: &mut String, pair: &str, one: &str| {
        for k in 0..15 {
            s.push_str(&format!("\t{pair} x{}, x{}, [sp], #16\n", 2 * k, 2 * k + 1));
        }
        s.push_str(&format!("\t{one} x30, [sp], #16\n"));
    };
    for w in words {
        walk(&mut s, "ldp", "ldr");
        s.push_str(&format!("\t.inst {w:#010x}\n"));
        walk(&mut s, "stp", "str");
    }
    let n = words.len() * 512;
    s.push_str(&format!(
        "\tmov x0, #1\n\tadrp x1, buf\n\tadd x1, x1, :lo12:buf\n\tldr x2, ={n}\n\
         \tmov x8, #64\n\tsvc #0\n\tmov x0, #0\n\tmov x8, #93\n\tsvc #0\n\t.ltorg\n\
         \t.data\n\t.p2align 4\nbuf:\n\t.incbin \"in.bin\"\n"
    ));
    let mut bin = Vec::with_capacity(n);
    for r in ins {
        for v in r {
            bin.extend_from_slice(&v.to_le_bytes());
        }
        bin.extend_from_slice(&[0u8; 8 + 256]);
    }
    std::fs::write(tmp.join("in.bin"), &bin).unwrap();
    std::fs::write(tmp.join("crc.s"), s).unwrap();
    let ok = |c: &mut Command| c.output().is_ok_and(|o| o.status.success());
    assert!(ok(Command::new("clang")
        .args([
            "--target=aarch64-linux-gnu",
            "-march=armv8-a+crc",
            "-c",
            "crc.s",
            "-o",
            "crc.o"
        ])
        .current_dir(tmp)));
    assert!(ok(Command::new("ld.lld")
        .args(["-static", "-o", "crc", "crc.o"])
        .current_dir(tmp)));
    let out = Command::new(qemu().expect("QEMU checked by setup"))
        .args(["-cpu", cpu, "./crc"])
        .current_dir(tmp)
        .output()
        .unwrap();
    assert!(out.status.success(), "qemu -cpu {cpu}: {:?}", out.status);
    assert_eq!(
        out.stdout.len(),
        n,
        "qemu wrote {} of {n} bytes",
        out.stdout.len()
    );
    out.stdout
        .chunks(512)
        .map(|c| {
            let mut r = [0u64; 31];
            for (k, v) in r.iter_mut().enumerate() {
                let o = 256 + 8 * k;
                *v = u64::from_le_bytes(c[o..o + 8].try_into().unwrap());
            }
            r
        })
        .collect()
}

/// Nocompiler's result for one case: one step of `A64.Step` (`cmd = None`), or a mutant
/// (`crcmut K`) applied outside the step relation.
fn lean_run(d: &mut Driver, cmd: Option<&str>, w: u32, r: &Regs) -> Regs {
    d.send("new");
    d.send(&format!("code {BASE:x} {w:x}"));
    for (k, v) in r.iter().enumerate() {
        d.send(&format!("reg {k:x} {v:x}"));
    }
    d.send(&format!("pc {BASE:x}"));
    match cmd {
        None => {
            d.send(&format!("stop {:x}", BASE + 4));
            let a = d.ask("run 2");
            assert_eq!(a, format!("stop {:x} 1", BASE + 4), "{w:08x}");
        }
        Some(c) => assert_eq!(d.ask(&format!("{c} {w:x}")), "ok"),
    }
    let l = d.ask("regs");
    let vs: Vec<u64> = l
        .split(' ')
        .skip(1)
        .take(31)
        .map(|t| u64::from_str_radix(t, 16).unwrap())
        .collect();
    vs.try_into().unwrap()
}

struct Cases {
    texts: Vec<String>,
    words: Vec<u32>,
    ins: Vec<Regs>,
    outs: Vec<Regs>,
}

fn cases(tmp: &Path, seed: u64, per_form: usize, reps: usize) -> Cases {
    let mut rng = Rng(seed);
    let vs = variants(&mut rng, per_form);
    let enc = assemble(&vs);
    let mut texts = Vec::new();
    let mut words = Vec::new();
    for (v, w) in vs.iter().zip(&enc) {
        for _ in 0..reps {
            texts.push(v.clone());
            words.push(*w);
        }
    }
    let ins: Vec<Regs> = words.iter().map(|_| random_regs(&mut rng)).collect();
    let outs = qemu_run(tmp, "max", &words, &ins);
    let a76 = qemu_run(tmp, "cortex-a76", &words, &ins);
    assert!(outs == a76, "QEMU -cpu max and -cpu cortex-a76 disagree");
    Cases {
        texts,
        words,
        ins,
        outs,
    }
}

fn mismatches(d: &mut Driver, cmd: Option<&str>, c: &Cases) -> Vec<String> {
    let mut bad = Vec::new();
    for k in 0..c.words.len() {
        let got = lean_run(d, cmd, c.words[k], &c.ins[k]);
        if got != c.outs[k] {
            let r = (0..31).find(|&j| got[j] != c.outs[k][j]).unwrap();
            bad.push(format!(
                "{} ({:08x}) case {k}: x{r} qemu {:016x} lean {:016x}",
                c.texts[k], c.words[k], c.outs[k][r], got[r]
            ));
        }
    }
    bad
}

#[test]
fn a64_crc32_semantics_match_qemu() {
    let Some(bin) = setup() else {
        oracle::skipped("needs clang, ld.lld, llvm-mc, qemu-aarch64-static and a built lean/");
        return;
    };
    let tmp = tempfile::tempdir().unwrap();
    let c = cases(tmp.path(), 0x2545_f491_4f6c_dd1d, 16, 4);
    let mut d = Driver::start(&bin);
    let bad = mismatches(&mut d, None, &c);
    d.quit();
    eprintln!(
        "a64 crc32: {} cases ({} variants × 4 random states), {} disagree",
        c.words.len(),
        c.words.len() / 4,
        bad.len()
    );
    assert!(
        bad.is_empty(),
        "nocompiler and QEMU disagree:\n{}",
        bad[..bad.len().min(20)].join("\n")
    );
}

/// Mutants of the semantics (`a64exec crcmut K`, defined in the driver, not in the trusted
/// layer) each disagree with QEMU somewhere: the comparison would see such a mistake.
#[test]
fn a64_crc32_mutants_are_caught() {
    let Some(bin) = setup() else {
        oracle::skipped("see the module comment");
        return;
    };
    let tmp = tempfile::tempdir().unwrap();
    let c = cases(tmp.path(), 0x9e37_79b9_7f4a_7c15, 6, 1);
    let mut d = Driver::start(&bin);
    let mut missed = Vec::new();
    for (k, what) in [(1, "wrong polynomial"), (2, "wider data size")] {
        let bad = mismatches(&mut d, Some(&format!("crcmut {k}")), &c);
        eprintln!(
            "mutant {k} ({what}): {} of {} cases disagree",
            bad.len(),
            c.words.len()
        );
        if bad.is_empty() {
            missed.push(what);
        }
    }
    d.quit();
    assert!(missed.is_empty(), "mutants not caught: {missed:?}");
}
