//! The AArch64 extension layer's dot product (`lean/isa/aarch64/NoCompiler/A64/Ext/Dot.lean`,
//! docs/implementation/isa.md) against independent implementations:
//!
//! * semantics: QEMU user mode (`qemu-aarch64-static -cpu max` and `-cpu cortex-a76`, both with
//!   FEAT_DotProd) runs a static program that loads all 32 vector registers from a table, executes
//!   one `SDOT`/`UDOT`, and writes all 32 back; the Lean extension's `Ext.exec` (through
//!   `a64exec extexec`) must give the same 32 registers, case by case. Every encoding variant:
//!   signed/unsigned, `.2s`/`.4s`, the vector form and the by-element form with index 0 to 3,
//!   register numbers 0 to 31 (31 and aliased registers forced), lanes that wrap modulo 2^32, and
//!   the upper half of `Vd` for the 64-bit form;
//! * decoding: each variant's text is encoded by `llvm-mc`; upstream's decoder must not decode the
//!   word, the extension's must, and its printed text must be the variant's. Every single-bit flip
//!   of those words is disassembled by LLVM: a word LLVM reads as `sdot`/`udot` must decode as the
//!   same text, and any other word (another instruction or undefined) must not decode as dot
//!   product;
//! * the test has teeth: the driver's `extmut` mutants (signedness flipped, the wrong bytes of
//!   `Vm`, the upper half kept) must disagree with QEMU.
//!
//! Needs clang, ld.lld, llvm-mc, qemu-aarch64(-static) and lake; prints SKIPPED without them (fails instead with
//! NOCOMPILER_REQUIRE_ORACLES=1).

mod oracle;

use std::collections::{BTreeMap, BTreeSet};
use std::io::{BufRead, BufReader, Write};
use std::path::{Path, PathBuf};
use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};

/// QEMU user mode for AArch64 (see `oracle::qemu_aarch64`), looked up once.
fn qemu() -> Option<&'static str> {
    static Q: std::sync::OnceLock<Option<String>> = std::sync::OnceLock::new();
    Q.get_or_init(oracle::qemu_aarch64).as_deref()
}
const MATTR: &str = "+v8.4a,+dotprod,+crc,+lse,+rcpc,+fp-armv8,+neon,+aes,+sha2";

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

/// One variant: the instruction's text.
#[derive(Clone, Debug)]
struct Variant {
    text: String,
}

fn variant(unsigned: bool, q: bool, index: Option<u8>, rd: u8, rn: u8, rm: u8) -> Variant {
    let (dt, nt) = if q { ("4s", "16b") } else { ("2s", "8b") };
    let mt = match index {
        None => nt.to_string(),
        Some(i) => format!("4b[{i}]"),
    };
    let op = if unsigned { "udot" } else { "sdot" };
    Variant {
        text: format!("{op} v{rd}.{dt}, v{rn}.{nt}, v{rm}.{mt}"),
    }
}

/// Every form, each with registers at the extremes and aliased, and random ones.
fn variants(rng: &mut Rng, per_form: usize) -> Vec<Variant> {
    let mut out = Vec::new();
    for unsigned in [false, true] {
        for q in [false, true] {
            for index in [None, Some(0), Some(1), Some(2), Some(3)] {
                let fixed = [
                    (0, 0, 0),
                    (31, 31, 31),
                    (31, 0, 17),
                    (5, 5, 9),
                    (7, 12, 7),
                    (30, 31, 0),
                ];
                for (rd, rn, rm) in fixed {
                    out.push(variant(unsigned, q, index, rd, rn, rm));
                }
                for _ in fixed.len()..per_form {
                    let r = |rng: &mut Rng| rng.below(32) as u8;
                    let (rd, rn, rm) = (r(rng), r(rng), r(rng));
                    out.push(variant(unsigned, q, index, rd, rn, rm));
                }
            }
        }
    }
    out
}

/// `llvm-mc`'s encoding of each line (`None`: rejected).
fn assemble(lines: &[String]) -> Vec<Option<u32>> {
    let mut child = Command::new("llvm-mc")
        .args([
            "--triple=aarch64",
            "-show-encoding",
            &format!("-mattr={MATTR}"),
        ])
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
    let bad: BTreeSet<usize> = String::from_utf8_lossy(&out.stderr)
        .lines()
        .filter(|l| l.contains(": error:"))
        .filter_map(|l| l.split(':').nth(1)?.parse().ok())
        .collect();
    let mut encs = String::from_utf8_lossy(&out.stdout)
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
        .collect::<Vec<_>>()
        .into_iter();
    (1..=lines.len())
        .map(|n| if bad.contains(&n) { None } else { encs.next() })
        .collect()
}

/// LLVM's disassembly of each word (`None`: not an instruction).
fn disassemble(words: &[u32]) -> Vec<Option<String>> {
    let mut child = Command::new("llvm-mc")
        .args([
            "--disassemble",
            "-triple=aarch64",
            &format!("-mattr={MATTR}"),
        ])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("llvm-mc");
    {
        let mut i = child.stdin.take().unwrap();
        for w in words {
            let b = w.to_le_bytes();
            writeln!(i, "{:#04x} {:#04x} {:#04x} {:#04x}", b[0], b[1], b[2], b[3]).unwrap();
        }
    }
    let out = child.wait_with_output().unwrap();
    let bad: BTreeSet<usize> = String::from_utf8_lossy(&out.stderr)
        .lines()
        .filter(|l| l.contains("invalid instruction encoding"))
        .filter_map(|l| l.split(':').nth(1)?.parse().ok())
        .collect();
    let mut texts = String::from_utf8_lossy(&out.stdout)
        .lines()
        .filter(|l| l.starts_with('\t') && !l.trim_start().starts_with('.'))
        .map(|l| l.split_whitespace().collect::<Vec<_>>().join(" "))
        .collect::<Vec<_>>()
        .into_iter();
    (1..=words.len())
        .map(|n| if bad.contains(&n) { None } else { texts.next() })
        .collect()
}

/// The 32 vector registers of a case, little-endian 128-bit values.
type Regs = [u128; 32];

/// Register contents that exercise the semantics: random bytes, the signed extremes, all ones,
/// and lanes just below 2^32 and 2^31 so the accumulation wraps.
fn random_regs(rng: &mut Rng) -> Regs {
    let mut r = [0u128; 32];
    for v in r.iter_mut() {
        let rand = (rng.next() as u128) << 64 | rng.next() as u128;
        *v = match rng.below(8) {
            0 => 0x8080_8080_8080_8080_8080_8080_8080_8080,
            1 => 0x7f7f_7f7f_7f7f_7f7f_7f7f_7f7f_7f7f_7f7f,
            2 => u128::MAX,
            3 => {
                let lane = |x: u64| 0xffff_ff00u128 + (x % 256) as u128;
                (0..4).fold(0, |a, k| a | lane(rng.next()) << (32 * k))
            }
            4 => {
                let lane = |x: u64| 0x7fff_ff00u128 + (x % 256) as u128;
                (0..4).fold(0, |a, k| a | lane(rng.next()) << (32 * k))
            }
            _ => rand,
        };
    }
    r
}

/// Runs the cases on QEMU (`cpu`): all 32 registers after each case's instruction.
fn qemu_run(tmp: &Path, cpu: &str, words: &[u32], ins: &[Regs]) -> Vec<Regs> {
    let mut s = String::from(
        "\t.text\n\t.globl _start\n_start:\n\tadrp x19, inbuf\n\tadd x19, x19, :lo12:inbuf\n\
         \tadrp x20, outbuf\n\tadd x20, x20, :lo12:outbuf\n",
    );
    let ld = |s: &mut String, op: &str, base: &str| {
        for g in 0..8 {
            let r: Vec<String> = (0..4).map(|k| format!("v{}.16b", 4 * g + k)).collect();
            s.push_str(&format!("\t{op} {{{}}}, [{base}], #64\n", r.join(", ")));
        }
    };
    for w in words {
        ld(&mut s, "ld1", "x19");
        s.push_str(&format!("\t.inst {w:#010x}\n"));
        ld(&mut s, "st1", "x20");
    }
    let n = words.len() * 512;
    s.push_str(&format!(
        "\tmov x0, #1\n\tadrp x1, outbuf\n\tadd x1, x1, :lo12:outbuf\n\tldr x2, ={n}\n\
         \tmov x8, #64\n\tsvc #0\n\tmov x0, #0\n\tmov x8, #93\n\tsvc #0\n\t.ltorg\n\
         \t.data\n\t.p2align 4\ninbuf:\n\t.incbin \"in.bin\"\n\t.bss\n\t.p2align 4\noutbuf:\n\t.zero {n}\n"
    ));
    let mut bin = Vec::with_capacity(n);
    for r in ins {
        for v in r {
            bin.extend_from_slice(&v.to_le_bytes());
        }
    }
    std::fs::write(tmp.join("in.bin"), &bin).unwrap();
    std::fs::write(tmp.join("dot.s"), s).unwrap();
    let ok = |c: &mut Command| c.output().is_ok_and(|o| o.status.success());
    assert!(ok(Command::new("clang")
        .args([
            "--target=aarch64-linux-gnu",
            "-march=armv8.2-a+dotprod",
            "-c",
            "dot.s",
            "-o",
            "dot.o"
        ])
        .current_dir(tmp)));
    assert!(ok(Command::new("ld.lld")
        .args(["-static", "-o", "dot", "dot.o"])
        .current_dir(tmp)));
    let out = Command::new(qemu().expect("QEMU checked by setup"))
        .args(["-cpu", cpu, "./dot"])
        .current_dir(tmp)
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "qemu -cpu {cpu} failed: {:?}",
        out.status
    );
    assert_eq!(
        out.stdout.len(),
        n,
        "qemu wrote {} of {n} bytes",
        out.stdout.len()
    );
    out.stdout
        .chunks(512)
        .map(|c| {
            let mut r = [0u128; 32];
            for (k, v) in r.iter_mut().enumerate() {
                *v = u128::from_le_bytes(c[16 * k..16 * k + 16].try_into().unwrap());
            }
            r
        })
        .collect()
}

/// The Lean extension's result for one case (`cmd` is `extexec` or a mutant).
fn lean_run(d: &mut Driver, cmd: &str, w: u32, r: &Regs) -> Regs {
    d.send("new");
    for (k, v) in r.iter().enumerate() {
        d.send(&format!("vreg {k:x} {v:x}"));
    }
    let a = d.ask(&format!("{cmd} {w:x}"));
    assert_eq!(a, "ok", "{cmd} {w:08x}");
    let l = d.ask("vregs");
    let vs: Vec<u128> = l
        .split(' ')
        .skip(1)
        .map(|t| u128::from_str_radix(t, 16).unwrap())
        .collect();
    vs.try_into().unwrap()
}

/// Variants, their words, random cases, and QEMU's results on both CPUs.
struct Cases {
    vars: Vec<Variant>,
    words: Vec<u32>,
    ins: Vec<Regs>,
    outs: Vec<Regs>,
}

fn cases(tmp: &Path, seed: u64, per_form: usize, reps: usize) -> Cases {
    let mut rng = Rng(seed);
    let vs = variants(&mut rng, per_form);
    let enc = assemble(&vs.iter().map(|v| v.text.clone()).collect::<Vec<_>>());
    let mut vars = Vec::new();
    let mut words = Vec::new();
    for (v, e) in vs.iter().zip(&enc) {
        let w = e.unwrap_or_else(|| panic!("llvm-mc rejects '{}'", v.text));
        for _ in 0..reps {
            vars.push(v.clone());
            words.push(w);
        }
    }
    let ins: Vec<Regs> = words.iter().map(|_| random_regs(&mut rng)).collect();
    let outs = qemu_run(tmp, "max", &words, &ins);
    let a76 = qemu_run(tmp, "cortex-a76", &words, &ins);
    assert!(outs == a76, "QEMU -cpu max and -cpu cortex-a76 disagree");
    Cases {
        vars,
        words,
        ins,
        outs,
    }
}

fn mismatches(d: &mut Driver, cmd: &str, c: &Cases) -> Vec<String> {
    let mut bad = Vec::new();
    for k in 0..c.words.len() {
        let got = lean_run(d, cmd, c.words[k], &c.ins[k]);
        if got != c.outs[k] {
            let r = (0..32).find(|&j| got[j] != c.outs[k][j]).unwrap();
            bad.push(format!(
                "{} ({:08x}) case {k}: v{r} qemu {:032x} lean {:032x}",
                c.vars[k].text, c.words[k], c.outs[k][r], got[r]
            ));
        }
    }
    bad
}

#[test]
fn a64_dotprod_semantics_match_qemu() {
    let Some(bin) = setup() else {
        oracle::skipped("needs clang, ld.lld, llvm-mc, qemu-aarch64-static and a built lean/");
        return;
    };
    let tmp = tempfile::tempdir().unwrap();
    let c = cases(tmp.path(), 0x2545_f491_4f6c_dd1d, 24, 4);
    let mut d = Driver::start(&bin);
    let bad = mismatches(&mut d, "extexec", &c);
    d.quit();
    eprintln!(
        "a64 dotprod: {} cases ({} variants × 4 random states), {} disagree",
        c.words.len(),
        c.words.len() / 4,
        bad.len()
    );
    assert!(
        bad.is_empty(),
        "Lean and QEMU disagree:\n{}",
        bad[..bad.len().min(20)].join("\n")
    );
}

/// Mutants of the semantics (`a64exec extmut K`, defined in the driver, not in the trusted
/// layer) each disagree with QEMU somewhere: the comparison would see such a mistake.
#[test]
fn a64_dotprod_mutants_are_caught() {
    let Some(bin) = setup() else {
        oracle::skipped("see the module comment");
        return;
    };
    let tmp = tempfile::tempdir().unwrap();
    let c = cases(tmp.path(), 0x9e37_79b9_7f4a_7c15, 8, 1);
    let mut d = Driver::start(&bin);
    let mut missed = Vec::new();
    for (k, what) in [
        (1, "signedness"),
        (2, "bytes of Vm"),
        (3, "upper half kept"),
    ] {
        let bad = mismatches(&mut d, &format!("extmut {k}"), &c);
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

#[test]
fn a64_dotprod_decoder_matches_llvm() {
    let Some(bin) = setup() else {
        oracle::skipped("see the module comment");
        return;
    };
    let mut rng = Rng(0x5eed_0fa6_4dec_0d0d);
    let vs = variants(&mut rng, 24);
    let texts: Vec<String> = vs.iter().map(|v| v.text.clone()).collect();
    let enc = assemble(&texts);
    let mut d = Driver::start(&bin);
    let mut bad = Vec::new();
    // every variant: the extension decodes llvm-mc's word to the variant's text
    let mut base: BTreeMap<u32, String> = BTreeMap::new();
    for (t, e) in texts.iter().zip(&enc) {
        let w = e.unwrap_or_else(|| panic!("llvm-mc rejects '{t}'"));
        let r = d.ask(&format!("extdecode {w:x}"));
        if r != format!("ext {t}") {
            bad.push(format!("{w:08x} '{t}': {r}"));
        }
        base.insert(w, t.clone());
    }
    // every single-bit flip of those words
    let flips: Vec<u32> = base
        .keys()
        .flat_map(|w| (0..32).map(move |b| w ^ (1 << b)))
        .filter(|v| !base.contains_key(v))
        .collect::<BTreeSet<_>>()
        .into_iter()
        .collect();
    let llvm = disassemble(&flips);
    let mut tally: BTreeMap<&str, usize> = BTreeMap::new();
    for (w, l) in flips.iter().zip(&llvm) {
        let r = d.ask(&format!("extdecode {w:x}"));
        let dot = l
            .as_deref()
            .is_some_and(|t| t.starts_with("sdot ") || t.starts_with("udot "));
        let cat = match (dot, r.as_str()) {
            (true, r) if r == format!("ext {}", l.as_deref().unwrap()) => "dot product, same text",
            (true, _) => {
                bad.push(format!(
                    "{w:08x}: LLVM '{}', extension: {r}",
                    l.as_deref().unwrap()
                ));
                "dot product, different"
            }
            (false, r) if r.starts_with("ext ") => {
                bad.push(format!(
                    "{w:08x}: LLVM '{}', but the extension decodes it: {r}",
                    l.as_deref().unwrap_or("undefined")
                ));
                "decoded as dot product, LLVM not"
            }
            (false, _) => match l {
                Some(_) => "another instruction",
                None => "undefined",
            },
        };
        *tally.entry(cat).or_default() += 1;
    }
    d.quit();
    eprintln!(
        "a64 dotprod decode: {} variants, {} distinct words, {} single-bit flips: {tally:?}",
        texts.len(),
        base.len(),
        flips.len()
    );
    assert!(bad.is_empty(), "decoder disagreements:\n{}", bad.join("\n"));
}
