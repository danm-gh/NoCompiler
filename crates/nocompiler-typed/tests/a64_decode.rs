//! Instruction by instruction, three readings of each word of the AArch64 corpus agree:
//!
//! * the word is `llvm-mc`'s encoding of the corpus text (clang's integrated assembler, the
//!   same MC layer, assembles every file of `tests/typed/corpus/{a64,musl-a64}` and
//!   `examples/typed/a64`; the linked `.text` is read back);
//! * upstream's `Arm64.decode` (vendored, the trusted base): the decoded `Instr` is printed in
//!   LLVM's base syntax (`lean/tools/A64Exec/Print.lean`, through `a64exec print`) and assembled again
//!   by `llvm-mc`; the encoding must be the word;
//! * `nocompiler-arch`'s objdump-compatible decoder: its text, assembled by `llvm-mc`, must be
//!   the word too.
//!
//! Where the re-encoding differs, the test asks upstream to decode the new word: the same
//! `Instr` means two encodings of one instruction (e.g. `ldr` with a scaled and `ldur` with an
//! unscaled offset are distinct in `Instr`, so that is not one of them); a different `Instr` is
//! a disagreement. A word upstream does not decode, a text `llvm-mc` rejects, and a
//! disagreement are listed; the known ones (with reasons) are in `KNOWN`, anything else fails.
//! Upstream's files are vendored unmodified: a bug found there is recorded, not fixed.
//!
//! Needs clang, ld.lld, llvm-mc and lake; prints SKIPPED without them.

mod oracle;

use nocompiler_arch::aarch64;
use nocompiler_arch::insn::Operand;
use nocompiler_core::Addr;
use std::collections::{BTreeMap, BTreeSet};
use std::io::{BufRead, BufReader, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

fn have(tool: &str) -> bool {
    Command::new(tool)
        .arg("--version")
        .output()
        .is_ok_and(|o| o.status.success())
}

/// Builds `lean/.lake/build/bin/a64exec` once per test binary: the tests run in parallel, and
/// two `lake build`s of one workspace at once fail.
fn build_a64exec(lean: &Path) {
    static BUILT: std::sync::OnceLock<()> = std::sync::OnceLock::new();
    BUILT.get_or_init(|| {
        let built = Command::new("lake")
            .args(["build", "a64exec"])
            .current_dir(lean)
            .output()
            .expect("lake runs");
        assert!(
            built.status.success(),
            "lake build a64exec failed:\n{}\n{}",
            String::from_utf8_lossy(&built.stdout),
            String::from_utf8_lossy(&built.stderr)
        );
    });
}

fn root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..")
}

/// The distinct words of the linked `.text` of every corpus file, with one place each is from.
fn corpus_words(tmp: &Path) -> BTreeMap<u32, String> {
    let mut out = BTreeMap::new();
    for sub in [
        "tests/typed/corpus/a64",
        "tests/typed/corpus/musl-a64",
        "examples/typed/a64",
    ] {
        let dir = root().join(sub);
        let Ok(rd) = std::fs::read_dir(&dir) else {
            continue;
        };
        let mut files: Vec<PathBuf> = rd
            .map(|e| e.unwrap().path())
            .filter(|p| p.extension().is_some_and(|x| x == "s"))
            .collect();
        files.sort();
        for f in files {
            let stem = f.file_stem().unwrap().to_string_lossy().to_string();
            let (o, e) = (
                tmp.join(format!("{stem}.o")),
                tmp.join(format!("{stem}.elf")),
            );
            let ok = |c: &mut Command| c.output().is_ok_and(|o| o.status.success());
            if !ok(Command::new("clang")
                .args([
                    "--target=aarch64-unknown-elf",
                    "-march=armv8.2-a+dotprod",
                    "-c",
                ])
                .arg(&f)
                .arg("-o")
                .arg(&o))
                || !ok(Command::new("ld.lld")
                    .args([
                        "--entry=0",
                        "--no-relax",
                        "--unresolved-symbols=ignore-all",
                        "-o",
                    ])
                    .arg(&e)
                    .arg(&o))
            {
                continue;
            }
            let bytes = std::fs::read(&e).unwrap();
            let Ok((base, words)) = nocompiler_typed::object::text_words(&bytes) else {
                continue;
            };
            for (k, w) in words.iter().enumerate() {
                out.entry(*w)
                    .or_insert_with(|| format!("{sub}/{stem}.s +{:#x}", base + 4 * k as u64));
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
            "-mattr=+v8.4a,+crc,+lse,+rcpc,+rcpc-immo,+fp-armv8,+neon,+aes,+sha2",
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
    let stderr = String::from_utf8_lossy(&out.stderr);
    // `<stdin>:LINE:COL: error: ...`
    let bad: BTreeSet<usize> = stderr
        .lines()
        .filter(|l| l.contains(": error:"))
        .filter_map(|l| l.split(':').nth(1)?.parse::<usize>().ok())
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

/// `nocompiler-arch`'s text for `w`, with PC-relative targets as offsets (decoded at `PC`).
const PC: u64 = 0x1000_0000;
fn arch_text(w: u32) -> Option<String> {
    let i = aarch64::decode_word(w, Addr(PC))?;
    let mut t = aarch64::format(&i, aarch64::Style::default());
    for op in i.operands() {
        if let Operand::Addr(a) = op {
            let base = if i.mnemonic == "adrp" {
                PC & !0xfff
            } else {
                PC
            };
            let off = a.0.wrapping_sub(base) as i64;
            t = t.replace(&format!("{:#x}", a.0), &format!("#{off}"));
        }
    }
    Some(t.replace('\t', " "))
}

/// Known disagreements and words outside the comparison, each with its reason.
/// Keys are the words.
const KNOWN: &[(u32, &str)] = &[
    // nocompiler-arch has no AdvSIMD load/store of multiple structures (`ld1`/`st1`); it is
    // not trusted and not an input of the checkers (the IR lifter and listings use it)
    (
        0x4c40a002,
        "nocompiler-arch: no ld1/st1 (multiple structures)",
    ),
    (
        0x4c9fa004,
        "nocompiler-arch: no ld1/st1 (multiple structures)",
    ),
    (
        0x4cdfa020,
        "nocompiler-arch: no ld1/st1 (multiple structures)",
    ),
    // nor dot product (FEAT_DotProd, nocompiler's extension layer)
    (0x4e829420, "nocompiler-arch: no sdot/udot"),
    (0x4e829428, "nocompiler-arch: no sdot/udot"),
    (0x6e809462, "nocompiler-arch: no sdot/udot"),
    (0x6e819462, "nocompiler-arch: no sdot/udot"),
    (0x6f81e062, "nocompiler-arch: no sdot/udot"),
    (0x6fa1e062, "nocompiler-arch: no sdot/udot"),
];

#[test]
fn a64_decoders_agree_on_the_corpus() {
    let lean = root().join("lean");
    if !have("clang")
        || !have("ld.lld")
        || !have("llvm-mc")
        || !have("lake")
        || !lean.join(".lake/build").exists()
    {
        oracle::skipped("needs clang, ld.lld, llvm-mc, lake and a built lean/ project");
        return;
    }
    build_a64exec(&lean);
    let tmp = tempfile::tempdir().unwrap();
    let words = corpus_words(tmp.path());
    assert!(words.len() > 300, "few words: {}", words.len());
    // upstream: decode and print
    let mut child = Command::new(lean.join(".lake/build/bin/a64exec"))
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();
    let mut din = child.stdin.take().unwrap();
    let mut dout = BufReader::new(child.stdout.take().unwrap());
    let mut ask = |cmd: String| -> String {
        writeln!(din, "{cmd}").unwrap();
        din.flush().unwrap();
        let mut s = String::new();
        dout.read_line(&mut s).unwrap();
        s.trim().to_string()
    };
    let mut up: BTreeMap<u32, Result<String, String>> = BTreeMap::new();
    for w in words.keys() {
        let r = ask(format!("print {w:x}"));
        up.insert(
            *w,
            match r.split_once(' ') {
                Some(("text", t)) => Ok(t.to_string()),
                _ => Err(r),
            },
        );
    }
    let ws: Vec<u32> = words.keys().copied().collect();
    let up_lines: Vec<String> = ws
        .iter()
        .map(|w| up[w].clone().unwrap_or_else(|_| "nop_not_printed".into()))
        .collect();
    let arch: Vec<Option<String>> = ws.iter().map(|w| arch_text(*w)).collect();
    let arch_lines: Vec<String> = arch
        .iter()
        .map(|t| t.clone().unwrap_or_else(|| "nop_not_decoded".into()))
        .collect();
    let up_enc = assemble(&up_lines);
    let arch_enc = assemble(&arch_lines);
    let mut problems: Vec<(u32, String)> = Vec::new();
    let mut agree = 0;
    let mut not_printed: Vec<String> = Vec::new();
    let mut classes: BTreeMap<String, usize> = BTreeMap::new();
    for (k, w) in ws.iter().enumerate() {
        let at = &words[w];
        let mut ok = true;
        match &up[w] {
            Err(r) if r == "none" => {
                problems.push((*w, format!("{at}: upstream decode is none")));
                ok = false;
            }
            Err(r) => {
                // outside the printer (SIMD/FP and the rest of the non-profile classes)
                not_printed.push(format!("{w:08x} {at}: {r}"));
                ok = false;
            }
            Ok(t) => {
                *classes
                    .entry(t.split(' ').next().unwrap().to_string())
                    .or_default() += 1;
                match up_enc[k] {
                    None => {
                        problems.push((*w, format!("{at}: llvm-mc rejects upstream's '{t}'")));
                        ok = false;
                    }
                    Some(e) if e != *w => {
                        let a = ask(format!("decode {w:x}"));
                        let b = ask(format!("decode {e:x}"));
                        let why = if a == b {
                            "two encodings of one Instr"
                        } else {
                            "different Instr"
                        };
                        problems.push((
                            *w,
                            format!("{at}: upstream '{t}' re-encodes as {e:08x} ({why})"),
                        ));
                        ok = false;
                    }
                    _ => {}
                }
            }
        }
        match (&arch[k], arch_enc[k]) {
            (None, _) => {
                problems.push((*w, format!("{at}: nocompiler-arch does not decode")));
                ok = false;
            }
            (Some(t), None) => {
                problems.push((*w, format!("{at}: llvm-mc rejects nocompiler-arch's '{t}'")));
                ok = false;
            }
            (Some(t), Some(e)) if e != *w => {
                problems.push((
                    *w,
                    format!("{at}: nocompiler-arch '{t}' re-encodes as {e:08x}"),
                ));
                ok = false;
            }
            _ => {}
        }
        if ok {
            agree += 1;
        }
    }
    let _ = ask("quit".into());
    let _ = child.wait();
    eprintln!(
        "a64 decode: {} distinct words, {agree} agree in all three readings; upstream classes: {}",
        ws.len(),
        classes
            .iter()
            .map(|(c, n)| format!("{c}:{n}"))
            .collect::<Vec<_>>()
            .join(" ")
    );
    for (w, p) in &problems {
        eprintln!("  {w:08x} {p}");
    }
    eprintln!("not compared with upstream ({}):", not_printed.len());
    for p in &not_printed {
        eprintln!("  {p}");
    }
    let known: BTreeMap<u32, &str> = KNOWN.iter().copied().collect();
    let unexpected: Vec<_> = problems
        .iter()
        .filter(|(w, _)| !known.contains_key(w))
        .map(|(w, p)| format!("{w:08x} {p}"))
        .collect();
    assert!(
        unexpected.is_empty(),
        "disagreements:\n{}",
        unexpected.join("\n")
    );
}

/// LLVM's disassembler: its text for each word, `None` for an invalid encoding (with the
/// extensions upstream decodes enabled).
fn llvm_dis(words: &[u32]) -> Vec<Option<String>> {
    let mut child = Command::new("llvm-mc")
        .args([
            "--disassemble",
            "-triple=aarch64",
            "-mattr=+v8.4a,+crc,+lse,+rcpc,+rcpc-immo,+fp-armv8,+neon,+aes,+sha2",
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
        .filter_map(|l| l.split(':').nth(1)?.parse::<usize>().ok())
        .collect();
    let mut texts = String::from_utf8_lossy(&out.stdout)
        .lines()
        .filter(|l| l.starts_with('\t') && !l.trim_start().starts_with('.'))
        .map(|l| l.trim().replace('\t', " "))
        .collect::<Vec<_>>()
        .into_iter();
    (1..=words.len())
        .map(|n| if bad.contains(&n) { None } else { texts.next() })
        .collect()
}

/// Beyond the corpus: each corpus word with 1 to 4 of its low 24 bits flipped (registers,
/// immediates, sub-opcodes), up to 8 variants each. LLVM's disassembler says which variants
/// are instructions. Fails on a word both upstream and LLVM decode where upstream's reading
/// re-encodes to a different instruction; prints the rest (words only one side decodes, texts
/// llvm-mc rejects, nocompiler-arch's disagreements) for the log.
#[test]
fn a64_decoders_agree_on_field_variants() {
    let lean = root().join("lean");
    if !have("clang")
        || !have("ld.lld")
        || !have("llvm-mc")
        || !have("lake")
        || !lean.join(".lake/build").exists()
    {
        oracle::skipped("needs clang, ld.lld, llvm-mc, lake and a built lean/ project");
        return;
    }
    build_a64exec(&lean);
    let tmp = tempfile::tempdir().unwrap();
    let base = corpus_words(tmp.path());
    let mut seed: u64 = 0x5eed_0fa6_4dec_0d0d;
    let mut next = || {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        seed
    };
    let mut vs: BTreeSet<u32> = BTreeSet::new();
    for w in base.keys() {
        for _ in 0..8 {
            let mut v = *w;
            for _ in 0..1 + next() % 4 {
                v ^= 1 << (next() % 24);
            }
            if !base.contains_key(&v) {
                vs.insert(v);
            }
        }
    }
    let ws: Vec<u32> = vs.into_iter().collect();
    let llvm = llvm_dis(&ws);
    let valid: Vec<bool> = llvm.iter().map(|t| t.is_some()).collect();
    let mut child = Command::new(lean.join(".lake/build/bin/a64exec"))
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();
    let mut din = child.stdin.take().unwrap();
    let mut dout = BufReader::new(child.stdout.take().unwrap());
    let mut ask = |cmd: String| -> String {
        writeln!(din, "{cmd}").unwrap();
        din.flush().unwrap();
        let mut s = String::new();
        dout.read_line(&mut s).unwrap();
        s.trim().to_string()
    };
    let up: Vec<String> = ws.iter().map(|w| ask(format!("print {w:x}"))).collect();
    let up_lines: Vec<String> = up
        .iter()
        .map(|r| {
            r.strip_prefix("text ")
                .unwrap_or("nop_not_printed")
                .to_string()
        })
        .collect();
    let up_enc = assemble(&up_lines);
    let arch: Vec<Option<String>> = ws.iter().map(|w| arch_text(*w)).collect();
    let arch_lines: Vec<String> = arch
        .iter()
        .map(|t| t.clone().unwrap_or_else(|| "nop_not_decoded".into()))
        .collect();
    let arch_enc = assemble(&arch_lines);
    let mut tally: BTreeMap<&str, Vec<String>> = BTreeMap::new();
    let mut wrong = Vec::new();
    for (k, w) in ws.iter().enumerate() {
        let r = &up[k];
        let cat = if r == "none" {
            if valid[k] {
                "LLVM decodes, upstream does not"
            } else {
                "both reject"
            }
        } else if r.starts_with("noprint") {
            if valid[k] {
                "upstream decodes outside the printer"
            } else {
                "upstream decodes, LLVM does not (outside the printer)"
            }
        } else if !valid[k] {
            "upstream decodes, LLVM does not"
        } else {
            match up_enc[k] {
                None => "llvm-mc rejects upstream's text",
                Some(e) if e == *w => "agree",
                Some(e) => {
                    let (a, b) = (ask(format!("decode {w:x}")), ask(format!("decode {e:x}")));
                    if a == b {
                        "two encodings of one Instr"
                    } else {
                        wrong.push(format!(
                            "{w:08x} upstream '{}' re-encodes as {e:08x}",
                            up_lines[k]
                        ));
                        "different Instr"
                    }
                }
            }
        };
        tally.entry(cat).or_default().push(format!(
            "{w:08x} upstream: {} | llvm: {}",
            up_lines[k],
            llvm[k].as_deref().unwrap_or("-")
        ));
        let acat = match (&arch[k], arch_enc[k], valid[k]) {
            (None, _, false) => "arch: both reject",
            (None, _, true) => "arch: LLVM decodes, nocompiler-arch does not",
            (Some(_), _, false) => "arch: nocompiler-arch decodes, LLVM does not",
            (Some(_), None, true) => "arch: llvm-mc rejects nocompiler-arch's text",
            (Some(_), Some(e), true) if e == *w => "arch: agree",
            (Some(_), Some(_), true) => "arch: re-encodes differently",
        };
        tally.entry(acat).or_default().push(format!(
            "{w:08x} nocompiler-arch: {} | llvm: {}",
            arch_lines[k],
            llvm[k].as_deref().unwrap_or("-")
        ));
    }
    let _ = ask("quit".into());
    let _ = child.wait();
    eprintln!("a64 decode variants: {} words", ws.len());
    for (c, l) in &tally {
        eprintln!("  {c}: {}", l.len());
        if !c.ends_with("agree") && !c.ends_with("both reject") {
            let show = std::env::var("NC_A64_DECODE_ALL").map_or(12, |_| usize::MAX);
            for x in l.iter().take(show) {
                eprintln!("      {x}");
            }
        }
    }
    assert!(
        wrong.is_empty(),
        "upstream and LLVM read these differently:\n{}",
        wrong.join("\n")
    );
}
