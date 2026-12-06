//! `verify-text`: an annotated file is the compiled code, unchanged. Four checks against
//! the object the skeleton came from:
//!
//! 1. `text-skeleton`: the file is the skeleton plus comment and annotation lines (lines
//!    starting with `#`), or exactly `annotate(skeleton, SPEC)` with `--ann SPEC`;
//! 2. `text-bytes`: clang assembles it to the object's bytes for the function;
//! 3. `text-reloc`: with the same relocations (offset, type, symbol and addend; compare a
//!    RISC-V `%pcrel_lo` by its resolved HI20 anchor), and `text-data`: every
//!    data section it defines has the object's type, size and bytes;
//! 4. `text-encoding`: every `<offset>: <word>` comment is the object's word there.

use super::{Isa, annotate, elf};
use std::collections::BTreeMap;
use std::path::Path;
use std::process::Command;

pub struct Finding {
    /// A 1-based line of the checked file, 0 when there is none.
    pub line: usize,
    pub rule: &'static str,
    pub msg: String,
}

fn finding(line: usize, rule: &'static str, msg: String) -> Finding {
    Finding { line, rule, msg }
}

/// The trailing `<offset>: <word> [<word>]` comment of an instruction line.
fn encoding_comment(line: &str, isa: Isa) -> Option<(u64, Vec<u32>)> {
    if line.trim_start().starts_with('#') {
        return None;
    }
    let marker = match isa {
        Isa::Riscv64 => "#",
        Isa::Aarch64 => "//",
    };
    let rest = &line[line.rfind(marker)? + marker.len()..];
    let (off, words) = rest.trim().split_once(':')?;
    let off = u64::from_str_radix(off.trim(), 16).ok()?;
    let words: Option<Vec<u32>> = words
        .split_whitespace()
        .map(|w| {
            (w.len() == 8)
                .then(|| u32::from_str_radix(w, 16).ok())
                .flatten()
        })
        .collect();
    let words = words.filter(|w| !w.is_empty() && w.len() <= 2)?;
    Some((off, words))
}

/// clang's integrated assembler, for the object's instruction set.
pub fn assemble(file: &Path, out: &Path, isa: Isa) -> Result<Result<(), String>, String> {
    let clang = std::env::var("CLANG").unwrap_or_else(|_| "clang".into());
    let flags: &[&str] = match isa {
        Isa::Riscv64 => &[
            "--target=riscv64-linux-musl",
            "-march=rv64im_zba_zbb",
            "-mabi=lp64",
            "-mno-relax",
        ],
        Isa::Aarch64 => &["--target=aarch64-linux-musl"],
    };
    let output = Command::new(&clang)
        .args(flags)
        .arg("-c")
        .arg(file)
        .arg("-o")
        .arg(out)
        .output()
        .map_err(|e| format!("cannot run {clang} (the assembler; set CLANG to another): {e}"))?;
    Ok(if output.status.success() {
        Ok(())
    } else {
        Err(String::from_utf8_lossy(&output.stderr).trim().to_owned())
    })
}

type RelocKey = (u64, u32, String);

/// Compare local LO12 anchors by position, independent of their symbol names.
fn reloc_keys(obj: &elf::Object, f: &super::Function) -> Result<Vec<RelocKey>, String> {
    f.relocs
        .iter()
        .map(|r| {
            let name = if obj.machine == elf::EM_RISCV && super::is_riscv_pcrel_lo(r) {
                let anchor = super::riscv_pcrel_anchor(obj, f, r)?;
                format!("(PCREL_HI20 at function+{anchor:#x})")
            } else {
                super::symbol_text(obj, r)
            };
            Ok((r.offset, r.ty, name))
        })
        .collect()
}

/// The findings for `text` (the file's contents, read from `file`) against `obj`.
pub fn verify(
    file: &Path,
    text: &str,
    obj: &elf::Object,
    sym: &str,
    isa: Isa,
    spec: Option<&str>,
) -> Result<Vec<Finding>, String> {
    let skeleton = super::skeleton(obj, sym, isa)?;
    let f = super::function(obj, sym)?;
    let mut found = vec![];
    // 1. skeleton + annotations
    match spec {
        Some(spec) => match annotate::annotate(&skeleton, spec) {
            Ok(expected) if expected == text => {}
            Ok(expected) => {
                let line = expected
                    .lines()
                    .zip(text.lines())
                    .position(|(a, b)| a != b)
                    .unwrap_or_else(|| expected.lines().count().min(text.lines().count()));
                found.push(finding(
                    line + 1,
                    "text-skeleton",
                    "the file is not the skeleton annotated with the spec (regenerate it with `nocompiler typed annotate`)".into(),
                ));
            }
            Err(errors) => {
                for e in errors {
                    found.push(finding(
                        0,
                        "text-skeleton",
                        format!("spec line {}: {}", e.line, e.msg),
                    ));
                }
            }
        },
        None => {
            let kept: Vec<(usize, &str)> = text
                .lines()
                .enumerate()
                .filter(|(_, l)| !l.trim_start().starts_with('#'))
                .collect();
            let skel: Vec<&str> = skeleton.lines().collect();
            let differ = kept
                .iter()
                .zip(&skel)
                .position(|((_, a), b)| a != b)
                .or_else(|| (kept.len() != skel.len()).then(|| kept.len().min(skel.len())));
            if let Some(k) = differ {
                let line = kept.get(k).map_or(text.lines().count(), |(n, _)| n + 1);
                let msg = match skel.get(k) {
                    Some(want) => format!("the skeleton has `{}` here", want.trim()),
                    None => "the skeleton ends before this line".into(),
                };
                found.push(finding(
                    line,
                    "text-skeleton",
                    format!("not a skeleton line or an annotation: {msg}"),
                ));
            }
        }
    }
    // Lines by the offset their encoding comment names.
    let mut lines = BTreeMap::new();
    for (n, l) in text.lines().enumerate() {
        if let Some((off, words)) = encoding_comment(l, isa) {
            lines.entry(off).or_insert(n + 1);
            // 4. the comment names the object's words
            for (k, w) in words.iter().enumerate() {
                let at = u128::from(off) + 4 * k as u128;
                let have = usize::try_from(at)
                    .ok()
                    .and_then(|start| f.bytes.get(start..))
                    .and_then(|tail| tail.first_chunk::<4>())
                    .map(|b| u32::from_le_bytes(*b));
                if have != Some(*w) {
                    let have = have.map_or("nothing".into(), |h| format!("{h:08x}"));
                    found.push(finding(
                        n + 1,
                        "text-encoding",
                        format!("the comment says {w:08x} at {at:#x}; the object has {have}"),
                    ));
                }
            }
        }
    }
    let line_of = |off: u64| lines.range(..=off).next_back().map_or(0, |(_, &n)| n);
    // 2. re-assembly
    let dir = std::env::temp_dir().join(format!(
        "nocompiler-verify-text-{}-{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .map_or(0, |d| d.as_nanos())
    ));
    std::fs::create_dir_all(&dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    let out = dir.join("text.o");
    let assembled = assemble(file, &out, isa);
    let result = (|| -> Result<(), String> {
        if let Err(stderr) = assembled? {
            found.push(finding(
                0,
                "text-assemble",
                format!("clang does not assemble it: {stderr}"),
            ));
            return Ok(());
        }
        let bytes = std::fs::read(&out).map_err(|e| format!("{}: {e}", out.display()))?;
        let re = elf::Object::parse(&bytes)?;
        let g = match super::function(&re, sym) {
            Ok(g) => g,
            Err(e) => {
                found.push(finding(0, "text-bytes", format!("the assembled file: {e}")));
                return Ok(());
            }
        };
        if g.bytes != f.bytes {
            let at = g
                .bytes
                .chunks(4)
                .zip(f.bytes.chunks(4))
                .position(|(a, b)| a != b)
                .map_or(g.bytes.len().min(f.bytes.len()), |k| 4 * k);
            let word = |b: &[u8]| {
                b.get(at..at + 4).map_or("nothing".into(), |w| {
                    format!("{:08x}", u32::from_le_bytes(w.try_into().unwrap()))
                })
            };
            found.push(finding(
                line_of(at as u64),
                "text-bytes",
                format!(
                    "at {at:#x} the text assembles to {}, the object has {} ({} and {} bytes)",
                    word(g.bytes),
                    word(f.bytes),
                    g.bytes.len(),
                    f.bytes.len()
                ),
            ));
        }
        // 3. relocations and data
        let b = reloc_keys(obj, &f)?;
        let a = match reloc_keys(&re, &g) {
            Ok(a) => a,
            Err(e) => {
                found.push(finding(0, "text-reloc", format!("the assembled file: {e}")));
                return Ok(());
            }
        };
        if a != b {
            let k = a
                .iter()
                .zip(&b)
                .position(|(x, y)| x != y)
                .unwrap_or(a.len().min(b.len()));
            let show = |o: &elf::Object, r: Option<&RelocKey>| {
                r.map_or("none".into(), |(off, ty, s)| {
                    format!("{off:#x} {} {s}", elf::reloc_name(o.machine, *ty))
                })
            };
            let off = a.get(k).or(b.get(k)).map_or(0, |r| r.0);
            found.push(finding(
                line_of(off),
                "text-reloc",
                format!(
                    "relocation {}: the text has {}, the object has {}",
                    k + 1,
                    show(&re, a.get(k)),
                    show(obj, b.get(k))
                ),
            ));
        }
        for (si, s) in re.sections.iter().enumerate() {
            let data = s.flags & elf::SHF_ALLOC != 0 && s.flags & elf::SHF_EXECINSTR == 0;
            if !data || s.size == 0 {
                continue;
            }
            let same = obj.section_index(&s.name).is_some_and(|oi| {
                let o = &obj.sections[oi];
                o.ty == s.ty && o.size == s.size && obj.bytes(oi) == re.bytes(si)
            });
            if !same {
                found.push(finding(
                    0,
                    "text-data",
                    format!(
                        "section {} is not the object's (type, size or bytes)",
                        s.name
                    ),
                ));
            }
        }
        Ok(())
    })();
    let _ = std::fs::remove_dir_all(&dir);
    result?;
    found.sort_by_key(|f| f.line);
    Ok(found)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn encoding_comments() {
        assert_eq!(
            encoding_comment("\tcall\tf          # 10: 00000097 000080e7", Isa::Riscv64),
            Some((0x10, vec![0x97, 0x80e7]))
        );
        assert_eq!(
            encoding_comment("\tadd\tx0, x0, #1    // 1c: 91000400", Isa::Aarch64),
            Some((0x1c, vec![0x91000400]))
        );
        assert_eq!(
            encoding_comment("#: fn f [] # 1: 00000000", Isa::Riscv64),
            None
        );
        assert_eq!(encoding_comment("f:", Isa::Aarch64), None);
    }
}
