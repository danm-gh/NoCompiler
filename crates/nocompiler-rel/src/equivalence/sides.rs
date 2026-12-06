//! Moved from `prove.rs` (section(s) of `nocompiler-rel prove`; move-only, P10).

#![allow(unused_imports)]

use crate::{rules, sigpre};
use nocompiler_typed::{
    lean_runtime::{self, Completion, Limits, Mode, Run},
    prove::{AxiomPolicy, Evidence},
};
use serde_json::{Map, Value, json};
use sha2::{Digest, Sha256};
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Instant;

#[allow(unused_imports)]
use crate::prove::*;

// ---------------------------------------------------------------------------------------------
// Sides: assemble, link, read the image

/// One linked side.
#[derive(Clone, Debug)]
pub struct Side {
    pub src: String,
    pub func: String,
    pub base: u64,
    pub words: Vec<u32>,
    /// ARMv7E-M / Thumb-2 `.text` halfwords (empty for RV64 and AArch64).
    pub halfwords: Vec<u16>,
    /// Whether the Thumb-2 function uses ARMv7E-M DSP instructions (`Profile.withDsp`).
    pub thumb_dsp: bool,
    pub entry: u64,
    pub size: u64,
    pub elf: String,
    pub(crate) elf_sha256: String,
    pub labels: BTreeMap<String, u64>,
    /// AArch64: the functions of the source the function reaches by `bl` (transitively), as
    /// `(address, size, name)`; their code is run as part of the function.
    pub callees: Vec<(u64, u64, String)>,
    /// The typed export: module text (imports dropped), namespace, identifier.
    pub export: Option<(String, String, String)>,
    pub signed: bool,
}

pub(crate) const CFLAGS: [&str; 5] = [
    "--target=riscv64-unknown-elf",
    "-march=rv64im_zba_zbb",
    "-mabi=lp64",
    "-mno-relax",
    "-c",
];

/// The flags for an AArch64 file (`nocompiler_typed::target`): the same pipeline, the other
/// target, with the assembler accepting the instructions of nocompiler's extension layer (dot
/// product, FEAT_DotProd: clang's assembler takes it only from `-march`, not from a directive).
/// Every other instruction assembles to the same word.
pub(crate) const A64_CFLAGS: [&str; 3] = [
    "--target=aarch64-unknown-elf",
    "-march=armv8.2-a+dotprod",
    "-c",
];

pub(crate) const THUMB_CFLAGS: [&str; 5] = [
    "--target=thumbv7em-none-eabi",
    "-mcpu=cortex-m4",
    "-mthumb",
    "-mfloat-abi=soft",
    "-c",
];

/// The target of an assembly file: `--target` (REL_TARGET), else recognised from its text.
pub(crate) fn target_of(text: &str) -> Option<nocompiler_typed::target::Target> {
    let env = env_or("REL_TARGET", "");
    if !env.is_empty()
        && let Some(t) = nocompiler_typed::target::Target::parse(&env)
    {
        return Some(t);
    }
    nocompiler_typed::target::Target::detect(text)
}

/// The assembler flags for a typed assembly file's target, recognised from its text.
pub(crate) fn cflags_for(text: &str) -> &'static [&'static str] {
    match target_of(text) {
        Some(nocompiler_typed::target::Target::Aarch64) => &A64_CFLAGS,
        Some(nocompiler_typed::target::Target::Thumb) => &THUMB_CFLAGS,
        _ => &CFLAGS,
    }
}

/// The linker flags for a file's target: AArch64 links with `--no-relax`, so that ld.lld
/// keeps `adrp` + `add :lo12:` as written instead of rewriting the pair to `nop` + `adr`
/// (the checker reads the source's instructions; the Lean checker reads the image's).
pub(crate) fn ldflags_for(text: &str) -> &'static [&'static str] {
    match target_of(text) {
        Some(nocompiler_typed::target::Target::Aarch64) => &["--no-relax"],
        _ => &[],
    }
}

pub(crate) fn clang() -> String {
    env_or("CLANG", "clang")
}

pub(crate) fn ld_lld() -> String {
    std::env::var("LD_LLD").unwrap_or_else(|_| {
        if which("ld.lld-20").is_some() {
            "ld.lld-20".into()
        } else {
            "ld.lld".into()
        }
    })
}

pub(crate) fn checker() -> PathBuf {
    if let Ok(p) = std::env::var("NOCOMPILER_TYPED") {
        return p.into();
    }
    // next to this binary, else in the source tree's release directory
    let sibling = std::env::current_exe()
        .ok()
        .and_then(|e| e.parent().map(|d| d.join("nocompiler-typed")))
        .filter(|p| p.exists());
    sibling.unwrap_or_else(|| root().join("target/release/nocompiler-typed"))
}

pub(crate) fn run(cmd: &mut Command) -> Result<std::process::Output, String> {
    cmd.output().map_err(|e| format!("{cmd:?}: {e}"))
}

/// The first function a file names: its signature's, else its first label.
pub(crate) fn default_fn(text: &str) -> Option<String> {
    for l in text.lines() {
        let t = l.trim_start();
        if let Some(rest) = t.strip_prefix("#:") {
            let ws: Vec<&str> = rest.split_whitespace().collect();
            if let Some(k) = ws.iter().position(|w| *w == "fn") {
                if let Some(n) = ws.get(k + 1) {
                    return Some(n.to_string());
                }
            }
        }
    }
    for l in text.lines() {
        if let Some((name, _)) = l.split_once(':') {
            let ok = !name.is_empty()
                && name
                    .chars()
                    .next()
                    .is_some_and(|c| c.is_ascii_alphabetic() || "_.$".contains(c))
                && name
                    .chars()
                    .all(|c| c.is_ascii_alphanumeric() || "_.$".contains(c));
            if ok {
                return Some(name.to_string());
            }
        }
    }
    None
}

/// Does the file carry a signature `#: … fn NAME`?
pub(crate) fn signed(text: &str, f: &str) -> bool {
    text.lines().any(|l| {
        l.trim_start().strip_prefix("#:").is_some_and(|r| {
            let ws: Vec<&str> = r.split_whitespace().collect();
            ws.windows(2).any(|w| w[0] == "fn" && w[1] == f)
        })
    })
}

pub(crate) fn source_spec(spec: &str) -> (String, Option<String>) {
    match spec.rsplit_once(':') {
        Some((s, f)) if !f.contains('/') && !f.is_empty() => (s.to_string(), Some(f.to_string())),
        _ => (spec.to_string(), None),
    }
}

/// Assemble and link `spec` (`FILE.s[:fn]`) as the corpus harness does; read its code image.
pub fn side(spec: &str, tag: &str, tmp: &Path) -> Result<Side, String> {
    // a linked ELF file (`FILE.elf:FUNCTION` or `FILE.elf:START:END`): read, not assembled
    if let Some(side) = crate::deploy::elf_side(spec) {
        return side;
    }
    let (src, f) = source_spec(spec);
    let text = std::fs::read_to_string(&src).map_err(|e| format!("{src}: {e}"))?;
    let f = match f {
        Some(f) => f,
        None => default_fn(&text).ok_or(format!("{src}: name the function (FILE.s:fn)"))?,
    };
    // each assembler-local label (.Lxxx) gets a local symbol next to it, so a certificate can
    // name program points by label
    let mut local_text = String::new();
    for l in text.lines() {
        local_text.push_str(l);
        local_text.push('\n');
        let t = l.trim_start();
        if let Some(lab) = t.strip_prefix(".L").and_then(|r| r.strip_suffix(':')) {
            if lab
                .chars()
                .all(|c| c.is_ascii_alphanumeric() || "_.$".contains(c))
            {
                local_text.push_str(&format!("__rl_L{lab}:\n"));
            }
        }
    }
    let local = tmp.join(format!("{tag}.s"));
    std::fs::write(&local, &local_text).map_err(|e| e.to_string())?;
    let obj = tmp.join(format!("{tag}.o"));
    let r = run(Command::new(clang())
        .args(cflags_for(&text))
        .arg(&local)
        .arg("-o")
        .arg(&obj))?;
    if !r.status.success() {
        return Err(format!(
            "{src}: assembly failed\n{}",
            String::from_utf8_lossy(&r.stderr)
        ));
    }
    let elf = tmp.join(format!("{tag}.elf"));
    link(&local_text, &obj, &elf, tmp, tag)?;
    let bytes = std::fs::read(&elf).map_err(|e| e.to_string())?;
    if bytes.get(4) == Some(&1) && bytes.get(18..20) == Some(&[40, 0]) {
        return crate::deploy::read_thumb_side(
            spec,
            &elf.to_string_lossy(),
            &src,
            &bytes,
            &[f.as_str()],
        );
    }
    let e = nocompiler_rv::elf::Elf::parse(&bytes).map_err(|e| e.to_string())?;
    let text_sec = e
        .sections
        .iter()
        .find(|s| s.name == ".text")
        .ok_or("no .text")?;
    let data = &bytes[text_sec.offset as usize..(text_sec.offset + text_sec.size) as usize];
    let words: Vec<u32> = data
        .chunks_exact(4)
        .map(|c| u32::from_le_bytes([c[0], c[1], c[2], c[3]]))
        .collect();
    let sym = e
        .symbols
        .iter()
        .find(|s| s.name == f && s.shndx != 0)
        .ok_or(format!("{f}: not in {}", elf.display()))?;
    let text_idx = e
        .sections
        .iter()
        .position(|s| s.name == ".text")
        .unwrap_or(0) as u16;
    // the size of a code symbol: its `.size`, else up to the next code symbol or the end
    let size_of = |addr: u64, size: u64| -> u64 {
        if size != 0 {
            return size;
        }
        e.symbols
            .iter()
            .filter(|s| {
                s.shndx == text_idx
                    && s.value > addr
                    && !s.name.starts_with("__rl_")
                    && !s.name.is_empty()
            })
            .map(|s| s.value - addr)
            .min()
            .unwrap_or((text_sec.addr + text_sec.size).saturating_sub(addr))
    };
    let (addr, mut size) = (sym.value, sym.size);
    if size == 0 {
        // no .size: up to the next code symbol
        let text_idx = e
            .sections
            .iter()
            .position(|s| s.name == ".text")
            .unwrap_or(0) as u16;
        size = e
            .symbols
            .iter()
            .filter(|s| {
                s.shndx == text_idx
                    && s.value > addr
                    && !s.name.starts_with("__rl_")
                    && !s.name.is_empty()
            })
            .map(|s| s.value - addr)
            .min()
            // the last function: up to the end of the code
            .unwrap_or((text_sec.addr + text_sec.size).saturating_sub(addr));
    }
    let mut labels = BTreeMap::new();
    for s in &e.symbols {
        if s.shndx == 0 || s.name.is_empty() {
            continue;
        }
        let name = match s.name.strip_prefix("__rl_") {
            Some(r) => format!(".{r}"),
            None => s.name.clone(),
        };
        if s.value >= addr && s.value < addr + size.max(4) {
            labels.entry(name).or_insert(s.value);
        }
    }
    // Calls and tail calls to functions the source defines (not the link's stubs), transitively:
    // AArch64 `bl`/`b`, RV64 `jal` (any link register). Their code runs as part of the function
    // (the checker follows a `jal`/`bl` and the return to its constant link address).
    let mut callees: Vec<(u64, u64, String)> = Vec::new();
    let is_a64 = target_of(&text) == Some(nocompiler_typed::target::Target::Aarch64);
    {
        let defined = |n: &str| {
            text.lines()
                .any(|l| l.trim_start().strip_prefix(n) == Some(":"))
        };
        let mut todo = vec![(addr, size)];
        while let Some((a, n)) = todo.pop() {
            let lo = ((a - text_sec.addr) / 4) as usize;
            let hi = (lo + (n / 4) as usize).min(words.len());
            for (k, &w) in words.iter().enumerate().take(hi).skip(lo.min(hi)) {
                let off = if is_a64 {
                    if w & 0x7c00_0000 != 0x1400_0000 {
                        continue; // not `b`/`bl`
                    }
                    let imm = (w & 0x03ff_ffff) as i64;
                    (if imm & 0x0200_0000 != 0 {
                        imm - 0x0400_0000
                    } else {
                        imm
                    }) * 4
                } else if w & 0x7f == 0x17 && k + 1 < hi {
                    // `auipc rX, hi; jalr rd, lo(rX)` (`call`/`tail`): target relative to the auipc
                    let j = words[k + 1];
                    let rx = (w >> 7) & 0x1f;
                    if j & 0x707f != 0x67 || (j >> 15) & 0x1f != rx || rx == 0 {
                        continue;
                    }
                    let hi20 = (w & 0xffff_f000) as i32 as i64;
                    let lo12 = ((j as i32) >> 20) as i64;
                    hi20 + lo12
                } else {
                    if w & 0x7f != 0x6f {
                        continue; // not `jal`
                    }
                    let imm = (((w >> 31) & 1) << 20)
                        | (((w >> 21) & 0x3ff) << 1)
                        | (((w >> 20) & 1) << 11)
                        | (((w >> 12) & 0xff) << 12);
                    let imm = imm as i64;
                    if imm & 0x10_0000 != 0 {
                        imm - 0x20_0000
                    } else {
                        imm
                    }
                };
                let t = (text_sec.addr + 4 * k as u64).wrapping_add(off as u64);
                if t >= addr && t < addr + size || callees.iter().any(|c| t >= c.0 && t < c.0 + c.1)
                {
                    continue;
                }
                // (not a mapping symbol `$x` at the same address)
                if let Some(cs) = e.symbols.iter().find(|s| {
                    s.shndx == text_idx
                        && s.value == t
                        && !s.name.is_empty()
                        && !s.name.starts_with("__rl_")
                        && !s.name.starts_with('$')
                        && defined(&s.name)
                }) {
                    let cn = size_of(cs.value, cs.size);
                    callees.push((cs.value, cn, cs.name.clone()));
                    todo.push((cs.value, cn));
                }
            }
        }
    }
    let is_signed = signed(&text, &f);
    let mut export = None;
    if is_signed {
        if let Err(missing) = typed_command() {
            eprintln!(
                "warning: {src} has a signature for {f} but {missing} is missing (cargo build --release -p nocompiler-typed); \
                 treating it as untyped"
            );
        } else if let Ok(mut ck) = typed_command() {
            let exp = tmp.join(format!("{tag}.export.lean"));
            // the AArch64 checker reads the source as written (the extra `__rl_` labels
            // would start new functions there); the image is the same either way
            let checked = if nocompiler_typed::target::Target::detect(&text)
                == Some(nocompiler_typed::target::Target::Aarch64)
            {
                PathBuf::from(&src)
            } else {
                local.clone()
            };
            match std::fs::remove_file(&exp) {
                Ok(()) => {}
                Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
                Err(e) => return Err(format!("{}: {e}", exp.display())),
            }
            let check = ck
                .arg("check")
                .arg(&checked)
                .arg("--export-lean")
                .arg(&exp)
                .arg("--image")
                .arg(&elf)
                .output();
            if let Ok(body) = std::fs::read_to_string(&exp) {
                let ident: String = f
                    .chars()
                    .map(|c| {
                        if c.is_ascii_alphanumeric() || c == '_' {
                            c
                        } else {
                            '_'
                        }
                    })
                    .collect();
                if body
                    .lines()
                    .any(|l| l.starts_with(&format!("def fn_{ident} : Fn")))
                {
                    let ns = body
                        .lines()
                        .find_map(|l| l.strip_prefix("namespace ").map(|n| n.trim().to_string()))
                        .unwrap_or_default();
                    let t: String = body
                        .lines()
                        .map(|l| if l.starts_with("import ") { "" } else { l })
                        .collect::<Vec<_>>()
                        .join("\n");
                    export = Some((t, ns, ident));
                }
            }
            if export.is_none()
                && let Ok(check) = check
            {
                for stream in [&check.stdout, &check.stderr] {
                    for line in String::from_utf8_lossy(stream).lines() {
                        eprintln!("typed {tag}: {line}");
                    }
                }
            }
        }
    }
    Ok(Side {
        src,
        func: f,
        base: text_sec.addr,
        words,
        halfwords: Vec::new(),
        thumb_dsp: false,
        entry: addr,
        size,
        elf: elf.to_string_lossy().into_owned(),
        elf_sha256: format!("{:x}", Sha256::digest(&bytes)),
        labels,
        callees,
        export,
        signed: is_signed,
    })
}

/// Link the object (entry `_start` if the file defines it) with a stub `ret` for every symbol it
/// leaves undefined.
pub(crate) fn link(
    text: &str,
    obj: &Path,
    elf: &Path,
    tmp: &Path,
    stem: &str,
) -> Result<(), String> {
    let entry: Vec<&str> = if text.lines().any(|l| l.starts_with("_start:")) {
        vec!["-e", "_start"]
    } else {
        vec!["--entry=0"]
    };
    let ob = std::fs::read(obj).map_err(|e| e.to_string())?;
    let is_thumb_obj = ob.get(4) == Some(&1) && ob.get(18..20) == Some(&[40, 0]);
    let undef: Vec<String> = if is_thumb_obj {
        crate::deploy::elf32_undef_symbols(&ob)?
    } else {
        let o = nocompiler_rv::elf::Elf::parse(&ob).map_err(|e| e.to_string())?;
        let mut u: Vec<String> = o
            .symbols
            .iter()
            .filter(|s| s.shndx == 0 && !s.name.is_empty() && !s.name.starts_with('.'))
            .map(|s| s.name.clone())
            .collect();
        u.sort();
        u.dedup();
        u
    };
    let mut objs = vec![obj.to_path_buf()];
    if !undef.is_empty() {
        let stub_s = tmp.join(format!("{stem}.stubs.s"));
        let mut s = if is_thumb_obj {
            String::from("    .syntax unified\n    .thumb\n    .text\n")
        } else {
            String::from("    .text\n")
        };
        for u in &undef {
            if is_thumb_obj {
                s.push_str(&format!(
                    "    .p2align 1\n    .globl {u}\n    .thumb_func\n    .type {u},%function\n{u}:\n    bx lr\n"
                ));
            } else {
                s.push_str(&format!(
                    "    .p2align 2\n    .globl {u}\n    .type {u},@function\n{u}:\n    ret\n"
                ));
            }
        }
        std::fs::write(&stub_s, s).map_err(|e| e.to_string())?;
        let stub_o = tmp.join(format!("{stem}.stubs.o"));
        if run(Command::new(clang())
            .args(cflags_for(text))
            .arg(&stub_s)
            .arg("-o")
            .arg(&stub_o))?
        .status
        .success()
        {
            objs.push(stub_o);
        }
    }
    let r = run(Command::new(ld_lld())
        .args(&entry)
        .args(ldflags_for(text))
        .arg("--unresolved-symbols=ignore-all")
        .arg("-o")
        .arg(elf)
        .args(&objs))?;
    if !r.status.success() || !elf.exists() {
        return Err(format!(
            "link failed\n{}",
            String::from_utf8_lossy(&r.stderr)
        ));
    }
    Ok(())
}

pub(crate) const RET: u32 = 0x0000_8067; // jalr x0, 0(ra)

/// No branch or jump in the function but `ret` (the DAG checker's fragment).
pub fn straight(s: &Side) -> bool {
    let lo = ((s.entry - s.base) / 4) as usize;
    let hi = (lo + (s.size / 4) as usize).min(s.words.len());
    s.words[lo.min(hi)..hi]
        .iter()
        .all(|&w| !(matches!(w & 0x7f, 0x63 | 0x6f) || ((w & 0x7f) == 0x67 && w != RET)))
}
