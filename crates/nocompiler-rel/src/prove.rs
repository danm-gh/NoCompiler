//! `nocompiler-rel prove LEFT.s[:fn] RIGHT.s[:fn] [flags]`: prove two RISC-V functions
//! equivalent in Lean (`nocompiler equiv prove`; docs/typed/relational.md). One line of JSON:
//! the verdict, the proof status, and how it was reached.
//!
//! * `--bv`: loop-free functions with branches, by symbolic execution and `bv_decide`
//!   (`Rel/BvEquiv.lean`).
//! * Straight-line pairs: the shared-graph checker (`Rel/Dag.lean`, `dag_sound`), then the
//!   normalizing one with the lemmas of `--lemmas` (`Rel/DagN*.lean`, `dagN_sound`). A lemma without
//!   a named Lean proof is tried with `bv_decide`, then `omega`; else a `sorry` slot file is written.
//! * Anything else: the general (path-based) checker with certificates, given (`--cert`) or
//!   inferred. `--sides` prints the sides built here (`"sides"`) instead, with exit code 3.
//!
//! Nothing here is trusted: each verdict is a Lean theorem whose axioms are checked, or a
//! rejection. Each Lean job runs under a memory cap (`REL_MEM`, default 8G) in its own
//! systemd scope, one at a time.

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

use crate::{rules, sigpre};

/// The repository root (this crate is crates/nocompiler-rel).
/// The memory-safety checker's command line: `nocompiler safe` when this is the unified
/// `nocompiler` (no other binary needed), else the `nocompiler-typed` binary
/// (`NOCOMPILER_TYPED`, or next to this one). The error names what is missing.
pub(crate) fn typed_command() -> Result<Command, String> {
    let me = std::env::current_exe().map_err(|e| e.to_string())?;
    let name = me
        .file_name()
        .map(|n| n.to_string_lossy().into_owned())
        .unwrap_or_default();
    if !name.starts_with("nocompiler-rel") {
        let mut c = Command::new(&me);
        c.arg("safe");
        return Ok(c);
    }
    let ck = checker();
    if ck.exists() {
        Ok(Command::new(ck))
    } else {
        Err(ck.display().to_string())
    }
}

/// This program, for one of its own subcommands: `nocompiler-rel SUB` when run as that binary,
/// `nocompiler equiv SUB` when run as the unified `nocompiler`.
pub fn self_command(sub: &str) -> Result<Command, String> {
    let me = std::env::current_exe().map_err(|e| e.to_string())?;
    let name = me
        .file_name()
        .map(|n| n.to_string_lossy().into_owned())
        .unwrap_or_default();
    let mut cmd = Command::new(&me);
    if !name.starts_with("nocompiler-rel") {
        cmd.arg("equiv");
    }
    cmd.arg(sub);
    Ok(cmd)
}

/// The source tree: `NOCOMPILER_ROOT`, else the checkout this binary was built from. A released
/// or `cargo install`ed binary was built somewhere that does not exist here, so a path that does
/// not canonicalize is returned as it is rather than unwrapped; its callers only join onto it
/// and strip it as a prefix.
pub(crate) fn root() -> PathBuf {
    if let Some(r) = std::env::var_os("NOCOMPILER_ROOT") {
        return r.into();
    }
    let built_in = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    built_in.canonicalize().unwrap_or(built_in)
}

pub(crate) fn lean_dir() -> PathBuf {
    nocompiler_typed::prove::default_lean_dir()
}

/// Settings given as flags (`--mem 8G` sets `REL_MEM`); they take precedence over the
/// environment.
static SETTINGS: std::sync::Mutex<BTreeMap<String, String>> =
    std::sync::Mutex::new(BTreeMap::new());

/// The setting `k`: a flag's value, else the environment variable `k`, else `d`.
pub(crate) fn env_or(k: &str, d: &str) -> String {
    if let Some(v) = SETTINGS.lock().ok().and_then(|s| s.get(k).cloned()) {
        return v;
    }
    std::env::var(k).unwrap_or_else(|_| d.to_string())
}

pub(crate) fn set_setting(k: &str, v: String) {
    if let Ok(mut s) = SETTINGS.lock() {
        s.insert(k.to_string(), v);
    }
}

/// The flags for settings, and the variables they set.
const SETTING_FLAGS: [(&str, &str); 6] = [
    ("--mem", "REL_MEM"),
    ("--timeout", "REL_TIMEOUT"),
    ("--safe-secs", "REL_SAFE_SECS"),
    ("--sat-secs", "REL_SAT_SECS"),
    ("--bv-secs", "REL_BV_SECS"),
    ("--lemma-secs", "REL_LEMMA_SECS"),
];

pub(crate) fn which(p: &str) -> Option<PathBuf> {
    std::env::var_os("PATH").and_then(|ps| {
        std::env::split_paths(&ps)
            .map(|d| d.join(p))
            .find(|f| f.is_file())
    })
}

// ---------------------------------------------------------------------------------------------
// Options

#[derive(Default, Debug, Clone)]
pub struct Opts {
    pub left: String,
    pub right: String,
    pub outs: String,
    pub zone: Option<u64>,
    /// `--entry-zone N`: the right function may start with different memory in the `N` bytes below
    /// `sp` (`Cert.entryZone`; typed pairs, `--kernel`: also `total_equiv_left_zone`).
    pub entry_zone: u64,
    pub pre: Vec<String>,
    pub sext: String,
    pub range: Vec<String>,
    pub region: Vec<String>,
    pub keep: Option<String>,
    pub lemmas: Option<String>,
    /// `--goal-secs N`: report each goal of the path checker still undecided after `N` seconds
    /// (as a goal to prove by hand; 0: off). Default 60.
    pub goal_secs: Option<u64>,
    /// `--goal-rounds N`: after a rejection with an open goal, assume the goal and check again,
    /// up to `N` times (collects the goals to prove by hand). Default 0.
    pub goal_rounds: u32,
    pub kernel: bool,
    pub no_dag: bool,
    pub dag: bool,
    pub bv: bool,
    pub cert: Option<String>,
    pub prove: bool,
    /// Explicit inference override ("rust" or "lean"). Empty uses the target default.
    pub infer: String,
    pub paths: bool,
    pub no_sty: bool,
    pub no_cap: bool,
    /// Print both sides (images, labels) instead of running the general checker.
    pub sides: bool,
    /// `--target riscv64|aarch64`: what the sides must be (else taken from the linked ELF).
    pub target: Option<String>,
    replacement: bool,
    pub(crate) require_typed: bool,
}

const USAGE: &str = "usage: nocompiler-rel prove LEFT.s[:fn] RIGHT.s[:fn] [--outs a0,a1] [--zone N] [--entry-zone N] \
[--pre TM] [--sext a0,a1] [--range REG:LO:HI] [--region REG:OFF:LEN] [--lemmas FILE.lem] [--goal-secs N] [--goal-rounds N] [--bv] [--dag] \
[--no-dag] [--infer rust|lean] [--kernel] [--require-typed] [--keep DIR] [--cert FILE] [--prove] [--sides] [--target riscv64|aarch64]\n  limits (default: the environment variable, else the default): --mem 8G (REL_MEM), --timeout S (REL_TIMEOUT, 3600),\n  --safe-secs S (REL_SAFE_SECS, 180), --sat-secs S (REL_SAT_SECS, 300), --bv-secs S (REL_BV_SECS, 1200), --lemma-secs S (REL_LEMMA_SECS, 300)";

/// Parse the flags of `prove` (and `verify`).
pub fn parse_args(args: &[String]) -> Result<Opts, String> {
    let mut o = Opts {
        outs: "a0".into(),
        ..Default::default()
    };
    let mut pos = Vec::new();
    let mut i = 0;
    while i < args.len() {
        let a = args[i].as_str();
        let (flag, inline) = match a.split_once('=') {
            Some((f, v)) if f.starts_with("--") => (f, Some(v.to_string())),
            _ => (a, None),
        };
        let mut val = || -> Result<String, String> {
            if let Some(v) = inline.clone() {
                return Ok(v);
            }
            i += 1;
            args.get(i).cloned().ok_or(format!("{flag} needs a value"))
        };
        match flag {
            "--outs" => o.outs = val()?,
            "--zone" => o.zone = Some(val()?.parse().map_err(|e| format!("--zone: {e}"))?),
            "--entry-zone" => {
                o.entry_zone = val()?.parse().map_err(|e| format!("--entry-zone: {e}"))?
            }
            "--pre" => o.pre.push(val()?),
            "--sext" => o.sext = val()?,
            "--range" => o.range.push(val()?),
            "--region" => o.region.push(val()?),
            "--keep" => o.keep = Some(val()?),
            // (`--hand`: the earlier name of the goals' file)
            "--lemmas" | "--hand" => o.lemmas = Some(val()?),
            "--goal-secs" => {
                o.goal_secs = Some(val()?.parse().map_err(|e| format!("--goal-secs: {e}"))?)
            }
            "--goal-rounds" => {
                o.goal_rounds = val()?.parse().map_err(|e| format!("--goal-rounds: {e}"))?
            }
            "--cert" => o.cert = Some(val()?),
            "--infer" => {
                let v = val()?;
                if v != "rust" && v != "lean" {
                    return Err(format!("--infer: rust or lean, not {v}"));
                }
                o.infer = v;
            }
            "--kernel" => o.kernel = true,
            "--require-typed" => o.require_typed = true,
            "--no-dag" => o.no_dag = true,
            "--dag" => o.dag = true,
            "--bv" => o.bv = true,
            "--prove" => o.prove = true,
            "--paths" => o.paths = true,
            "--no-sty" => o.no_sty = true,
            "--no-cap" => o.no_cap = true,
            "--sides" => o.sides = true,
            "--target" => {
                let v = val()?;
                let v = match v.as_str() {
                    "aarch64" | "arm64" | "aarch64-unknown-elf" => "aarch64",
                    "riscv64" | "riscv" | "riscv64-unknown-elf" => "riscv64",
                    _ => return Err(format!("--target: riscv64 or aarch64, not {v}")),
                };
                set_setting("REL_TARGET", v.into());
                o.target = Some(v.into());
            }
            f if SETTING_FLAGS.iter().any(|(n, _)| *n == f) => {
                let var = SETTING_FLAGS
                    .iter()
                    .find(|(n, _)| *n == f)
                    .map(|x| x.1)
                    .unwrap_or("");
                set_setting(var, val()?);
            }
            "-h" | "--help" => return Err(USAGE.into()),
            f if f.starts_with("--") => return Err(format!("unknown flag {f}\n{USAGE}")),
            _ => pos.push(a.to_string()),
        }
        i += 1;
    }
    if pos.len() != 2 {
        return Err(USAGE.into());
    }
    o.left = pos[0].clone();
    o.right = pos[1].clone();
    Ok(o)
}

/// A register by ABI name or `xN`.
pub fn reg(name: &str) -> Result<u8, String> {
    let n = name.trim();
    let r = match n {
        "zero" => 0,
        "ra" => 1,
        "sp" => 2,
        "gp" => 3,
        "tp" => 4,
        "t0" => 5,
        "t1" => 6,
        "t2" => 7,
        "s0" | "fp" => 8,
        "s1" => 9,
        _ => {
            let num = |p: &str| n.strip_prefix(p).and_then(|d| d.parse::<u8>().ok());
            if let Some(k) = num("a").filter(|k| *k < 8) {
                10 + k
            } else if let Some(k) = num("s").filter(|k| (2..12).contains(k)) {
                16 + k
            } else if let Some(k) = num("t").filter(|k| (3..7).contains(k)) {
                25 + k
            } else if let Some(k) = num("x").filter(|k| *k < 32) {
                k
            } else {
                return Err(format!("unknown register {n}"));
            }
        }
    };
    Ok(r)
}

fn int0(s: &str) -> Result<i128, String> {
    let s = s.trim();
    let (neg, b) = match s.strip_prefix('-') {
        Some(r) => (true, r),
        None => (false, s),
    };
    let v = if let Some(h) = b.strip_prefix("0x").or(b.strip_prefix("0X")) {
        i128::from_str_radix(h, 16)
    } else {
        b.parse::<i128>()
    }
    .map_err(|e| format!("{s}: {e}"))?;
    Ok(if neg { -v } else { v })
}

/// `REG:OFF:LEN` as a Lean region `(reg, off, len)`.
pub fn region(text: &str) -> Result<String, String> {
    let p: Vec<&str> = text.split(':').collect();
    if p.len() != 3 {
        return Err(format!("{text}: REG:OFF:LEN expected"));
    }
    // no permission given: writable (every pair disjoint, as before the flag)
    Ok(format!(
        "({}, {}, {}, true)",
        reg(p[0])?,
        int0(p[1])?,
        int0(p[2])?
    ))
}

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
fn target_of(text: &str) -> Option<nocompiler_typed::target::Target> {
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

fn checker() -> PathBuf {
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
fn default_fn(text: &str) -> Option<String> {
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
fn signed(text: &str, f: &str) -> bool {
    text.lines().any(|l| {
        l.trim_start().strip_prefix("#:").is_some_and(|r| {
            let ws: Vec<&str> = r.split_whitespace().collect();
            ws.windows(2).any(|w| w[0] == "fn" && w[1] == f)
        })
    })
}

fn source_spec(spec: &str) -> (String, Option<String>) {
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
            ck.arg("check")
                .arg(&checked)
                .arg("--export-lean")
                .arg(&exp)
                .arg("--image")
                .arg(&elf);
            // `REL_EXPORT_REJECTED=1` (l4 with a hand-written region proof): the definitions of
            // a function the typed checker rejects too; its `Fn.check` stays false.
            if env_or("REL_EXPORT_REJECTED", "") == "1" {
                ck.arg("--export-rejected");
            }
            let check = ck.output();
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

const RET: u32 = 0x0000_8067; // jalr x0, 0(ra)

/// No branch or jump in the function but `ret` (the DAG checker's fragment).
pub fn straight(s: &Side) -> bool {
    let lo = ((s.entry - s.base) / 4) as usize;
    let hi = (lo + (s.size / 4) as usize).min(s.words.len());
    s.words[lo.min(hi)..hi]
        .iter()
        .all(|&w| !(matches!(w & 0x7f, 0x63 | 0x6f) || ((w & 0x7f) == 0x67 && w != RET)))
}

// ---------------------------------------------------------------------------------------------
// Lean modules

pub(crate) fn code_def(name: &str, s: &Side, typed: bool) -> String {
    let ws: Vec<String> = s.words.iter().map(|w| format!("0x{w:08x}#32")).collect();
    let dom = if typed {
        format!(
            "def D{name} : Dom := [(fn{name}.entry, 4 * fn{name}.size)]\ndef e{name} : Word := fn{name}.entry\n"
        )
    } else {
        // the function and the functions it calls (run as part of it)
        let mut dom = vec![format!("(0x{:x}, {})", s.entry, s.size)];
        dom.extend(s.callees.iter().map(|c| format!("(0x{:x}, {})", c.0, c.1)));
        format!(
            "def D{name} : Dom := [{}]\ndef e{name} : Word := 0x{:x}\n",
            dom.join(", "),
            s.entry
        )
    };
    format!(
        "def code{name} : Code := ⟨0x{:x}#64, #[{}]⟩\n{dom}",
        s.base,
        ws.join(", ")
    )
}

/// The module header: imports, the typed exports, `codeL DL eL codeR DR eR`.
pub fn header(l: &Side, r: &Side, typed: bool, import: &str) -> String {
    let mut parts = vec![format!("import {import}")];
    if typed {
        parts.push("import NoCompiler.Typed.Sound.Main".into());
    }
    parts.push("set_option maxRecDepth 200000".into());
    parts.push("set_option maxHeartbeats 0".into());
    if typed {
        for s in [l, r] {
            if let Some((t, _, _)) = &s.export {
                parts.push(t.clone());
            }
        }
    }
    parts.extend([
        "namespace RelCheck".into(),
        "open NoCompiler NoCompiler.Rel".into(),
        String::new(),
    ]);
    if typed {
        let (_, nl, il) = l.export.as_ref().unwrap();
        let (_, nr, ir) = r.export.as_ref().unwrap();
        parts.push(format!("open {nl} in\ndef sigL : Typed.Sig := sig_{il}"));
        parts.push(format!("open {nl} in\ndef fnL : Typed.Fn := fn_{il}"));
        parts.push(format!("open {nr} in\ndef sigR : Typed.Sig := sig_{ir}"));
        parts.push(format!("open {nr} in\ndef fnR : Typed.Fn := fn_{ir}"));
    }
    parts.push(code_def("L", l, typed));
    parts.push(code_def("R", r, typed));
    parts.join("\n") + "\n"
}

/// Run a relational Lean job with the existing per-path deadlines.
pub(crate) fn run_lean(path: &Path, native: bool, secs: Option<u64>) -> Run {
    run_lean_with_mem(path, native, secs, false)
}

fn run_lean_with_mem(path: &Path, native: bool, secs: Option<u64>, replacement: bool) -> Run {
    let memory = env_or("REL_MEM", if replacement { "4G" } else { "8G" });
    let wall = secs.map_or_else(
        || env_or("REL_TIMEOUT", "3600").parse().unwrap_or(3600),
        |secs| secs.saturating_add(60),
    );
    lean_runtime::run(
        &lean_dir(),
        path,
        if native { Mode::Build } else { Mode::Env },
        Limits {
            wall_secs: (wall != 0).then_some(wall),
            scope_secs: Some(secs.unwrap_or(wall)).filter(|&s| s != 0),
            memory: Some(&memory),
            ..Limits::default()
        },
    )
}

fn replacement_lean_failure(run: &Run) -> Option<&'static str> {
    match run.completion {
        Completion::Timeout | Completion::MemoryLimit | Completion::Stopped => {
            Some("resource-limit")
        }
        Completion::SpawnFailure => Some("tool-error"),
        _ => None,
    }
}

/// Record failure of theorem replay after the relational checker accepted.
pub(crate) fn record_proof_failure(
    res: &mut Map<String, Value>,
    run: &Run,
    audit: Option<&[String]>,
) -> u8 {
    let (reason, code) = match run.completion {
        Completion::Timeout => ("timeout", 5),
        Completion::MemoryLimit => ("memory-limit", 5),
        Completion::Stopped => ("stopped", 5),
        Completion::SpawnFailure => ("spawn-failure", 6),
        Completion::Failed => ("lean-error", 1),
        Completion::Success if audit.is_none() => ("missing-axiom-audit", 1),
        Completion::Success => ("theorem-not-established", 1),
    };
    res.insert("checker_verdict".into(), json!("accept"));
    res.insert("verdict".into(), json!("not-proved"));
    res.insert(
        "proof_failure".into(),
        json!({ "stage": "theorem", "reason": reason }),
    );
    if !res.contains_key("error") {
        let diagnostic = lean_diagnostic(&run.out).trim();
        if !diagnostic.is_empty() && !run.success() {
            res.insert("error".into(), json!(diagnostic));
        }
    }
    code
}

pub(crate) fn errors(out: &str) -> Vec<String> {
    out.lines()
        .filter(|l| {
            // `FILE:LINE:COL: error`
            l.split(": error").next().is_some_and(|pre| {
                pre != *l && pre.rsplit(':').take(2).all(|n| n.parse::<u64>().is_ok())
            })
        })
        .map(String::from)
        .collect()
}

/// The first Lean error, or a bounded UTF-8 suffix when no error line was printed.
pub(crate) fn lean_diagnostic(out: &str) -> &str {
    out.lines()
        .find(|line| line.contains("error"))
        .unwrap_or_else(|| {
            let mut start = out.len().saturating_sub(2000);
            while !out.is_char_boundary(start) {
                start += 1;
            }
            &out[start..]
        })
}

pub(crate) const PARTIAL_EQUIV: &str = "RelCheck.partial_equiv";
pub(crate) const TOTAL_EQUIV: &str = "RelCheck.total_equiv";
pub(crate) const TOTAL_EQUIV_LEFT: &str = "RelCheck.total_equiv_left";

pub(crate) fn relational_policy(kernel: bool) -> AxiomPolicy<'static> {
    if kernel {
        AxiomPolicy::Kernel
    } else {
        AxiomPolicy::Native(&["native_decide"])
    }
}

fn write(p: &Path, s: &str) -> Result<(), String> {
    std::fs::write(p, s).map_err(|e| format!("{}: {e}", p.display()))
}

// ---------------------------------------------------------------------------------------------
// The precondition from the signature

fn sig_of(s: &Side) -> Option<sigpre::SigPre> {
    if !s.signed {
        return None;
    }
    let text = std::fs::read_to_string(&s.src).ok()?;
    sigpre::from_asm(&text, Some(&s.func)).ok()
}

/// The signature's byte capabilities as DAG regions, with their write permission (two read-only
/// regions may alias), and whether more than one is read-only.
fn sig_regions(s: &Side) -> Option<(Vec<String>, bool)> {
    let p = sig_of(s)?;
    let regs = p
        .regions
        .iter()
        .map(|(r, o, n, w)| format!("({r}, {}, {n}, {w})", *o as i64))
        .collect();
    Some((regs, p.regions.iter().filter(|c| !c.3).count() > 1))
}

/// The stack zone as a DAG region (writable).
fn stack_region(zone: u64) -> String {
    format!("(2, -{zone}, {zone}, true)")
}

/// Both sides have a typed export, so the shared-graph theorems can be stated under the
/// signatures (`Rel.DagSig`): both functions memory safe, terminating, and equivalent.
fn typed_pair(l: &Side, r: &Side) -> bool {
    l.export.is_some() && r.export.is_some()
}

/// The typed exports are small enough for the Lean type checks within the budget (the export of
/// a few-hundred-instruction function runs to megabytes, and its check takes too long).
const SAFE_EXPORT_MAX: usize = 1_000_000;

fn safe_size_ok(l: &Side, r: &Side, res: &mut Map<String, Value>) -> bool {
    let n: usize = [l, r]
        .iter()
        .filter_map(|s| s.export.as_ref().map(|e| e.0.len()))
        .sum();
    if n > SAFE_EXPORT_MAX {
        res.insert(
            "safe_note".into(),
            json!(format!(
                "typed exports of {n} bytes: the Lean type checks are skipped (limit {SAFE_EXPORT_MAX}); the theorem shows equivalence only"
            )),
        );
        return false;
    }
    true
}

/// Seconds for the attempt at the theorem under the signatures (`REL_SAFE_SECS`, default 180).
fn safe_secs() -> u64 {
    env_or("REL_SAFE_SECS", "180").parse().unwrap_or(180)
}

/// Both sides carry a signature, but the memory-safety checker rejected one of them (no typed
/// export): say so, since the theorem then shows equivalence only.
fn note_unsafe(l: &Side, r: &Side, res: &mut Map<String, Value>) {
    if typed_pair(l, r) || sig_of(l).is_none() || sig_of(r).is_none() {
        return;
    }
    let who: Vec<&str> = [("left", l), ("right", r)]
        .iter()
        .filter(|(_, s)| s.export.is_none())
        .map(|(w, _)| *w)
        .collect();
    res.insert("safe".into(), json!(false));
    res.insert(
        "safe_error".into(),
        json!(format!(
            "the memory-safety checker rejects the {} function; the theorem shows equivalence only",
            who.join(" and ")
        )),
    );
}

/// The theorems that turn a shared-graph check into total equivalence under the signatures.
/// `n`: the normalizing checker (with rules and input bounds).
fn safe_thms(n: bool) -> String {
    let (extra, call) = if n {
        (
            "theorem inputs_ok : C.inputs.all (DagSig.sigInputOk fnL.sig) = true := by native_decide\n",
            "DagSig.dagN_equiv_of_typed chkL chkR rfl rfl (by decide) (by decide) rules_valid dagN_ok reg_ok inputs_ok",
        )
    } else {
        (
            "",
            "DagSig.dag_equiv_of_typed chkL chkR rfl rfl (by decide) (by decide) dag_ok reg_ok",
        )
    };
    format!(
        "
theorem chkL : fnL.check codeL = true := by native_decide
theorem chkR : fnR.check codeR = true := by native_decide
theorem reg_ok : DagSig.sigRegionsOk fnL.sig C.regions = true := by native_decide
{extra}
/-- Both functions finish, meet their signatures (so both are memory safe), and agree on what
    the caller observes. -/
theorem total_equiv (T : Typed.TokEnv) (s : State) (a b : Typed.Val × Typed.TokFp)
    (heL : Entry DL eL s) (hpL : fnL.sig.Pre T a.1 a.2 s)
    (heR : Entry DR eR (s.setPc eR)) (hpR : fnR.sig.Pre T b.1 b.2 (s.setPc eR)) :
    (∃ sL sR, Run codeL DL s sL ∧ Run codeR DR (s.setPc eR) sR) ∧
    (∀ sL, Run codeL DL s sL → (fnL.sig.spec T).Done a s sL) ∧
    (∀ sR, Run codeR DR (s.setPc eR) sR → (fnR.sig.spec T).Done b (s.setPc eR) sR) ∧
    (∀ sL sR, Run codeL DL s sL → Run codeR DR (s.setPc eR) sR → (⟨C.outs, C.zone⟩ : Obs).Eq s sL sR) :=
  {call} s a b heL hpL heR hpR
"
    )
}

/// The signature's input ranges as DagN `Inputs` entries.
fn sig_inputs(s: &Side) -> Vec<String> {
    let Some(p) = sig_of(s) else { return vec![] };
    let mut b: Vec<_> = p.bounds.iter().collect();
    b.sort();
    b.iter()
        .map(|((r, o), m)| format!("({r}, {o}#64, {m})"))
        .collect()
}

// ---------------------------------------------------------------------------------------------
// The shared-graph checker (`Rel.Dag`)

fn prove_dag(
    o: &Opts,
    l: &Side,
    r: &Side,
    outs: &str,
    zone: u64,
    tmp: &Path,
    res: &mut Map<String, Value>,
) -> Result<bool, String> {
    let mut regs: Vec<String> = o
        .region
        .iter()
        .map(|x| region(x))
        .collect::<Result<_, _>>()?;
    note_unsafe(l, r, res);
    let mut from_sig = false;
    if o.region.is_empty() {
        if let Some((rg, _)) = sig_regions(l) {
            regs = rg;
            from_sig = true;
            res.insert("regions_from".into(), json!("signature"));
        }
    }
    if zone > 0 {
        regs.push(stack_region(zone));
    }
    let dec = if o.kernel {
        "decide +kernel"
    } else {
        "native_decide"
    };
    // typed pair, regions from the signature: first the theorem under the signatures (both
    // memory safe and equivalent), else the plain one
    let safe_try = typed_pair(l, r) && from_sig && !o.kernel && safe_size_ok(l, r, res);
    for safe in if safe_try {
        vec![true, false]
    } else {
        vec![false]
    } {
        let import = if safe {
            "NoCompiler.Rel.DagSig"
        } else {
            "NoCompiler.Rel.DagSound"
        };
        let mut body = header(l, r, safe, import)
            + &format!(
                "open NoCompiler.Rel.Dag

def C : DagCert := {{ outs := {outs}, zone := {zone}, regions := [{}] }}

theorem dag_ok : dagCheck codeL DL eL codeR DR eR C = true := by {dec}

/-- Any two finished runs from the same entry state, where the regions are disjoint (pairs with
    a writable member), end observably equal (results `outs`, memory outside the stack zone). -/
theorem partial_equiv : PartialEquiv codeL DL eL codeR DR eR (RegionsOk C.regions) ⟨C.outs, C.zone⟩ :=
  dag_sound dag_ok
",
                regs.join(", ")
            );
        if safe {
            body += &safe_thms(false);
        }
        body += "end RelCheck\n";
        let f = tmp.join(if safe { "DagSafe.lean" } else { "Dag.lean" });
        let theorem = if safe { TOTAL_EQUIV } else { PARTIAL_EQUIV };
        let evidence = Evidence {
            theorem,
            policy: relational_policy(o.kernel),
        };
        write(&f, &evidence.module(&body))?;
        let lr = run_lean(&f, !o.kernel, if safe { Some(safe_secs()) } else { None });
        let errs = errors(&lr.out);
        let axs = evidence.report(&lr).filter(|a| !a.is_empty());
        let good = evidence.accepts(&lr, axs.as_deref()) && errs.is_empty();
        res.insert(
            if safe { "safe_seconds" } else { "dag_seconds" }.into(),
            json!(lr.secs),
        );
        if safe && !good {
            // not both type-checked (or the regions are not the signature's): the plain theorem
            res.insert("safe".into(), json!(false));
            if let Some(e) = errs.first() {
                res.insert("safe_error".into(), json!(e));
            }
            continue;
        }
        res.insert("dag".into(), json!(if good { "proved" } else { "failed" }));
        if good {
            res.insert(
                "proof".into(),
                json!(if safe { "total" } else { "partial" }),
            );
            if safe {
                res.insert("safe".into(), json!(true));
            }
            res.insert(
                "mode".into(),
                json!(if o.kernel { "kernel" } else { "native" }),
            );
            res.insert("module".into(), json!(f.to_string_lossy()));
            res.insert(
                "pre".into(),
                json!(if safe {
                    "the left signature (both functions type-checked)".to_string()
                } else {
                    format!("regions disjoint: [{}]", regs.join(", "))
                }),
            );
        } else if let Some(e) = errs.first() {
            res.insert("dag_error".into(), json!(e));
        }
        return Ok(good);
    }
    Ok(false)
}

// ---------------------------------------------------------------------------------------------
// Lemmas: named Lean proofs, else bv_decide / omega, else a sorry slot

const LEMMA_IMPORTS: [&str; 2] = ["import NoCompiler.Machine", "import Std.Tactic.BVDecide"];
const AUTO_TACTICS: [(&str, &str); 2] = [
    (
        "bv_decide",
        "intros\n  try simp only [NoCompiler.mulhUU] at *\n  bv_decide",
    ),
    ("omega", "intros\n  bv_omega"),
];

struct RuleInfo {
    name: String,
    nvars: usize,
    hyps: Vec<(usize, u128)>,
    term: String,
    prop: String,
    named: bool,
}

fn rule_infos(lemmas: &[rules::Lemma]) -> Result<Vec<RuleInfo>, String> {
    lemmas
        .iter()
        .map(|lm| {
            Ok(RuleInfo {
                name: lm.name.clone(),
                nvars: lm.vars.len(),
                hyps: lm.hyps.iter().map(|(v, n)| (*v, *n)).collect(),
                term: rules::lean_rule(lm).map_err(|e| format!("{}: {e}", lm.name))?,
                prop: rules::lean_prop(lm),
                named: lm.proof.is_some(),
            })
        })
        .collect()
}

/// Try each tactic of AUTO_TACTICS on a lemma (REL_LEMMA_SECS seconds each, default 300): the
/// theorem's text and the tactic, or the reasons.
fn auto_lemma(
    name: &str,
    prop: &str,
    tmp: &Path,
) -> Result<Result<(String, String), Vec<String>>, String> {
    auto_prove(
        &format!("RelLemma.{name}"),
        prop,
        &LEMMA_IMPORTS,
        &AUTO_TACTICS,
        AxiomPolicy::Native(&["bv_decide"]),
        &format!("lemma_{name}"),
        tmp,
    )
}

/// The tactics tried on a goal of the path checker (`Rel/HandGoal.lean`): `bv_decide` only for
/// native proofs (its axiom is not the kernel's).
const GOAL_TACTICS: [(&str, &str); 2] = [
    (
        "bv_decide",
        "goal_unfold\n  bv_decide (config := { timeout := 240 })",
    ),
    ("omega", "goal_unfold\n  bv_omega"),
];

/// Try each tactic on `theorem : prop` (REL_LEMMA_SECS seconds each, default 300): the
/// theorem's text and the tactic, or the reasons.
#[allow(clippy::too_many_arguments)]
fn auto_prove(
    theorem: &str,
    prop: &str,
    imports: &[&str],
    tactics: &[(&str, &str)],
    policy: AxiomPolicy<'static>,
    stem: &str,
    tmp: &Path,
) -> Result<Result<(String, String), Vec<String>>, String> {
    let secs: u64 = env_or("REL_LEMMA_SECS", "300").parse().unwrap_or(300);
    let mut why = Vec::new();
    for (tname, tac) in tactics {
        let evidence = Evidence { theorem, policy };
        let thm = format!("theorem {theorem} : {prop} := by\n  {tac}\n");
        let f = tmp.join(format!("{stem}_{tname}.lean"));
        write(
            &f,
            &evidence.module(&format!("{}\nopen NoCompiler\n\n{thm}", imports.join("\n"))),
        )?;
        let lr = run_lean(&f, false, Some(secs));
        let errs: Vec<&str> = lr
            .out
            .lines()
            .filter(|l| l.starts_with("error") || l.contains(": error"))
            .collect();
        let axs = evidence.report(&lr);
        let bad = axs
            .as_ref()
            .map(|a| evidence.policy.unexpected(a))
            .unwrap_or_default();
        if evidence.accepts(&lr, axs.as_deref()) && errs.is_empty() && !lr.out.contains("sorry") {
            return Ok(Ok((thm, tname.to_string())));
        }
        let reason =
            if lr.completion == Completion::Timeout || lr.rc == 143 && lr.secs >= secs as f64 {
                format!("stopped after {secs} s")
            } else if let Some(e) = errs.first() {
                let e = e.split_once("error: ").map(|x| x.1).unwrap_or(e);
                e.chars().take(160).collect()
            } else if !bad.is_empty() {
                format!("axioms {bad:?}")
            } else {
                format!("exit {}", lr.rc)
            };
        why.push(format!("{tname}: {reason}"));
    }
    Ok(Err(why))
}

/// A Lean file with a `sorry` slot per lemma no tactic proved.
fn write_slots(
    lemfile: &str,
    open: &[(String, String, Vec<String>)],
    tmp: &Path,
) -> Result<PathBuf, String> {
    let base = Path::new(lemfile)
        .file_name()
        .unwrap()
        .to_string_lossy()
        .into_owned();
    let stem = Path::new(lemfile)
        .file_stem()
        .unwrap()
        .to_string_lossy()
        .into_owned();
    let f = tmp.join(format!("{stem}.slots.lean"));
    let fname = f.file_name().unwrap().to_string_lossy().into_owned();
    let mut parts = vec![
        LEMMA_IMPORTS.join("\n"),
        String::new(),
        format!("/-! Proof slots for the lemmas of `{base}` that have no Lean proof and"),
        "that `bv_decide` and `omega` did not prove. Replace each `sorry` with a proof, put this"
            .into(),
        format!("file next to `{base}`, and add `(proof lean {fname} NAME)`"),
        "to each lemma; `nocompiler-rel lemmas FILE.lem --lean-check` checks the statements. -/"
            .into(),
        String::new(),
        "open NoCompiler".into(),
        String::new(),
    ];
    for (name, prop, why) in open {
        parts.push(format!("-- {name}: tried {}", why.join("; ")));
        parts.push(format!("theorem {name} : {prop} := by\n  sorry\n"));
    }
    write(&f, &parts.join("\n"))?;
    Ok(f)
}

/// The lemmas' named Lean proofs: imports, the text stating each as `RelLemma.NAME`, the names.
fn lemma_proofs(lemmas: &[rules::Lemma]) -> Result<(Vec<String>, String, Vec<String>), String> {
    let Some(text) = rules::lean_check_file(lemmas)? else {
        return Ok((vec![], String::new(), vec![]));
    };
    let imports = text
        .lines()
        .filter(|l| l.starts_with("import "))
        .map(String::from)
        .collect();
    let body = text
        .lines()
        .filter(|l| !l.starts_with("import ") && !l.starts_with("#print axioms"))
        .collect::<Vec<_>>()
        .join("\n");
    let names = text
        .lines()
        .filter_map(|l| {
            l.strip_prefix("theorem RelLemma.")
                .and_then(|r| r.split_once(" :"))
                .map(|(n, _)| n.to_string())
        })
        .collect();
    Ok((imports, body, names))
}

/// A Lean proof that each rule is valid, from its lemma's theorem `RelLemma.NAME`.
fn rules_valid(rs: &[RuleInfo]) -> String {
    if rs.is_empty() {
        return "theorem rules_valid : ∀ r ∈ rules, r.Valid := by\n  intro r hr; simp [rules] at hr\n".into();
    }
    let cases: Vec<String> = rs
        .iter()
        .map(|r| {
            let args: Vec<String> = (0..r.nvars).map(|i| format!("(env {i})")).collect();
            let hs: Vec<String> = r
                .hyps
                .iter()
                .map(|(v, n)| format!("(h ({v}, {n}) (by simp))"))
                .collect();
            format!(
                "  · intro env h; exact RelLemma.{} {} {}",
                r.name,
                args.join(" "),
                hs.join(" ")
            )
        })
        .collect();
    format!(
        "theorem rules_valid : ∀ r ∈ rules, r.Valid := by\n  intro r hr\n  simp only [rules, List.mem_cons, List.not_mem_nil, or_false] at hr\n  rcases hr with {}\n{}\n",
        vec!["rfl"; rs.len()].join(" | "),
        cases.join("\n")
    )
}

fn load_lemma_file(f: &str) -> Result<Vec<rules::Lemma>, String> {
    let src = std::fs::read_to_string(f).map_err(|e| format!("{f}: {e}"))?;
    let dir = Path::new(f).parent().unwrap_or(Path::new("."));
    let mut lemmas = rules::parse(&src, dir).map_err(|e| format!("{f}: {e}"))?;
    rules::check_lemmas(&mut lemmas);
    Ok(lemmas)
}

/// The normalizing shared-graph checker (`Rel.DagN`) with the rules of `--lemmas`: "proved" (a
/// theorem through `dagN_sound`), "accepted" (the checker accepts; some lemma has no Lean proof),
/// or None.
#[allow(clippy::too_many_arguments)]
fn check_dagn(
    o: &Opts,
    l: &Side,
    r: &Side,
    outs: &str,
    zone: u64,
    regs: &[String],
    tmp: &Path,
    res: &mut Map<String, Value>,
) -> Result<Option<&'static str>, String> {
    // DagN evaluates its checker with native_decide. Leave kernel requests to the path checker.
    if o.kernel {
        return Ok(None);
    }
    note_unsafe(l, r, res);
    let ins = sig_inputs(l);
    let lemmas = match &o.lemmas {
        Some(f) => load_lemma_file(f)?,
        None => vec![],
    };
    let rs = rule_infos(&lemmas)?;
    let proofs = if rs.iter().any(|r| r.named) {
        lemma_proofs(&lemmas)?
    } else {
        (vec![], String::new(), vec![])
    };
    let mut auto = Vec::new();
    let mut open = Vec::new();
    let mut how = Map::new();
    for ri in &rs {
        if proofs.2.contains(&ri.name) {
            how.insert(ri.name.clone(), json!("named Lean proof"));
            continue;
        }
        match auto_lemma(&ri.name, &ri.prop, tmp)? {
            Ok((thm, tac)) => {
                auto.push(thm);
                how.insert(ri.name.clone(), json!(tac));
            }
            Err(why) => {
                open.push((ri.name.clone(), ri.prop.clone(), why));
                how.insert(ri.name.clone(), json!("open"));
            }
        }
    }
    if !rs.is_empty() {
        res.insert("lemma_proofs".into(), Value::Object(how));
    }
    let slots = if open.is_empty() {
        None
    } else {
        Some(write_slots(o.lemmas.as_deref().unwrap(), &open, tmp)?)
    };
    if let Some(s) = &slots {
        res.insert("lemma_slots".into(), json!(s.to_string_lossy()));
    }
    let theorem = open.is_empty();
    let mk_head = |typed: bool, import: &str| -> String {
        let mut head = header(l, r, typed, import);
        if theorem && !rs.is_empty() {
            // the lemmas' proofs go before RelCheck's namespace; their imports at the top
            let mut imps: Vec<String> = Vec::new();
            for i in proofs.0.iter().cloned().chain(if auto.is_empty() {
                vec![]
            } else {
                LEMMA_IMPORTS.map(String::from).to_vec()
            }) {
                if !imps.contains(&i) && !head.contains(&i) {
                    imps.push(i);
                }
            }
            let text = format!("{}\n\nopen NoCompiler\n\n{}", proofs.1, auto.join("\n"));
            head = imps.join("\n")
                + "\n"
                + &head.replacen(
                    "namespace RelCheck",
                    &format!("{text}\n\nnamespace RelCheck"),
                    1,
                );
        }
        head
    };
    let terms: Vec<&str> = rs.iter().map(|r| r.term.as_str()).collect();
    let core = format!(
            "open NoCompiler.Rel.DagN

def rules : List Rule := [{}]
def C : DagCertN := {{ outs := {outs}, zone := {zone}, regions := [{}], inputs := [{}], rules := rules }}

theorem dagN_ok : dagCheckN codeL DL eL codeR DR eR C = true := by native_decide
",
        terms.join(", "),
        regs.join(", "),
        ins.join(", ")
    );
    let partial = "
/-- Any two finished runs from the same entry state, where the regions are disjoint (pairs with a
    writable member) and the input words are within their bounds, end observably equal (results
    `outs`, memory outside the stack zone). -/
theorem partial_equiv : PartialEquiv codeL DL eL codeR DR eR (PreN C) ⟨C.outs, C.zone⟩ :=
  dagN_sound rules_valid dagN_ok
";
    // typed pair, regions and bounds from the signature: first the theorem under the signatures
    // (both memory safe and equivalent)
    if theorem
        && typed_pair(l, r)
        && o.region.is_empty()
        && sig_regions(l).is_some()
        && safe_size_ok(l, r, res)
    {
        let body = mk_head(true, "NoCompiler.Rel.DagSig")
            + &core
            + &rules_valid(&rs)
            + partial
            + &safe_thms(true)
            + "end RelCheck\n";
        let f = tmp.join("DagNSafe.lean");
        let evidence = Evidence {
            theorem: TOTAL_EQUIV,
            policy: AxiomPolicy::Native(&["native_decide", "bv_decide"]),
        };
        write(&f, &evidence.module(&body))?;
        let lr = run_lean(&f, true, Some(safe_secs()));
        let errs = errors(&lr.out);
        res.insert("safe_seconds".into(), json!(lr.secs));
        let axs = evidence.report(&lr);
        let good = evidence.accepts(&lr, axs.as_deref()) && errs.is_empty();
        if good {
            res.insert("dagn".into(), json!("proved"));
            res.insert("proof".into(), json!("total"));
            res.insert("safe".into(), json!(true));
            res.insert("mode".into(), json!("native"));
            res.insert("module".into(), json!(f.to_string_lossy()));
            res.insert("dagn_inputs".into(), json!(ins.len()));
            res.insert("dagn_rules".into(), json!(rs.len()));
            res.insert(
                "pre".into(),
                json!("the left signature (both functions type-checked)"),
            );
            return Ok(Some("proved"));
        }
        res.insert("safe".into(), json!(false));
        if let Some(e) = errs.first() {
            res.insert("safe_error".into(), json!(e));
        }
    }
    let mut body = mk_head(false, "NoCompiler.Rel.DagNRun") + &core;
    if theorem {
        body += &rules_valid(&rs);
        body += partial;
    }
    body += "end RelCheck\n";
    let evidence = Evidence {
        theorem: PARTIAL_EQUIV,
        policy: AxiomPolicy::Native(&["native_decide", "bv_decide"]),
    };
    if theorem {
        body = evidence.module(&body);
    }
    let f = tmp.join("DagN.lean");
    write(&f, &body)?;
    let lr = run_lean(&f, true, None);
    let errs = errors(&lr.out);
    res.insert("dagn_seconds".into(), json!(lr.secs));
    res.insert("dagn_inputs".into(), json!(ins.len()));
    res.insert("dagn_rules".into(), json!(rs.len()));
    res.insert("dagn_module".into(), json!(f.to_string_lossy()));
    if let Some(e) = errs.first() {
        res.insert("dagn_error".into(), json!(e));
    }
    let ok = lr.success() && errs.is_empty();
    if ok && theorem {
        let axs = evidence.report(&lr);
        let bad = axs
            .as_ref()
            .map(|a| evidence.policy.unexpected(a))
            .unwrap_or_default();
        if evidence.accepts(&lr, axs.as_deref()) {
            res.insert("dagn".into(), json!("proved"));
            res.insert("proof".into(), json!("partial"));
            res.insert("mode".into(), json!("native"));
            res.insert("module".into(), json!(f.to_string_lossy()));
            res.insert(
                "pre".into(),
                json!(format!(
                    "regions disjoint: [{}]; input bounds: [{}]",
                    regs.join(", "),
                    ins.join(", ")
                )),
            );
            return Ok(Some("proved"));
        }
        res.insert("dagn".into(), json!("failed"));
        res.insert(
            "dagn_error".into(),
            json!(if bad.is_empty() {
                "missing or invalid axiom report".to_string()
            } else {
                format!("unexpected axioms: {bad:?}")
            }),
        );
        return Ok(None);
    }
    res.insert(
        "dagn".into(),
        json!(if ok { "accepted" } else { "rejected" }),
    );
    if ok {
        let names: Vec<&str> = open.iter().map(|x| x.0.as_str()).collect();
        res.insert(
            "dagn_note".into(),
            json!(format!(
                "dagCheckN accepts; lemmas without a Lean proof: {}; fill the slots in {} for a theorem",
                names.join(", "),
                slots.map(|s| s.to_string_lossy().into_owned()).unwrap_or_default()
            )),
        );
        return Ok(Some("accepted"));
    }
    Ok(None)
}

// ---------------------------------------------------------------------------------------------
// Loop-free functions with branches (`Rel.BvEquiv`, `--bv`)

const BV_SIMPS: &str = "List.cons.injEq, and_true, evalR, evalRW, evalSh, evalShW, evalBr, evalU, w32, bool64, \
sext32, zext32, Bv.sll_bv, Bv.srl_bv, Bv.sra_bv, Bv.sll32_bv, Bv.srl32_bv, Bv.sra32_bv, \
Bv.ror_bv, Bv.rol_bv, Bv.ror32_bv, Bv.rol32_bv";

fn evp_simps() -> String {
    [
        "var", "hv", "lit", "rop", "rwop", "uop", "sh", "shw", "ld", "b2w", "blit", "br", "bnot",
        "ite", "mvar", "st",
    ]
    .iter()
    .map(|c| format!("Bv.evp_{c}"))
    .collect::<Vec<_>>()
    .join(", ")
}

/// The precondition of `--bv` on the entry registers: `--sext r`, `--range r:lo:hi` (signed).
fn bv_pre(o: &Opts) -> Result<String, String> {
    let mut facts = Vec::new();
    for x in o.sext.split(',').filter(|x| !x.trim().is_empty()) {
        let w = format!("((entryEnv s).w {})", reg(x)?);
        facts.push(format!("{w} = sext32 {w}"));
    }
    for x in &o.range {
        let p: Vec<&str> = x.split(':').collect();
        if p.len() != 3 {
            return Err(format!("--range {x}: REG:LO:HI expected"));
        }
        let w = format!("((entryEnv s).w {})", reg(p[0])?);
        facts.push(format!(
            "(BitVec.ofInt 64 ({})).sle {w} = true",
            int0(p[1])?
        ));
        facts.push(format!(
            "{w}.sle (BitVec.ofInt 64 ({})) = true",
            int0(p[2])?
        ));
    }
    Ok(if facts.is_empty() {
        "True".into()
    } else {
        facts.join(" ∧ ")
    })
}

/// The number of top-level elements of a printed Lean list `[a, b, …]`.
fn list_len(text: &str) -> usize {
    let t = text.trim();
    let inner = t
        .strip_prefix('[')
        .and_then(|r| r.strip_suffix(']'))
        .unwrap_or("")
        .trim();
    if inner.is_empty() {
        return 0;
    }
    let mut depth = 0i32;
    let mut n = 1;
    for c in inner.chars() {
        match c {
            '(' | '[' => depth += 1,
            ')' | ']' => depth -= 1,
            ',' if depth == 0 => n += 1,
            _ => {}
        }
    }
    n
}

fn prove_bv(
    o: &Opts,
    l: &Side,
    r: &Side,
    outs: &[u8],
    tmp: &Path,
    res: &mut Map<String, Value>,
) -> Result<bool, String> {
    if o.kernel {
        return Err("--bv uses native proof steps and cannot be combined with --kernel".into());
    }
    let fuel = 4096;
    let olist = format!(
        "[{}]",
        outs.iter()
            .map(|x| x.to_string())
            .collect::<Vec<_>>()
            .join(", ")
    );
    let head = header(l, r, false, "NoCompiler.Rel.BvEquiv");
    // pass 1: the explored paths, printed
    let mut pr = String::new();
    for s in ["L", "R"] {
        pr += &format!(
            "#eval match Bv.exploreOut code{s} D{s} e{s} {fuel} {olist} with
  | some S => S.forM (m := IO) fun o => IO.println s!\"BVPATH {s} {{Std.Format.pretty (repr o.1) 1000000}} @@ {{Std.Format.pretty (repr o.2) 1000000}}\"
  | none => IO.println \"BVNONE {s}\"
"
        );
    }
    let f1 = tmp.join("BvPaths.lean");
    write(&f1, &(head.clone() + &pr + "end RelCheck\n"))?;
    let lr = run_lean(&f1, false, None);
    res.insert("bv_explore_seconds".into(), json!(lr.secs));
    if lr.out.contains("BVNONE") || lr.rc != 0 {
        res.insert("bv".into(), json!("not applicable"));
        res.insert(
            "bv_note".into(),
            json!("a side has a path that does not return with the entry memory (stores, loops, unsupported instructions) or exploration failed"),
        );
        return Ok(false);
    }
    let mut paths: BTreeMap<&str, Vec<(String, String)>> =
        BTreeMap::from([("L", vec![]), ("R", vec![])]);
    for line in lr.out.lines() {
        if let Some(rest) = line.strip_prefix("BVPATH ") {
            let (s, rest) = rest.split_at(1);
            if let Some((ot, ct)) = rest.trim_start().split_once(" @@ ") {
                paths
                    .get_mut(if s == "L" { "L" } else { "R" })
                    .unwrap()
                    .push((ot.to_string(), ct.to_string()));
            }
        }
    }
    res.insert(
        "bv_paths".into(),
        json!([paths["L"].len(), paths["R"].len()]),
    );
    if paths["L"].is_empty() || paths["R"].is_empty() {
        res.insert("bv".into(), json!("not applicable"));
        return Ok(false);
    }
    for (ot, ct) in paths.values().flatten() {
        for bad in ["Tm.hv", "Tm.st", "Tm.ld"] {
            if ot.contains(bad) || ct.contains(bad) {
                res.insert("bv".into(), json!("not applicable"));
                res.insert(
                    "bv_note".into(),
                    json!(format!(
                        "a term the bit-vector translation does not cover: {bad}"
                    )),
                );
                return Ok(false);
            }
        }
    }
    let pre = bv_pre(o)?;
    let mut body = String::from("open NoCompiler.Rel.Bv\n\n");
    for s in ["L", "R"] {
        // each path its own definitions, so that case analyses move names, not terms
        for (k, (ot, ct)) in paths[s].iter().enumerate() {
            body += &format!("def o{s}{k} : List Tm := {ot}\ndef c{s}{k} : Path := {ct}\n");
        }
        let items: Vec<String> = (0..paths[s].len())
            .map(|k| format!("(o{s}{k}, c{s}{k})"))
            .collect();
        body += &format!(
            "def S{s} : List (List Tm × Path) := [{}]\n",
            items.join(", ")
        );
        body += &format!(
            "theorem explore{s} : exploreOut code{s} D{s} e{s} {fuel} {olist} = some S{s} := by native_decide\n"
        );
    }
    body += &format!("\ndef pre (s : State) : Prop := {pre}\n\n");
    let mem = |k: usize| {
        let mut p = "(.head _)".to_string();
        for _ in 0..k {
            p = format!("(.tail _ {p})");
        }
        p
    };
    let sat: u64 = env_or("REL_SAT_SECS", "300").parse().unwrap_or(300);
    let evp = evp_simps();
    let mut names = Vec::new();
    for (i, (_, cl)) in paths["L"].iter().enumerate() {
        for (j, (_, cr)) in paths["R"].iter().enumerate() {
            let n = format!("pair_{i}_{j}");
            // the conditions through `evp` (Tm.rec: the kernel unfolds it cheaply)
            let mut hs: Vec<String> = (0..list_len(cl))
                .map(|k| {
                    format!(
                        "  have hL{k} := (Bv.B_evp _ _).symm.trans (hL _ {})",
                        mem(k)
                    )
                })
                .collect();
            hs.extend((0..list_len(cr)).map(|k| {
                format!(
                    "  have hR{k} := (Bv.B_evp _ _).symm.trans (hR _ {})",
                    mem(k)
                )
            }));
            body += &format!(
                "theorem {n} (s : State) (hpre : pre s)
    (hL : Path.Holds (entryEnv s) cL{i}) (hR : Path.Holds (entryEnv s) cR{j}) :
    (oL{i}).map (·.W (entryEnv s)) = (oR{j}).map (·.W (entryEnv s)) := by
  unfold cL{i} cR{j} at *
  unfold oL{i} oR{j}
{}
  clear hL hR
  -- a step may already close the goal (contradicting path conditions): the rest runs on what is left
  all_goals (try simp only [List.map_cons, List.map_nil, Bv.W_evp, {evp}] at *)
  all_goals (try simp only [pre] at hpre)
  all_goals (try simp only [{BV_SIMPS}] at *)
  all_goals bv_decide (config := {{ timeout := {sat} }})

",
                hs.join("\n")
            );
            names.push(n);
        }
    }
    let (nl, nr) = (paths["L"].len(), paths["R"].len());
    let pat = |k: usize| vec!["rfl"; k].join(" | ");
    body += &format!(
        "theorem agree : PairsAgree pre SL SR := by
  intro s hpre oL hoL oR hoR hpL hpR
  simp only [SL, SR, List.mem_cons, List.mem_nil_iff, or_false] at hoL hoR
  rcases hoL with {} <;> rcases hoR with {}
{}

/-- Any two finished runs from the same entry state satisfying `pre` return equal registers
    {olist} (and leave memory unchanged). -/
theorem partial_equiv : PartialEquiv codeL DL eL codeR DR eR pre ⟨{olist}, 0⟩ :=
  bv_equiv exploreL exploreR agree
",
        pat(nl),
        pat(nr),
        names
            .iter()
            .map(|n| format!("  · exact {n} s hpre hpL hpR"))
            .collect::<Vec<_>>()
            .join("\n")
    );
    let f2 = tmp.join("Bv.lean");
    let evidence = Evidence {
        theorem: PARTIAL_EQUIV,
        policy: AxiomPolicy::Native(&["native_decide", "bv_decide"]),
    };
    write(&f2, &evidence.module(&(head + &body + "end RelCheck\n")))?;
    let secs: u64 = env_or("REL_BV_SECS", "1200").parse().unwrap_or(1200);
    let lr = run_lean(&f2, false, Some(secs));
    res.insert("bv_seconds".into(), json!(lr.secs));
    res.insert("bv_module".into(), json!(f2.to_string_lossy()));
    let errs = errors(&lr.out);
    let axs = evidence.report(&lr).filter(|a| !a.is_empty());
    let bad = axs
        .as_ref()
        .map(|a| evidence.policy.unexpected(a))
        .unwrap_or_default();
    if evidence.accepts(&lr, axs.as_deref()) && errs.is_empty() {
        res.insert("bv".into(), json!("proved"));
        res.insert("proof".into(), json!("partial"));
        res.insert("mode".into(), json!("native"));
        res.insert("module".into(), json!(f2.to_string_lossy()));
        res.insert("pre".into(), json!(pre));
        return Ok(true);
    }
    res.insert("bv".into(), json!("failed"));
    if let Some(e) = errs.first() {
        res.insert(
            "bv_error".into(),
            json!(e.chars().take(400).collect::<String>()),
        );
    } else if lr.rc == 124 || lr.rc == 143 {
        res.insert("bv_error".into(), json!("timed out (REL_BV_SECS)"));
    } else if !bad.is_empty() {
        res.insert(
            "bv_error".into(),
            json!(format!("unexpected axioms {bad:?}")),
        );
    }
    Ok(false)
}

// ---------------------------------------------------------------------------------------------
// The general (path-based) checker: certificates with cut points (`Rel.check`)

/// The certificate with its table entries as separate definitions `ref_i` (for kernel proofs).
pub(crate) fn split_table(cert: &str) -> Result<(String, Vec<String>), String> {
    let i = cert
        .find("table := [")
        .ok_or("no table in the certificate")?
        + "table := ".len();
    let c: Vec<char> = cert.chars().collect();
    // work on chars, but `i` is a byte index: convert
    let ci = cert[..i].chars().count();
    let (mut depth, mut j, mut start, mut ents) = (0i32, ci, None::<usize>, Vec::new());
    loop {
        let ch = *c.get(j).ok_or("unbalanced table")?;
        if ch == '(' || ch == '[' {
            depth += 1;
            if depth == 2 && ch == '(' {
                start = Some(j);
            }
        } else if ch == ')' || ch == ']' {
            depth -= 1;
            if depth == 1 && ch == ')' {
                if let Some(st) = start.take() {
                    ents.push(c[st..=j].iter().collect::<String>());
                }
            }
            if depth == 0 {
                break;
            }
        }
        j += 1;
    }
    let names: Vec<String> = (0..ents.len()).map(|k| format!("ref_{k}")).collect();
    let head: String = c[..ci].iter().collect();
    let tail: String = c[j + 1..].iter().collect();
    Ok((format!("{head}[{}]{tail}", names.join(", ")), ents))
}

/// The text between `REL cert ` and the line `REL end`.
pub(crate) fn rel_cert(out: &str) -> Option<String> {
    let i = out.lines().position(|l| l.starts_with("REL cert "))?;
    let lines: Vec<&str> = out.lines().collect();
    let mut s = lines[i]["REL cert ".len()..].to_string();
    for l in &lines[i + 1..] {
        if *l == "REL end" {
            return Some(s.trim().to_string());
        }
        s.push('\n');
        s.push_str(l);
    }
    None
}

pub(crate) fn rel_line<'a>(out: &'a str, key: &str) -> Option<&'a str> {
    out.lines()
        .find_map(|l| l.strip_prefix(&format!("REL {key} ")))
}

/// A goal of the path checker: its name, literals (Lean), the proof named for it (file, theorem).
/// How a goal of the path checker is proved.
#[derive(Clone, Debug)]
enum GoalProof {
    /// `(proof lean FILE THEOREM)`.
    Named(String, String),
    /// By a tactic of GOAL_TACTICS: the theorem's text (`RelGoal.NAME`) and the tactic.
    Auto(String, String),
    /// Not proved (assumed by the checker): the tactics' reasons.
    Open(Vec<String>),
}

impl GoalProof {
    fn proved(&self) -> bool {
        !matches!(self, GoalProof::Open(_))
    }
    /// As for the rewrite lemmas (`lemma_proofs`): "named Lean proof", the tactic, or "open".
    fn how(&self) -> String {
        match self {
            GoalProof::Named(..) => "named Lean proof".into(),
            GoalProof::Auto(_, t) => t.clone(),
            GoalProof::Open(_) => "open".into(),
        }
    }
}

/// A goal of the path checker (`HandGoal`): its name, its literals (a Lean term), its proof,
/// and where it comes from (`None`: the lemma file; else why it was written).
#[derive(Clone, Debug)]
struct GoalItem {
    name: String,
    lits: String,
    proof: GoalProof,
    found: Option<String>,
}

const GOAL_IMPORTS: [&str; 1] = ["import NoCompiler.Rel.HandGoal"];

/// Try the tactics on a goal (`bv_decide` only for a native proof).
fn auto_goal(name: &str, lits: &str, kernel: bool, tmp: &Path) -> Result<GoalProof, String> {
    let tactics: &[(&str, &str)] = if kernel {
        &GOAL_TACTICS[1..]
    } else {
        &GOAL_TACTICS
    };
    let policy = if kernel {
        AxiomPolicy::Kernel
    } else {
        AxiomPolicy::Native(&["bv_decide"])
    };
    Ok(
        match auto_prove(
            &format!("RelGoal.{name}"),
            &format!("NoCompiler.Rel.HandGoal {lits}"),
            &GOAL_IMPORTS,
            tactics,
            policy,
            &format!("goal_{name}"),
            tmp,
        )? {
            Ok((thm, tac)) => GoalProof::Auto(thm, tac),
            Err(why) => GoalProof::Open(why),
        },
    )
}

/// The goals of `--lemmas` (the file's `(goal …)` items), those without a named proof tried
/// with the tactics.
fn load_goals(o: &Opts, tmp: &Path) -> Result<Vec<GoalItem>, String> {
    let Some(f) = &o.lemmas else {
        return Ok(vec![]);
    };
    let src = std::fs::read_to_string(f).map_err(|e| format!("{f}: {e}"))?;
    let dir = Path::new(f).parent().unwrap_or(Path::new("."));
    let mut out = Vec::new();
    for g in rules::parse_goals(&src, dir).map_err(|e| format!("{f}: {e}"))? {
        let proof = match g.proof {
            Some((file, thm)) => GoalProof::Named(file, thm),
            None => auto_goal(&g.name, &g.lits, o.kernel, tmp)?,
        };
        out.push(GoalItem {
            name: g.name,
            lits: g.lits,
            proof,
            found: None,
        });
    }
    Ok(out)
}

/// The header with the goals: the proof files (each in a namespace of its own, their imports at
/// the top) and the tactic proofs, then per goal `hg_NAME` (its literals) and, for a proved goal,
/// `hg_NAME_ok : HandGoal hg_NAME := PROOF` (Lean checks that the named theorem states this
/// goal), `hand : HandRefs` (all goals), and `hand_ok : HandOk hand` when every goal is proved.
fn goals_head(head: &str, goals: &[GoalItem]) -> Result<String, String> {
    let mut files: Vec<String> = Vec::new();
    for g in goals {
        if let GoalProof::Named(f, _) = &g.proof {
            if !files.contains(f) {
                files.push(f.clone());
            }
        }
    }
    let mut imports: Vec<String> = GOAL_IMPORTS.iter().map(|x| x.to_string()).collect();
    let mut bodies = String::new();
    for (i, f) in files.iter().enumerate() {
        let src = std::fs::read_to_string(f).map_err(|e| format!("{f}: {e}"))?;
        let mut body = String::new();
        for line in src.lines() {
            let t = line.trim();
            if t.starts_with("import ") {
                if !imports.iter().any(|x| x == t) && !head.contains(&format!("{t}\n")) {
                    imports.push(t.to_string());
                }
            } else {
                body.push_str(line);
                body.push('\n');
            }
        }
        bodies.push_str(&format!(
            "namespace RelGoalProof{i}\nopen NoCompiler NoCompiler.Rel\n{body}\nend RelGoalProof{i}\n\n"
        ));
    }
    let autos: Vec<&str> = goals
        .iter()
        .filter_map(|g| match &g.proof {
            GoalProof::Auto(thm, _) => Some(thm.as_str()),
            _ => None,
        })
        .collect();
    if !autos.is_empty() {
        bodies.push_str(&format!(
            "section\nopen NoCompiler NoCompiler.Rel\n{}\nend\n\n",
            autos.join("\n")
        ));
    }
    let mut defs = String::from("\n-- goals proved by hand (docs/typed/relational.md)\n");
    for g in goals {
        let n = &g.name;
        defs += &format!("def hg_{n} : List (Tm × Bool) := {}\n", g.lits);
        match &g.proof {
            GoalProof::Named(f, thm) => {
                let i = files.iter().position(|x| x == f).unwrap();
                defs += &format!("theorem hg_{n}_ok : HandGoal hg_{n} := @RelGoalProof{i}.{thm}\n");
            }
            GoalProof::Auto(..) => {
                defs += &format!("theorem hg_{n}_ok : HandGoal hg_{n} := RelGoal.{n}\n");
            }
            GoalProof::Open(_) => {}
        }
    }
    let names: Vec<String> = goals.iter().map(|g| format!("hg_{}", g.name)).collect();
    defs += &format!("def hand : HandRefs := [{}]\n", names.join(", "));
    if goals.iter().all(|g| g.proof.proved()) {
        let ok = goals.iter().rev().fold("HandOk.nil".to_string(), |acc, g| {
            format!("(HandOk.cons hg_{}_ok {acc})", g.name)
        });
        defs += &format!("theorem hand_ok : HandOk hand := {ok}\n");
    }
    let head = if bodies.is_empty() {
        head.to_string()
    } else {
        head.replacen(
            "namespace RelCheck",
            &format!("{bodies}namespace RelCheck"),
            1,
        )
    };
    Ok(imports.join("\n") + "\n" + &head + &defs)
}

/// The lemma file with every goal (the given file, then each goal found here as
/// `(goal NAME (lits …))`, to which a proof is added as `(proof lean FILE THEOREM)`), and a Lean
/// file with a `sorry` slot per open goal.
fn write_goal_files(
    given: Option<&str>,
    goals: &[GoalItem],
    tmp: &Path,
) -> Result<(PathBuf, PathBuf), String> {
    let lem = tmp.join("goals.lem");
    let slots = tmp.join("goals.slots.lean");
    let mut text = match given {
        Some(f) => std::fs::read_to_string(f).map_err(|e| format!("{f}: {e}"))? + "\n",
        None => String::new(),
    };
    for g in goals {
        if let Some(why) = &g.found {
            text += &format!(
                "; {why}; {}\n; {}\n(goal {}\n  (lits {}))\n\n",
                g.proof.how(),
                crate::relcert::explain_text(&g.lits).replace('\n', " "),
                g.name,
                g.lits
            );
        }
    }
    write(&lem, &text)?;
    let mut parts = vec![
        GOAL_IMPORTS.join("\n"),
        String::new(),
        "/-! Proof slots for the goals the path checker could not decide (or decided too slowly),".into(),
        "and that `bv_decide` and `omega` did not prove: no environment satisfies the literals (the".into(),
        "path, and the condition with the polarity the check needs). Replace each `sorry` with a".into(),
        "proof (`goal_unfold` unfolds the literals to words), and name it in `goals.lem` with".into(),
        "`(proof lean FILE THEOREM)`; a goal may drop literals (it then settles every path that".into(),
        "contains the rest). `prove … --lemmas goals.lem` checks that each theorem states its goal. -/".into(),
        String::new(),
        "open NoCompiler NoCompiler.Rel".into(),
        String::new(),
    ];
    for g in goals {
        if let GoalProof::Open(why) = &g.proof {
            parts.push(format!(
                "-- {}\n-- tried: {}\ntheorem {} : HandGoal {} := by\n  goal_unfold\n  sorry\n",
                crate::relcert::explain_text(&g.lits).replace('\n', " "),
                why.join("; "),
                g.name,
                g.lits
            ));
        }
    }
    write(&slots, &parts.join("\n"))?;
    Ok((lem, slots))
}

struct Gen<'a> {
    o: &'a Opts,
    l: &'a Side,
    r: &'a Side,
    typed: bool,
    head: String,
    tmp: &'a Path,
    /// Goals proved by hand (`hand`, `hand_ok` in the header): the checks are `checkVH`/`checkH`.
    goals: bool,
}

impl Gen<'_> {
    /// Stage 2: the theorems, proved by the kernel or natively. Updates `res`.
    fn prove(
        &self,
        cert: &str,
        weaker: bool,
        res: &mut Map<String, Value>,
    ) -> Result<bool, String> {
        let (o, typed) = (self.o, self.typed);
        let dec = if o.kernel {
            "decide +kernel"
        } else {
            "native_decide"
        };
        let mut thms = String::new();
        if o.kernel {
            let (main, ents) = split_table(cert)?;
            for (k, e) in ents.iter().enumerate() {
                thms += &format!("def ref_{k} : List (Tm × Bool) × List Typed.Cert := {e}\n");
            }
            thms += &format!("\n    def cert : Cert := {main}\n\n    ");
            for k in 0..ents.len() {
                thms += &format!(
                    "theorem tab_{k} : refCheck ref_{k}.1 ref_{k}.2 = true := by decide +kernel\n"
                );
            }
            let tab = if ents.is_empty() {
                "trivial".to_string()
            } else {
                let mut v: Vec<String> = (0..ents.len()).map(|k| format!("tab_{k}")).collect();
                v.push("trivial".into());
                format!("⟨{}⟩", v.join(", "))
            };
            thms += &format!(
                "theorem tab_ok : TableOk cert.table := {tab}
    {}
    ",
                if self.goals {
                    "theorem rel_ok : checkVH codeL DL eL codeR DR eR cert hand = true := by decide +kernel
    theorem rel_equiv : PartialEquiv codeL DL eL codeR DR eR
        (fun s => cert.Pre s ∧ cert.Uni codeL DL codeR DR eR s) cert.obs := checkVH_soundU rel_ok tab_ok hand_ok"
                } else {
                    "theorem rel_ok : checkV codeL DL eL codeR DR eR cert = true := by decide +kernel
    theorem rel_equiv : PartialEquiv codeL DL eL codeR DR eR
        (fun s => cert.Pre s ∧ cert.Uni codeL DL codeR DR eR s) cert.obs := checkV_soundU rel_ok tab_ok"
                }
            );
        } else {
            thms += &format!("\n    @[irreducible] def cert : Cert := {cert}\n\n    ");
            if !typed && self.goals {
                thms +=
                    "theorem rel_ok : checkH codeL DL eL codeR DR eR cert hand = true := by native_decide
    theorem rel_equiv : PartialEquiv codeL DL eL codeR DR eR
        (fun s => cert.Pre s ∧ cert.Uni codeL DL codeR DR eR s) cert.obs := checkH_soundU rel_ok hand_ok
    ";
            } else if !typed {
                thms +=
                    "theorem rel_ok : check codeL DL eL codeR DR eR cert = true := by native_decide
    theorem rel_equiv : PartialEquiv codeL DL eL codeR DR eR
        (fun s => cert.Pre s ∧ cert.Uni codeL DL codeR DR eR s) cert.obs := check_soundU rel_ok
    ";
            }
        }
        if !typed {
            thms += &format!(
                "theorem partial_equiv : PartialEquiv codeL DL eL codeR DR eR cert.Pre cert.obs :=
      rel_equiv.noUni (by {dec})
    "
            );
        }
        if typed && !o.kernel {
            // one compiled evaluation for all the checks (each native_decide has a fixed cost)
            let (chk, snd) = if self.goals {
                (
                    "checkH codeL DL eL codeR DR eR cert hand",
                    "checkH_soundU rel_ok' hand_ok",
                )
            } else {
                ("check codeL DL eL codeR DR eR cert", "check_soundU rel_ok'")
            };
            thms += &format!(
                "
    theorem all_ok : ((((fnL.check codeL && fnR.check codeR) && {chk}) &&
        sigPreOk2 fnL.sig fnR.sig cert.pre) && cert.uniOkWith fnL fnR) = true := by native_decide
    theorem chkL : fnL.check codeL = true := (and5 all_ok).1
theorem chkR : fnR.check codeR = true := (and5 all_ok).2.1
theorem rel_ok' : {chk} = true := (and5 all_ok).2.2.1
theorem pre_ok : sigPreOk2 fnL.sig fnR.sig cert.pre = true := (and5 all_ok).2.2.2.1
theorem uni_ok : cert.uniOkWith fnL fnR = true := (and5 all_ok).2.2.2.2
    theorem rel_equiv : PartialEquiv codeL DL eL codeR DR eR
        (fun s => cert.Pre s ∧ cert.Uni codeL DL codeR DR eR s) cert.obs := {snd}
    "
            );
        }
        if typed {
            if o.kernel {
                thms += &format!(
                    "
    theorem chkL : fnL.check codeL = true := by {dec}
    theorem chkR : fnR.check codeR = true := by {dec}
    theorem pre_ok : sigPreOk2 fnL.sig fnR.sig cert.pre = true := by {dec}
    theorem uni_ok : cert.uniOkWith fnL fnR = true := by {dec}
    "
                );
            }
            if !o.replacement {
                thms += "

    /-- Both functions finish, meet their signatures, and agree on what the caller observes. -/
    theorem total_equiv (T : Typed.TokEnv) (s : State) (a b : Typed.Val × Typed.TokFp)
        (heL : Entry DL eL s) (hpL : fnL.sig.Pre T a.1 a.2 s)
        (heR : Entry DR eR (s.setPc eR)) (hpR : fnR.sig.Pre T b.1 b.2 (s.setPc eR)) :
        (∃ sL sR, Run codeL DL s sL ∧ Run codeR DR (s.setPc eR) sR) ∧
        (∀ sL, Run codeL DL s sL → (fnL.sig.spec T).Done a s sL) ∧
        (∀ sR, Run codeR DR (s.setPc eR) sR → (fnR.sig.spec T).Done b (s.setPc eR) sR) ∧
        (∀ sL sR, Run codeL DL s sL → Run codeR DR (s.setPc eR) sR → cert.obs.Eq s sL sR) :=
      equiv_of_typed chkL chkR rfl rfl (by decide) (by decide) rel_equiv pre_ok uni_ok s a b heL hpL heR hpR
    ";
            }
            if weaker && !o.replacement {
                thms += &format!(
                    "
    theorem weaker_ok : sigWeaker fnL.sig fnR.sig = true := by {dec}

    /-- On every input of the left function: the right one asks no more. -/
    theorem total_equiv_left (T : Typed.TokEnv) (s : State) (a : Typed.Val × Typed.TokFp)
        (heL : Entry DL eL s) (hpL : fnL.sig.Pre T a.1 a.2 s) (heR : Entry DR eR (s.setPc eR)) :
        (∃ sL sR, Run codeL DL s sL ∧ Run codeR DR (s.setPc eR) sR) ∧
        (∀ sL, Run codeL DL s sL → (fnL.sig.spec T).Done a s sL) ∧
        (∀ sR, Run codeR DR (s.setPc eR) sR → (fnR.sig.spec T).Done a (s.setPc eR) sR) ∧
        (∀ sL sR, Run codeL DL s sL → Run codeR DR (s.setPc eR) sR → cert.obs.Eq s sL sR) :=
      equiv_of_typed_left chkL chkR rfl rfl (by decide) (by decide) rel_equiv pre_ok uni_ok weaker_ok s a
        heL hpL heR
    "
                );
                if o.entry_zone != 0 && o.kernel {
                    thms += &format!(
                        "
    theorem memfree_ok : fnR.sig.memFree = true := by {dec}

    /-- The same from a right entry `t` that differs from `s` in the `cert.entryZone` bytes below
        `sp`: equal wherever the two entry memories agree, outside the compared zone. -/
    theorem total_equiv_left_zone (T : Typed.TokEnv) (s t : State) (a : Typed.Val × Typed.TokFp)
        (heL : Entry DL eL s) (hpL : fnL.sig.Pre T a.1 a.2 s) (heR : Entry DR eR t)
        (zt : ZoneEntry cert.entryZone eR s t) :
        (∃ sL sR, Run codeL DL s sL ∧ Run codeR DR t sR) ∧
        (∀ sL, Run codeL DL s sL → (fnL.sig.spec T).Done a s sL) ∧
        (∀ sR, Run codeR DR t sR → (fnR.sig.spec T).Done a t sR) ∧
        (∀ sL sR, Run codeL DL s sL → Run codeR DR t sR → ObsFrom cert.obs s sL sR t.mem) :=
      equiv_of_typed_leftZ chkL chkR rfl rfl (by decide) (by decide) rel_ok tab_ok pre_ok uni_ok
        weaker_ok memfree_ok s t a heL hpL heR zt
    "
                    );
                }
            }
        }
        const REPLACEMENT: &str = "RelCheck.verified_replacement";
        if o.replacement {
            // Tie the typed function descriptors to the selected symbols in the linked images.
            for (name, side) in [("L", self.l), ("R", self.r)] {
                thms += &format!(
                    "theorem linked_{name} : D{name} = [(0x{:x}, {})] := by rfl\n",
                    side.entry, side.size
                );
            }
            thms += r#"
    theorem replacement_domain : DR.sub DL := by
      rw [linked_R, linked_L]
      apply replacementDom_sub
      decide +kernel

    theorem replacement_pre : sigWeaker fnL.sig fnR.sig = true := by decide +kernel
    theorem replacement_contract :
        {fnR.sig with inRegs := fnL.sig.inRegs, pre := fnL.sig.pre} = fnL.sig := by rfl
    theorem replacement_obs : cert.obs = replacementObs fnL.sig := by rfl

    theorem verified_replacement (T : Typed.TokEnv) (s : State) (a : Typed.Val × Typed.TokFp)
        (heL : Entry DL eL s) (hpL : fnL.sig.Pre T a.1 a.2 s) :
        Exec codeR ((fnL.sig.spec T).perm a (s.setPc eR)) DR
          ((fnL.sig.spec T).Done a (s.setPc eR)) (s.setPc eR) ∧
        (∃ sL sR, Run codeL DL s sL ∧ Run codeR DR (s.setPc eR) sR) ∧
        (∀ sL, Run codeL DL s sL → (fnL.sig.spec T).Done a s sL) ∧
        (∀ sR, Run codeR DR (s.setPc eR) sR → (fnL.sig.spec T).Done a (s.setPc eR) sR) ∧
        (∀ sL sR, Run codeL DL s sL → Run codeR DR (s.setPc eR) sR →
          (replacementObs fnL.sig).Eq s sL sR) := by
      have heR := replacementEntry (eR := eR) replacement_domain heL
      have hpR := sigWeaker_sound replacement_pre hpL eR
      have safeR := Typed.Fn.check_sound_leaf fnR codeR T chkR rfl (by decide) a (s.setPc eR) heR hpR
      obtain ⟨runs, doneL, doneR, obs⟩ := equiv_of_typed_left chkL chkR rfl rfl
        (by decide) (by decide) rel_equiv pre_ok uni_ok replacement_pre s a heL hpL
        heR
      exact ⟨replacementExec replacement_contract safeR, runs, doneL, fun _ hr => replacementDone replacement_contract (doneR _ hr),
        replacement_obs ▸ obs⟩
"#;
        }
        let f2 = self.tmp.join("Stage2.lean");
        if !o.kernel {
            thms += "#eval IO.println s!\"REL cert {cert.toLean}\"\n#eval IO.println \"REL end\"\n";
        }
        if typed {
            thms += "#eval IO.println s!\"REL weaker {sigWeaker fnL.sig fnR.sig}\"\n";
        }
        let theorem = if o.replacement {
            REPLACEMENT
        } else if typed && weaker {
            TOTAL_EQUIV_LEFT
        } else if typed {
            TOTAL_EQUIV
        } else {
            PARTIAL_EQUIV
        };
        let module = format!("{}{thms}\nend RelCheck\n", self.head);
        let module = if o.replacement {
            format!("import NoCompiler.Rel.Replacement\n{module}")
        } else {
            module
        };
        let evidence = Evidence {
            theorem,
            // a native proof's hand-proved goals may use bv_decide
            policy: if self.goals && !o.kernel {
                AxiomPolicy::Native(&["native_decide", "bv_decide"])
            } else {
                relational_policy(o.kernel)
            },
        };
        write(&f2, &evidence.module(&module))?;
        let lr = run_lean_with_mem(&f2, !o.kernel, None, o.replacement);
        res.insert("kernel_seconds".into(), json!(lr.secs));
        if let Some(c) = rel_cert(&lr.out) {
            match crate::relcert::cert_to_text(&c, Some(&self.l.labels), Some(&self.r.labels)) {
                Ok(t) => {
                    let p = self.tmp.join("cert.txt");
                    write(&p, &t)?;
                    res.insert("cert_text".into(), json!(p.to_string_lossy()));
                }
                Err(e) => {
                    res.insert("cert_text_error".into(), json!(e));
                }
            }
        }
        if typed {
            if let Some(w) = rel_line(&lr.out, "weaker") {
                res.insert("pre_weaker".into(), json!(w.trim() == "true"));
            }
        }
        let errs = errors(&lr.out);
        let axioms = evidence
            .report(&lr)
            .filter(|a| o.replacement || !a.is_empty());
        if o.replacement {
            match &axioms {
                Some(axioms) => {
                    res.insert("axioms".into(), json!(axioms));
                    if !evidence.policy.accepts(axioms) {
                        res.insert(
                            "error".into(),
                            json!("replacement theorem depends on nonstandard axioms"),
                        );
                    }
                }
                None => {
                    res.insert(
                        "error".into(),
                        json!("no axiom audit for the replacement theorem"),
                    );
                }
            }
            if let Some(status) = replacement_lean_failure(&lr) {
                res.insert("status".into(), json!(status));
                res.insert("error".into(), json!(lr.out.trim()));
            }
        }
        res.insert(
            "mode".into(),
            json!(if o.kernel { "kernel" } else { "native" }),
        );
        let good = evidence.accepts(&lr, axioms.as_deref()) && errs.is_empty();
        if good && o.replacement {
            res.insert("theorem".into(), json!(REPLACEMENT));
        }
        res.insert(
            "proof".into(),
            json!(if good {
                if typed { "total" } else { "partial" }
            } else {
                "failed"
            }),
        );
        res.insert("module".into(), json!(f2.to_string_lossy()));
        if let Some(e) = errs.first() {
            res.insert("error".into(), json!(e));
        }
        Ok(good)
    }
}

/// The general checker (stage 1: the certificate and its check; stage 2: the theorems): the exit code.
#[allow(clippy::too_many_arguments)]
fn general(
    o: &Opts,
    l: &Side,
    r: &Side,
    outs: &[u8],
    zone: u64,
    typed: bool,
    tmp: &Path,
    res: &mut Map<String, Value>,
) -> Result<u8, String> {
    let outs_lean = format!(
        "[{}]",
        outs.iter()
            .map(|x| x.to_string())
            .collect::<Vec<_>>()
            .join(", ")
    );
    // the entry facts: --pre, --sext, --range, and for a typed pair the signatures' bounds
    let mut facts: Vec<String> = o.pre.clone();
    for x in o.sext.split(',').filter(|x| !x.trim().is_empty()) {
        let q = reg(x)?;
        facts.push(format!(
            "(.br .beq (.var {q}) (.rwop .addw (.var {q}) (.lit 0)))"
        ));
    }
    for x in &o.range {
        let p: Vec<&str> = x.split(':').collect();
        if p.len() != 3 {
            return Err(format!("--range {x}: REG:LO:HI expected"));
        }
        let q = reg(p[0])?;
        facts.push(format!(
            "(.br .bge (.var {q}) (.lit (BitVec.ofInt 64 ({}))))",
            int0(p[1])?
        ));
        facts.push(format!(
            "(.br .bge (.lit (BitVec.ofInt 64 ({}))) (.var {q}))",
            int0(p[2])?
        ));
    }
    let mut pre = format!("([{}] : List Tm)", facts.join(", "));
    // the facts added to a proposed certificate's entry and to every cut (entry values are fixed,
    // so the checker re-establishes them at each cut from the entry's)
    let mut auto_pre = if facts.is_empty() {
        "[]".to_string()
    } else {
        pre.clone()
    };
    if typed {
        let caps = if o.no_cap {
            ""
        } else {
            " ++ sigCapSeps sigL ++ sigCapSeps sigR"
        };
        let sig = format!("(sigBounds sigL ++ sigBounds sigR{caps}).eraseDups");
        pre = format!("({pre} ++ {sig})");
        // (a typed pair's certificate precondition must follow from the signatures: sigPreOk2)
        auto_pre = sig;
    }
    // goals proved by hand (`(goal …)` in `--lemmas`), and those assumed for a further round
    let mut goals = if o.replacement {
        vec![]
    } else {
        load_goals(o, tmp)?
    };
    let base_head = header(l, r, typed, "NoCompiler.Rel.InferTyped");
    let mk_head = |goals: &[GoalItem]| -> Result<String, String> {
        if goals.is_empty() {
            Ok(base_head.clone() + "\ndef hand : HandRefs := []\n")
        } else {
            goals_head(&base_head, goals)
        }
    };
    let mut g = Gen {
        o,
        l,
        r,
        typed,
        head: mk_head(&goals)?,
        tmp,
        goals: !goals.is_empty(),
    };
    let all_proved = goals.iter().all(|x| x.proof.proved());
    if !goals.is_empty() {
        // (again below with the goals found here)
        let how: Map<String, Value> = goals
            .iter()
            .map(|x| (x.name.clone(), json!(x.proof.how())))
            .collect();
        res.insert("lemma_proofs".into(), Value::Object(how));
    }
    let sty = typed && !o.no_sty;
    let uni = if sty {
        format!(
            "(uniFor fnL fnR {})",
            if o.no_cap { "false" } else { "true" }
        )
    } else {
        "(fun _ _ => [])".into()
    };
    // the entry zone (`Cert.entryZone`), in every certificate built or read here
    let ez = o.entry_zone;
    let with_ez = |c: String| -> String {
        if ez == 0 || c.contains("entryZone :=") {
            c
        } else {
            c.replacen('{', &format!("{{ entryZone := {ez},"), 1)
        }
    };
    let base = with_ez(format!("{{ outs := {outs_lean}, zone := {zone} }}"));
    let outs64: Vec<u64> = outs.iter().map(|&x| x as u64).collect();

    let mut given: Option<String> = None;
    if let Some(cf) = &o.cert {
        let text = std::fs::read_to_string(cf)
            .map_err(|e| format!("{cf}: {e}"))?
            .trim()
            .to_string();
        if text.starts_with('{') {
            given = Some(with_ez(text));
        } else {
            match crate::relcert::text_to_cert(
                &text,
                Some(outs64.clone()),
                Some(zone),
                Some(&l.labels),
                Some(&r.labels),
            ) {
                Ok(c) => given = Some(with_ez(c)),
                Err(e) => {
                    res.insert("verdict".into(), json!("cert-error"));
                    res.insert("error".into(), json!(e));
                    return Ok(2);
                }
            }
        }
    }
    let with_a = |x0: &str| {
        format!(
            "let X0 : Cert := {x0}\n  let A := {auto_pre}\n  let X0 := {{ X0 with pre := X0.pre ++ A, cuts := X0.cuts.map fun (C : Cut) => {{ C with facts := A ++ C.facts }} }}\n"
        )
    };
    if let (Some(gv), true, false, true) = (&given, o.prove, o.kernel, all_proved) {
        // annotations given: straight to the proof (one compiled check); stage 1 only for the
        // reasons of a rejection
        let fast = format!(
            "(let X0 : Cert := {gv}\n  let A := {auto_pre}\n  {{ X0 with pre := X0.pre ++ A, cuts := X0.cuts.map fun (C : Cut) => {{ C with facts := A ++ C.facts }} }})"
        );
        if g.prove(&fast, false, res)? {
            res.insert("verdict".into(), json!("accept"));
            return Ok(0);
        }
        res.insert("proof".into(), json!("failed"));
    }

    // stage 1
    let make = if let Some(gv) = &given {
        // the signatures' entry facts are added; the table of refutations is built here
        with_a(gv)
            + if o.kernel {
                "  let X := if chk X0 then withTableH hand codeL DL eL codeR DR eR X0 else X0\n"
            } else {
                "  let X := X0\n"
            }
            + "  let ok := chk X"
    } else if o.infer != "lean" {
        let t0 = Instant::now();
        let mut cmd = self_command("infer")?;
        cmd.arg("--left")
            .arg(format!("{}:{:#x}:{:#x}", l.elf, l.entry, l.size))
            .arg("--right")
            .arg(format!("{}:{:#x}:{:#x}", r.elf, r.entry, r.size))
            .arg("--outs")
            .arg(
                outs.iter()
                    .map(|x| x.to_string())
                    .collect::<Vec<_>>()
                    .join(","),
            )
            .arg("--zone")
            .arg(zone.to_string());
        for c in &l.callees {
            cmd.arg("--left-extra")
                .arg(format!("{:#x}:{:#x}", c.0, c.1));
        }
        for c in &r.callees {
            cmd.arg("--right-extra")
                .arg(format!("{:#x}:{:#x}", c.0, c.1));
        }
        if typed {
            // a typed pair's precondition must follow from the signatures (sigPreOk2): no
            // sample-based buffer facts, the signatures' bounds instead
            cmd.arg("--no-buffer-facts");
        }
        let rr = run(&mut cmd)?;
        res.insert(
            "propose_seconds".into(),
            json!((t0.elapsed().as_secs_f64() * 100.0).round() / 100.0),
        );
        let stderr = String::from_utf8_lossy(&rr.stderr);
        let differs: Vec<String> = stderr
            .lines()
            .filter_map(|x| {
                x.strip_prefix("# ")
                    .filter(|y| y.starts_with("differs"))
                    .map(String::from)
            })
            .collect();
        let stdout = String::from_utf8_lossy(&rr.stdout);
        let cands: Vec<String> = stdout
            .split("---\n")
            .filter(|t| !t.trim().is_empty())
            .filter_map(|t| {
                crate::relcert::text_to_cert(
                    t,
                    Some(outs64.clone()),
                    Some(zone),
                    Some(&l.labels),
                    Some(&r.labels),
                )
                .ok()
                .map(&with_ez)
            })
            .collect();
        res.insert("candidates".into(), json!(cands.len()));
        if cands.is_empty() {
            // nothing to check: the sample runs disagree, or no alignment of the loops was found
            res.insert("verdict".into(), json!("reject"));
            let why = if differs.is_empty() {
                vec![
                    "no certificate proposed (no alignment of the loops fits the sample runs)"
                        .to_string(),
                ]
            } else {
                differs
            };
            res.insert("why".into(), json!(why));
            return Ok(1);
        }
        // the entry facts given (`--pre`, `--sext`, `--range`) and the signatures' bounds join
        // each candidate's precondition and its cuts' facts, as in the Lean proposer
        if o.prove && !o.kernel {
            // one Lean run: the proof module picks the candidate (Houdini, check) and proves it
            let pick = format!(
                "(pickCert codeL DL eL codeR DR eR {pre} {uni} {} [{}] {base}).1",
                if sty { "true" } else { "false" },
                cands.join(", ")
            );
            if g.prove(&pick, false, res)? {
                res.insert("verdict".into(), json!("accept"));
                return Ok(0);
            }
            res.insert("proof".into(), json!("failed"));
        }
        // each candidate with the signatures' entry facts, the facts that are not inductive
        // dropped (Houdini), then the checker; then again with the types' unary facts
        format!(
            "let A := {pre}\n  let U := {uni}\n  let cands : List Cert := [{}]\n  let prep := fun (u : Bool) (X0 : Cert) => houdini {{ X0 with pre := X0.pre ++ A, cuts := X0.cuts.map fun (C : Cut) => {{ C with facts := A ++ C.facts, uniL := if u then U false C.pcL else [], uniR := if u then U true C.pcR else [] }} }} codeL DL eL codeR DR eR 8\n  let first := fun (u : Bool) => cands.foldl (fun (acc : Cert × Bool) (Y0 : Cert) => if acc.2 then acc else let Y := prep u Y0; (Y, chk Y)) ({base}, false)\n  let r := first false\n  let (X, ok) := if r.2 || !{} then r else first true\n{}",
            cands.join(", "),
            if sty { "true" } else { "false" },
            if o.kernel {
                "  let X := if ok then withTableH hand codeL DL eL codeR DR eR X else X"
            } else {
                "  let X := X"
            }
        )
    } else {
        if ez != 0 {
            return Err("--entry-zone needs --infer rust or --cert".into());
        }
        let blocks = if o.paths { "false" } else { "true" };
        let table = if o.kernel { "true" } else { "false" };
        format!(
            "let (X, ok0, blk) := inferBlocks codeL DL eL codeR DR eR {outs_lean} {zone} {pre} {uni} {blocks} {table}\n  IO.println s!\"REL blocks {{blk}}\"\n  -- again with the goals proved by hand, logged (the goal export)\n  let ok := ok0 || chk X\n  let X := if ok && !ok0 && {table} then withTableH hand codeL DL eL codeR DR eR X else X"
        )
    };
    // Stage 1, again while a rejection leaves a new goal and `--goal-rounds` allows (the goal
    // assumed)
    let goal_secs = o.goal_secs.unwrap_or(60);
    let watch = if goal_secs == 0 {
        String::new()
    } else {
        format!("let _ ← IO.asTask (watchGoals log {goal_secs} stop) .dedicated")
    };
    // the goals in the header of the run (the others were found by it)
    let mut in_head = goals.len();
    let mut round = 0u32;
    let (lr, ok) = loop {
        let stage1 = format!(
        "{}
#eval do
  let log ← GoalLog.new
  let stop ← IO.mkRef false
  {watch}
  let chk := fun (Y : Cert) => checkG hand log codeL DL eL codeR DR eR Y
  {make}
  stop.set true
  IO.println s!\"REL verdict {{ok && {}}}\"
  if !ok then
    if let some e ← log.last.get then IO.println s!\"REL goal {{litsLean e}}\"
  {}
  {}
  if !X.cuts.isEmpty || ((loopCands codeL DL).isEmpty && (loopCands codeR DR).isEmpty) then
    IO.println s!\"REL paths {{pathCount X codeL DL eL codeR DR eR}}\"
  IO.println s!\"REL unis {{(X.cuts.map fun (C : Cut) => C.uniL.length + C.uniR.length).foldl (· + ·) 0}}\"
  IO.println s!\"REL cert {{X.toLean}}\"
  IO.println \"REL end\"
  -- (without cuts a loop cannot be explored: no reasons then)
  if !ok && (!X.cuts.isEmpty || ((loopCands codeL DL).isEmpty && (loopCands codeR DR).isEmpty)) then
    for l in explain codeL DL eL codeR DR eR X do IO.println s!\"REL why {{l}}\"
",
        g.head,
        if o.kernel {
            "checkVH codeL DL eL codeR DR eR X hand"
        } else {
            "true"
        },
        if typed { "IO.println s!\"REL weaker {sigWeaker sigL sigR}\"" } else { "pure ()" },
        if typed { "IO.println s!\"REL uniok {X.uniOkWith fnL fnR}\"" } else { "pure ()" },
    );
        let f1 = tmp.join("Stage1.lean");
        write(&f1, &stage1)?;
        // Verify's proposal uses #eval, and its certificate is checked separately by the kernel.
        let lr = run_lean_with_mem(&f1, !o.replacement, None, o.replacement);
        res.insert("infer_seconds".into(), json!(lr.secs));
        if o.replacement {
            if let Some(status) = replacement_lean_failure(&lr) {
                res.insert("status".into(), json!(status));
                res.insert("error".into(), json!(lr.out.trim()));
                return Ok(if status == "resource-limit" { 5 } else { 6 });
            }
        }
        let verdict = rel_line(&lr.out, "verdict")
            .filter(|_| !o.replacement || lr.success() && errors(&lr.out).is_empty());
        let Some(verdict) = verdict else {
            let err = lean_diagnostic(&lr.out);
            res.insert("verdict".into(), json!("lean-error"));
            res.insert("error".into(), json!(err));
            return Ok(if o.replacement { 6 } else { 2 });
        };
        let ok = verdict.trim() == "true";
        // a named proof that does not state its goal (or does not check) is an error, not a
        // goal left open
        if g.goals {
            let errs = errors(&lr.out);
            if !errs.is_empty() {
                res.insert("verdict".into(), json!("lean-error"));
                res.insert(
                    "error".into(),
                    json!(format!(
                        "the goals' proofs (hg_NAME_ok : HandGoal hg_NAME := PROOF) do not check: {}",
                        errs.join("; ").chars().take(2000).collect::<String>()
                    )),
                );
                return Ok(2);
            }
        }
        // the goals: each one undecided after `goal_secs` s, and the one a rejection left open;
        // each tried with the tactics
        let mut found: Vec<(String, String, String)> = Vec::new();
        for line in lr.out.lines() {
            if let Some((secs, lits)) = line
                .strip_prefix("REL slow ")
                .and_then(|x| x.split_once(' '))
            {
                found.push((
                    "slow".into(),
                    lits.to_string(),
                    format!("undecided after {secs} s"),
                ));
            }
        }
        if !ok {
            if let Some(lits) = rel_line(&lr.out, "goal") {
                found.push((
                    "goal".into(),
                    lits.to_string(),
                    format!("the goal the rejection left open (round {})", round + 1),
                ));
            }
        }
        let mut fresh = None;
        for (kind, lits, why) in found {
            if goals.iter().any(|x| x.lits == lits) {
                continue;
            }
            let name = format!("{kind}_{}", goals.len() + 1);
            let proof = auto_goal(&name, &lits, o.kernel, tmp)?;
            if kind == "goal" {
                fresh = Some(proof.proved());
            }
            goals.push(GoalItem {
                name,
                lits,
                proof,
                found: Some(why),
            });
        }
        // again with the goal: while `--goal-rounds` allows, or (a few times) when a tactic
        // proved it
        if !ok
            && fresh.is_some_and(|auto| round < o.goal_rounds || auto && round < o.goal_rounds + 8)
        {
            round += 1;
            in_head = goals.len();
            g.head = mk_head(&goals)?;
            g.goals = true;
            continue;
        }
        break (lr, ok);
    };
    res.insert("goal_rounds".into(), json!(round));
    // the report, as for the rewrite lemmas of `--lemmas`: how each goal is proved, the slots
    if !goals.is_empty() {
        let how: Map<String, Value> = goals
            .iter()
            .map(|x| (x.name.clone(), json!(x.proof.how())))
            .collect();
        res.insert("lemma_proofs".into(), Value::Object(how));
    }
    let mut slots_path = None;
    if goals.iter().any(|x| x.found.is_some() || !x.proof.proved()) {
        let (lem, slots) = write_goal_files(o.lemmas.as_deref(), &goals, tmp)?;
        res.insert("lemma_slots".into(), json!(slots.to_string_lossy()));
        res.insert("goals_file".into(), json!(lem.to_string_lossy()));
        res.insert(
            "open_goals".into(),
            json!(
                goals
                    .iter()
                    .filter(|x| x.found.is_some())
                    .map(|x| format!(
                        "{}: {} ({}; {})",
                        x.name,
                        crate::relcert::explain_text(&x.lits),
                        x.found.as_deref().unwrap_or_default(),
                        x.proof.how()
                    ))
                    .collect::<Vec<_>>()
            ),
        );
        slots_path = Some(slots);
    }
    let slots_s = slots_path
        .as_ref()
        .map(|s| s.to_string_lossy().into_owned())
        .unwrap_or_default();
    let lem_s = tmp.join("goals.lem").to_string_lossy().into_owned();
    let assumed: Vec<&str> = goals[..in_head]
        .iter()
        .filter(|x| !x.proof.proved())
        .map(|x| x.name.as_str())
        .collect();
    if ok && !assumed.is_empty() {
        res.insert("verdict".into(), json!("accept (checker)"));
        res.insert(
            "note".into(),
            json!(format!(
                "the path checker accepts; goals without a Lean proof: {}; fill the slots in {slots_s} and name the proofs in {lem_s} (proof lean FILE THEOREM) for a theorem",
                assumed.join(", ")
            )),
        );
        return Ok(0);
    }
    if !ok && goals.iter().any(|x| x.found.is_some()) {
        res.insert(
            "goal_note".into(),
            json!(format!(
                "the checker could not decide the goals in {lem_s}: pass --lemmas {lem_s} to use them (a goal without a proof is assumed: verdict accept (checker)); the slots of the open ones are in {slots_s}"
            )),
        );
    }
    let cert = rel_cert(&lr.out).ok_or("no certificate printed")?;
    res.insert(
        "verdict".into(),
        json!(if ok { "accept" } else { "reject" }),
    );
    if let Some(p) = rel_line(&lr.out, "paths") {
        let nums: Vec<u64> = p
            .trim_matches(|c| c == '(' || c == ')')
            .split(',')
            .filter_map(|x| x.trim().parse().ok())
            .collect();
        if nums.len() == 2 {
            res.insert("paths_max".into(), json!(nums[0]));
            res.insert("paths".into(), json!(nums[1]));
        }
    }
    if let Some(u) = rel_line(&lr.out, "unis").and_then(|u| u.trim().parse::<u64>().ok()) {
        res.insert("uni_facts".into(), json!(u));
    }
    if typed && rel_line(&lr.out, "uniok").is_some_and(|u| u.trim() != "true") {
        res.insert("verdict".into(), json!("reject"));
        res.insert(
            "why".into(),
            json!(["the types at the cuts do not entail the unary facts"]),
        );
        return Ok(1);
    }
    let weaker = rel_line(&lr.out, "weaker").is_some_and(|w| w.trim() == "true");
    if typed {
        res.insert("pre_weaker".into(), json!(weaker));
    }
    res.insert(
        "blocks".into(),
        json!(rel_line(&lr.out, "blocks").is_some_and(|b| b.trim() == "true")),
    );
    res.insert("nodes".into(), json!(cert.matches("pcL :=").count()));
    let why: Vec<String> = lr
        .out
        .lines()
        .filter_map(|x| x.strip_prefix("REL why "))
        .map(crate::relcert::explain_text)
        .collect();
    res.insert("why".into(), json!(why));
    let cert_lean = tmp.join("cert.lean");
    write(&cert_lean, &format!("{cert}\n"))?;
    // the certificate as text: what to edit when it is rejected (then `--cert cert.txt`)
    match crate::relcert::cert_to_text(&cert, Some(&l.labels), Some(&r.labels)) {
        Ok(t) => {
            let p = tmp.join("cert.txt");
            write(&p, &t)?;
            res.insert("cert_text".into(), json!(p.to_string_lossy()));
        }
        Err(e) => {
            res.insert("cert_text_error".into(), json!(e));
        }
    }
    if !ok || !o.prove {
        if ok {
            res.insert("cert".into(), json!(cert_lean.to_string_lossy()));
        }
        return Ok(if ok { 0 } else { 1 });
    }
    let good = g.prove(&cert, weaker, res)?;
    if !good {
        res.insert("verdict".into(), json!("not-proved"));
    }
    Ok(if good { 0 } else { 1 })
}

// ---------------------------------------------------------------------------------------------
// The command

fn side_json(s: &Side) -> Value {
    json!({
        "src": s.src, "fn": s.func, "base": s.base, "words": s.words, "entry": s.entry, "size": s.size,
        "elf": s.elf, "labels": s.labels,
        "export": s.export.as_ref().map(|(t, ns, id)| json!({"text": t, "ns": ns, "ident": id})),
    })
}

/// The stack zone: `--zone`, else the larger `stack` of the two signatures.
fn zone_of(o: &Opts, l: &Side, r: &Side) -> u64 {
    if let Some(z) = o.zone {
        return z;
    }
    let mut z = 0u64;
    for s in [l, r] {
        if let Ok(t) = std::fs::read_to_string(&s.src) {
            for line in t.lines() {
                if let Some(rest) = line.trim_start().strip_prefix("#:") {
                    let ws: Vec<&str> = rest.split_whitespace().collect();
                    if ws.first() == Some(&"stack") {
                        if let Some(n) = ws.get(1).and_then(|n| n.parse::<u64>().ok()) {
                            z = z.max(n);
                        }
                    }
                }
            }
        }
        if let Some((t, _, id)) = &s.export {
            let tail = t.split(&format!("def sig_{id} : Sig")).last().unwrap_or("");
            if let Some(i) = tail.find("stack := ") {
                let n: String = tail[i + 9..]
                    .chars()
                    .take_while(|c| c.is_ascii_digit())
                    .collect();
                if let Ok(n) = n.parse::<u64>() {
                    z = z.max(n);
                }
            }
        }
    }
    z
}

/// The hash is computed on the bytes that supplied the theorem's code words.
fn replacement_image(side: &Side) -> Result<Vec<u8>, String> {
    let bytes = std::fs::read(&side.elf).map_err(|e| format!("{}: {e}", side.elf))?;
    if format!("{:x}", Sha256::digest(&bytes)) != side.elf_sha256 {
        return Err(format!(
            "linked image changed during verification: {}",
            side.elf
        ));
    }
    Ok(bytes)
}

/// Run `prove`: the JSON verdict (printed by the caller) and the exit code.
pub fn prove(o: &Opts) -> Result<(Map<String, Value>, u8), String> {
    let tmp = match &o.keep {
        Some(k) if o.replacement => {
            std::fs::create_dir_all(k).map_err(|e| format!("{k}: {e}"))?;
            lean_runtime::workspace("relcheck-", Some(Path::new(k)))
                .map_err(|e| format!("proof workspace: {e}"))?
                .keep()
        }
        Some(k) => PathBuf::from(k),
        None => lean_runtime::workspace("relcheck-", None)
            .map_err(|e| format!("proof workspace: {e}"))?
            .keep(),
    };
    std::fs::create_dir_all(&tmp).map_err(|e| e.to_string())?;
    let tmp = tmp.canonicalize().map_err(|e| e.to_string())?;
    let l = side(&o.left, "left", &tmp)?;
    let r = side(&o.right, "right", &tmp)?;
    let a64 = crate::a64::is_a64(&l) || crate::a64::is_a64(&r);
    let thumb = crate::thumb::is_thumb(&l) || crate::thumb::is_thumb(&r);
    match o.target.as_deref() {
        Some("aarch64") if !a64 => {
            return Err(format!(
                "--target aarch64, but {} is not an AArch64 ELF",
                l.elf
            ));
        }
        Some("thumb") if !thumb => {
            return Err(format!(
                "--target thumb, but {} is not an ARM/Thumb ELF",
                l.elf
            ));
        }
        Some("riscv64") if a64 || thumb => {
            return Err("--target riscv64, but the sides are not RISC-V".into());
        }
        _ => {}
    }
    if o.replacement {
        let mut res = Map::new();
        res.insert("left".into(), json!(format!("{}:{}", l.src, l.func)));
        res.insert("right".into(), json!(format!("{}:{}", r.src, r.func)));
        res.insert("dir".into(), json!(tmp));
        for side in [&l, &r] {
            let bytes = replacement_image(side)?;
            let elf = nocompiler_rv::elf::Elf::parse(&bytes).map_err(|e| e.to_string())?;
            if elf.machine != nocompiler_rv::elf::EM_RISCV {
                res.insert("status".into(), json!("unsupported"));
                res.insert(
                    "error".into(),
                    json!("replacement proofs currently support RV64"),
                );
                return Ok((res, 4));
            }
            let text = match nocompiler_rv::Text::of_elf(&bytes) {
                Ok(text) => text,
                Err(error) => {
                    res.insert("status".into(), json!("unsupported"));
                    res.insert("error".into(), json!(error));
                    return Ok((res, 4));
                }
            };
            let symbol = elf
                .symbols
                .iter()
                .find(|s| s.name == side.func && s.shndx != 0);
            let in_text = symbol.is_some_and(|s| {
                elf.sections
                    .get(usize::from(s.shndx))
                    .is_some_and(|sec| sec.name == ".text")
            }) && side.size != 0
                && side.size % 4 == 0
                && side
                    .entry
                    .checked_sub(text.text_addr)
                    .is_some_and(|offset| {
                        offset % 4 == 0
                            && offset
                                .checked_add(side.size)
                                .is_some_and(|end| end <= 4 * text.text.len() as u64)
                    });
            if !in_text {
                res.insert("status".into(), json!("unsupported"));
                res.insert(
                    "error".into(),
                    json!("selected function is outside aligned RV64 .text"),
                );
                return Ok((res, 4));
            }
        }
        res.insert("target".into(), json!("riscv64"));
        if !typed_pair(&l, &r) {
            res.insert(
                "error".into(),
                json!("both RV64 functions must pass the typed safety checker"),
            );
            return Ok((res, 1));
        }
        let source = std::fs::read_to_string(tmp.join("left.s")).map_err(|e| e.to_string())?;
        let prog = nocompiler_typed::asm::parse(&source).map_err(|e| e.msg)?;
        let (sig, _) = prog
            .sigs
            .iter()
            .find(|(sig, _)| sig.name == l.func)
            .ok_or("original function has no typed contract")?;
        let mut outs = vec![10];
        for out in &sig.outs {
            if !outs.contains(&out.reg.0) {
                outs.push(out.reg.0);
            }
        }
        let zone = u64::try_from(sig.stack.unwrap_or(0)).map_err(|_| "invalid stack size")?;
        res.insert(
            "observations".into(),
            json!({"registers": outs, "stack_bytes": zone}),
        );
        res.insert(
            "images".into(),
            json!({
                "original": {"path": l.elf, "sha256": l.elf_sha256},
                "replacement": {"path": r.elf, "sha256": r.elf_sha256},
            }),
        );
        let code = general(o, &l, &r, &outs, zone, true, &tmp, &mut res)?;
        if code == 0 {
            for side in [&l, &r] {
                replacement_image(side)?;
            }
        }
        return Ok((res, code));
    }
    if a64 {
        // AArch64 (the linked ELF's machine): the AArch64 relational checker
        if o.entry_zone != 0 {
            return Err("--entry-zone: RISC-V only".into());
        }
        if !(crate::a64::is_a64(&l) && crate::a64::is_a64(&r)) {
            return Err("the two sides are for different targets (one is AArch64)".into());
        }
        crate::relcert::set_a64(true);
        let outs_v = crate::a64::outs(o)?;
        let zone = zone_of(o, &l, &r);
        let mut res = Map::new();
        res.insert("left".into(), json!(format!("{}:{}", l.src, l.func)));
        res.insert("right".into(), json!(format!("{}:{}", r.src, r.func)));
        res.insert("dir".into(), json!(tmp.to_string_lossy()));
        if o.sides {
            res.insert("verdict".into(), json!("sides"));
            res.insert(
                "sides".into(),
                json!({"L": side_json(&l), "R": side_json(&r)}),
            );
            return Ok((res, 3));
        }
        let code = crate::a64::general(o, &l, &r, &outs_v, zone, &tmp, &mut res)?;
        return Ok((res, code));
    }
    if thumb {
        if o.entry_zone != 0 {
            return Err("--entry-zone: RISC-V only".into());
        }
        if !(crate::thumb::is_thumb(&l) && crate::thumb::is_thumb(&r)) {
            return Err("the two sides are for different targets (one is Thumb)".into());
        }
        crate::relcert::set_thumb(true);
        let outs_v = crate::thumb::outs(o)?;
        let zone = zone_of(o, &l, &r);
        let mut res = Map::new();
        res.insert("left".into(), json!(format!("{}:{}", l.src, l.func)));
        res.insert("right".into(), json!(format!("{}:{}", r.src, r.func)));
        res.insert("dir".into(), json!(tmp.to_string_lossy()));
        if o.sides {
            res.insert("verdict".into(), json!("sides"));
            res.insert(
                "sides".into(),
                json!({"L": side_json(&l), "R": side_json(&r)}),
            );
            return Ok((res, 3));
        }
        let code = crate::thumb::general(o, &l, &r, &outs_v, zone, &tmp, &mut res)?;
        return Ok((res, code));
    }
    let typed = l.export.is_some() && r.export.is_some();
    if o.require_typed && !typed {
        let missing = [&l, &r]
            .into_iter()
            .filter(|side| side.export.is_none())
            .map(|side| format!("{}:{}", side.src, side.func))
            .collect::<Vec<_>>()
            .join(", ");
        return Err(format!("missing required typed export: {missing}"));
    }
    let outs_v: Vec<u8> = o
        .outs
        .split(',')
        .filter(|x| !x.trim().is_empty())
        .map(reg)
        .collect::<Result<_, _>>()?;
    let outs = format!(
        "[{}]",
        outs_v
            .iter()
            .map(|x| x.to_string())
            .collect::<Vec<_>>()
            .join(", ")
    );
    let zone = zone_of(o, &l, &r);
    let mut res = Map::new();
    res.insert("left".into(), json!(format!("{}:{}", l.src, l.func)));
    res.insert("right".into(), json!(format!("{}:{}", r.src, r.func)));
    res.insert("typed".into(), json!(typed));
    res.insert("dir".into(), json!(tmp.to_string_lossy()));
    if o.bv && o.entry_zone != 0 {
        return Err("--entry-zone does not apply to --bv".into());
    }
    if o.bv {
        let ok = prove_bv(o, &l, &r, &outs_v, &tmp, &mut res)?;
        res.insert(
            "verdict".into(),
            json!(if ok { "accept" } else { "reject" }),
        );
        return Ok((res, if ok { 0 } else { 1 }));
    }
    // straight-line pairs: the shared-graph checkers first, typed or not (for a typed pair with
    // the regions from the signature they prove total equivalence under the signatures, both
    // functions memory safe); the path checker handles the rest
    if !o.no_dag && o.entry_zone == 0 && o.cert.is_none() && straight(&l) && straight(&r) {
        if prove_dag(o, &l, &r, &outs, zone, &tmp, &mut res)? {
            res.insert("verdict".into(), json!("accept"));
            return Ok((res, 0));
        }
        let mut regs: Vec<String> = if !o.region.is_empty() {
            o.region
                .iter()
                .map(|x| region(x))
                .collect::<Result<_, _>>()?
        } else {
            sig_regions(&l).map(|x| x.0).unwrap_or_default()
        };
        if zone > 0 {
            regs.push(stack_region(zone));
        }
        if let Some(got) = check_dagn(o, &l, &r, &outs, zone, &regs, &tmp, &mut res)? {
            res.insert(
                "verdict".into(),
                json!(if got == "proved" {
                    "accept"
                } else {
                    "accept (checker)"
                }),
            );
            return Ok((res, 0));
        }
    }
    if o.sides {
        // the sides alone (images, labels), no general checker: for tests of the certificate format
        res.insert("verdict".into(), json!("sides"));
        res.insert(
            "sides".into(),
            json!({"L": side_json(&l), "R": side_json(&r)}),
        );
        return Ok((res, 3));
    }
    let code = general(o, &l, &r, &outs_v, zone, typed, &tmp, &mut res)?;
    Ok((res, code))
}

/// `nocompiler-rel link FILE.s[:fn] DIR [TAG]`: assemble and link one side as `prove` does,
/// and print `ELF:ENTRY:SIZE` (what `nocompiler-rel check`/`infer` take).
pub fn link_main(args: &[String]) -> std::process::ExitCode {
    let (Some(spec), Some(dir)) = (args.first(), args.get(1)) else {
        eprintln!("usage: nocompiler-rel link FILE.s[:fn] DIR [TAG]");
        return std::process::ExitCode::from(2);
    };
    let tag = args.get(2).map(String::as_str).unwrap_or("side");
    if let Err(e) = std::fs::create_dir_all(dir) {
        eprintln!("{dir}: {e}");
        return std::process::ExitCode::from(2);
    }
    match side(spec, tag, Path::new(dir)) {
        Ok(s) => {
            println!("{}:{:#x}:{:#x}", s.elf, s.entry, s.size);
            std::process::ExitCode::SUCCESS
        }
        Err(e) => {
            eprintln!("{e}");
            std::process::ExitCode::from(1)
        }
    }
}

/// `nocompiler-rel prove …`
pub fn main(args: &[String]) -> std::process::ExitCode {
    let o = match parse_args(args) {
        Ok(o) => o,
        Err(e) => {
            eprintln!("{e}");
            return std::process::ExitCode::from(2);
        }
    };
    match prove(&o) {
        Ok((res, code)) => {
            println!("{}", Value::Object(res));
            std::process::ExitCode::from(code)
        }
        Err(e) => {
            eprintln!("{e}");
            std::process::ExitCode::from(2)
        }
    }
}

/// The verdict in one line: both functions memory safe and equivalent (total), equivalent only
/// (and why safety is not established), or rejected.
pub fn summary(res: &Map<String, Value>) -> String {
    let s = |k: &str| res.get(k).and_then(|v| v.as_str()).unwrap_or("");
    let verdict = s("verdict");
    let proof = s("proof");
    if verdict == "not-proved" {
        let detail = s("error");
        return if detail.is_empty() {
            "not proved: the checker accepted but Lean did not establish the theorem".into()
        } else {
            format!(
                "not proved: the checker accepted but Lean did not establish the theorem: {detail}"
            )
        };
    }
    let theorem = !proof.is_empty() && !verdict.contains("checker");
    if !verdict.starts_with("accept") {
        let why = res
            .get("why")
            .map(|w| w.to_string())
            .unwrap_or_else(|| s("error").to_string());
        return format!("rejected: not shown equivalent {why}")
            .trim_end()
            .to_string();
    }
    let safe = res.get("safe").and_then(|v| v.as_bool());
    if theorem && proof == "total" && safe != Some(false) {
        return "safe and equivalent: a Lean theorem (total: both functions terminate, are memory safe, and agree)".into();
    }
    let what = if theorem {
        format!("equivalent: a Lean theorem ({proof})")
    } else {
        "equivalent by the checker (no Lean theorem yet)".into()
    };
    let note = [s("safe_error"), s("safe_note")]
        .into_iter()
        .find(|x| !x.is_empty())
        .unwrap_or("the functions have no typed signatures (add #: signatures for memory safety)");
    format!("{what}; memory safety not established: {note}")
}

/// Prove that the candidate replaces the original: the strongest theorem available for the
/// inputs (ISA from the ELF), reported with the level it reaches and the assumptions left.
#[derive(clap::Args)]
pub struct VerifyArgs {
    /// The original: a linked ELF file with `:FUNCTION[,FUNCTION…]` or `:START:END`, or RV64
    /// assembly `FILE.s[:FUNCTION]`.
    left: String,
    /// The candidate: assembly `FILE.s[:FUNCTION]` (one per function, comma-separated), or a
    /// linked ELF file.
    right: String,
    /// Store proof artifacts under this directory.
    #[arg(long)]
    keep: Option<String>,
    /// Two ELF files: also prove that they are equal outside the replaced region (both
    /// ET_EXEC, the functions at the same address).
    #[arg(long)]
    in_place: bool,
    /// A Lean module exporting `MODULE.certificate`, the proof to bind to the two ELF files
    /// (AArch64, Thumb-2; a Thumb pair without it uses the certified firmware pair).
    #[arg(long, value_name = "MODULE", conflicts_with = "in_place")]
    certificate: Option<String>,
    /// Write the generated Lean modules without building them (no theorem).
    #[arg(long)]
    no_build: bool,
    /// (deprecated: the ISA comes from the ELF) Thumb-2 firmware pair.
    #[arg(long, hide = true, conflicts_with_all = ["in_place", "a64_l4"])]
    thumb_l4: bool,
    /// (deprecated: --certificate) Thumb-2 certificate module.
    #[arg(long, hide = true)]
    thumb_l4_certificate: Option<String>,
    /// (deprecated: --certificate) AArch64 certificate module.
    #[arg(long, hide = true, value_name = "MODULE", conflicts_with = "in_place")]
    a64_l4: Option<String>,
    /// Several functions of one RV64 ELF (`ORIG.elf:F1,F2 C1.s,C2.s`): a hand-written region
    /// equivalence `FUNC=Module.theorem` used for FUNC in place of the checks (repeatable;
    /// docs/rel/multi-region.md).
    #[arg(long, value_name = "FUNC=THEOREM")]
    region_proof: Vec<String>,
    /// Several functions: the Lean module name of the generated instance (`L4Gen.<NAME>`).
    #[arg(long, value_name = "NAME")]
    name: Option<String>,
    /// Several functions: the Lean project directory.
    #[arg(long, default_value = "lean")]
    lean: String,
    /// (deprecated: modules are built unless --no-build)
    #[arg(long, hide = true)]
    build: bool,
    /// Several functions: replace existing generated modules.
    #[arg(long)]
    overwrite: bool,
}

/// The Lean name of a generated instance: the ELF's stem (and the function), alphanumeric,
/// starting with a capital.
fn l4_name(elf: &str, func: Option<&str>) -> String {
    let stem = std::path::Path::new(elf)
        .file_stem()
        .and_then(|s| s.to_str())
        .unwrap_or("Multi");
    let mut out = String::new();
    for part in std::iter::once(stem).chain(func) {
        let mut cs: Vec<char> = part.chars().filter(|c| c.is_ascii_alphanumeric()).collect();
        if let Some(c) = cs.first_mut() {
            *c = c.to_ascii_uppercase();
        }
        out.extend(cs);
    }
    if out.starts_with(|c: char| c.is_ascii_uppercase()) {
        out
    } else {
        format!("M{out}")
    }
}

/// The ELF machine of a file (`e_machine`), if it is an ELF file.
fn elf_machine(path: &str) -> Option<u16> {
    use std::io::Read;
    let mut head = [0u8; 20];
    std::fs::File::open(path).ok()?.read_exact(&mut head).ok()?;
    (head[..4] == *b"\x7fELF").then(|| u16::from_le_bytes([head[18], head[19]]))
}

const EM_ARM: u16 = 40;
const EM_AARCH64: u16 = 183;
const EM_RISCV: u16 = 243;

/// The hypotheses of the generated L4 theorem (`l4_contracts` in `DIR/Main.lean`): each binder
/// `(hX : …)`, as an input contract of the original program or an environment assumption.
fn l4_assumptions(dir: &str) -> Vec<Value> {
    let Ok(text) = std::fs::read_to_string(std::path::Path::new(dir).join("Main.lean")) else {
        return vec![];
    };
    let Some(start) = text.find("theorem l4_contracts") else {
        return vec![];
    };
    let end = text[start..].find(":=").map_or(text.len(), |e| start + e);
    let stmt = &text[start..end];
    let mut out = Vec::new();
    let mut depth = 0i32;
    let mut cur = String::new();
    for ch in stmt.chars() {
        match ch {
            '(' => {
                if depth == 0 {
                    cur.clear();
                } else {
                    cur.push(ch);
                }
                depth += 1;
            }
            ')' => {
                depth -= 1;
                if depth == 0 {
                    if let Some((name, ty)) = cur.split_once(" : ") {
                        let name = name.trim();
                        if name.starts_with('h') || name == "aux" {
                            let ty = ty.split_whitespace().collect::<Vec<_>>().join(" ");
                            let head = ty.split_whitespace().next().unwrap_or("");
                            let kind =
                                if matches!(head, "EnvLocal" | "Linux.Coupled") || name == "aux" {
                                    "environment"
                                } else {
                                    "input-contract"
                                };
                            out.push(json!({"name": name, "kind": kind, "statement": ty}));
                        }
                    }
                } else {
                    cur.push(ch);
                }
            }
            _ if depth > 0 => cur.push(ch),
            _ => {}
        }
    }
    out
}

/// `ORIG.elf:F1,F2,…`: the ELF and the function names, when more than one (or one, with a
/// hand-written region proof, which the multi-region instance takes).
fn multi_functions(left: &str, region_proof: bool) -> Option<(&str, Vec<&str>)> {
    let (elf, fs) = left.rsplit_once(':')?;
    if !fs.contains(',') && !(region_proof && elf_machine(elf) == Some(EM_RISCV)) {
        return None;
    }
    Some((elf, fs.split(',').collect()))
}

impl VerifyArgs {
    /// `verify ORIG.elf:FUNC CAND.s` (or `ORIG.elf:START:END`), RV64: the generated L4
    /// instance (`l4gen`), built.
    fn run_l4(&self) -> (serde_json::Map<String, Value>, u8) {
        let mut res = serde_json::Map::new();
        let (elf, what) = self.left.split_once(':').unwrap_or((&self.left, ""));
        let func = (!what.contains(':') && !what.is_empty()).then_some(what);
        let args = crate::l4gen::L4Args {
            region: self.left.clone(),
            cand: self.right.clone(),
            name: self
                .name
                .clone()
                .unwrap_or_else(|| l4_name(elf, func.or(Some("Region")))),
            lean: self.lean.clone().into(),
            keep: self.keep.clone().map(Into::into),
            build: !self.no_build,
            force: false,
            overwrite: self.overwrite,
            region_proof: None,
            ..Default::default()
        };
        match args.generate() {
            Ok(Value::Object(m)) => {
                // Verified only through the audit (`l4gen::ProofBuild`): built is not enough.
                let verified = m.get("verified").and_then(Value::as_bool) == Some(true);
                let dir = m
                    .get("dir")
                    .and_then(Value::as_str)
                    .unwrap_or("")
                    .to_owned();
                res.extend(m);
                res.insert("assumptions".into(), json!(l4_assumptions(&dir)));
                if verified {
                    res.insert("status".into(), json!("verified-l4"));
                    (res, 0)
                } else if self.no_build {
                    res.insert("status".into(), json!("generated"));
                    (res, 0)
                } else {
                    res.insert("status".into(), json!("not-established"));
                    res.insert("reason".into(), json!("audit-failed"));
                    res.insert(
                        "error".into(),
                        json!("built without an accepted proof audit"),
                    );
                    (res, 1)
                }
            }
            Ok(v) => {
                res.insert("status".into(), json!("tool-error"));
                res.insert("error".into(), json!(format!("unexpected report {v}")));
                (res, 6)
            }
            Err(e) => {
                res.insert("status".into(), json!("not-established"));
                res.insert("reason".into(), json!(l4_failure_reason(&e)));
                res.insert("error".into(), json!(e));
                (res, 1)
            }
        }
    }

    /// `verify ORIG.elf:F1,F2 C1.s,C2.s`: the multi-region L4 instance (`l4multi`).
    fn run_multi(&self, elf: &str, fs: &[&str]) -> (serde_json::Map<String, Value>, u8) {
        let mut res = serde_json::Map::new();
        let cands: Vec<&str> = self.right.split(',').collect();
        let err = |m: String| {
            let mut r = serde_json::Map::new();
            r.insert("status".into(), json!("invalid-input"));
            r.insert("error".into(), json!(m));
            (r, 3u8)
        };
        if cands.len() != fs.len() {
            return err(format!(
                "{} functions but {} candidates (CANDIDATE is C1.s,C2.s,… in the same order)",
                fs.len(),
                cands.len()
            ));
        }
        let mut proofs = std::collections::BTreeMap::new();
        for p in &self.region_proof {
            match p.split_once('=') {
                Some((f, t)) if fs.contains(&f) => {
                    proofs.insert(f, t);
                }
                _ => {
                    return err(format!(
                        "--region-proof {p}: expected FUNC=THEOREM, FUNC one of {fs:?}"
                    ));
                }
            }
        }
        let regions = fs
            .iter()
            .zip(&cands)
            .map(|(f, c)| match proofs.get(f) {
                Some(t) => format!("{f}:{c}@{t}"),
                None => format!("{f}:{c}"),
            })
            .collect();
        let name = self.name.clone().unwrap_or_else(|| l4_name(elf, None));
        let spec = crate::l4multi::MultiSpec {
            elf: elf.to_owned(),
            regions,
            name,
            lean: self.lean.clone().into(),
            keep: self.keep.clone().map(Into::into),
            build: !self.no_build,
            force: false,
            overwrite: self.overwrite,
        };
        match spec.generate() {
            Ok(v) => {
                let verified = v.get("verified").and_then(Value::as_bool) == Some(true);
                res.insert(
                    "status".into(),
                    json!(if verified {
                        "verified-l4"
                    } else if self.no_build {
                        "generated"
                    } else {
                        "not-established"
                    }),
                );
                if !verified && !self.no_build {
                    res.insert("reason".into(), json!("audit-failed"));
                }
                if let Value::Object(m) = v {
                    let dir = m
                        .get("dir")
                        .and_then(Value::as_str)
                        .unwrap_or("")
                        .to_owned();
                    res.extend(m);
                    res.insert("assumptions".into(), json!(l4_assumptions(&dir)));
                }
                let code = if verified || self.no_build { 0 } else { 1 };
                (res, code)
            }
            Err(e) => {
                res.insert("status".into(), json!("not-established"));
                res.insert("reason".into(), json!(l4_failure_reason(&e)));
                res.insert("error".into(), json!(e));
                (res, 1)
            }
        }
    }
}

/// Why a generated L4 instance is not established, from its generation error.
fn l4_failure_reason(e: &str) -> &'static str {
    if e.starts_with(crate::l4gen::AUDIT_FAILED) {
        "audit-failed"
    } else if e.starts_with(crate::l4gen::BUILD_FAILED) {
        "build-failed"
    } else if e.contains("not accepted") {
        "checker-incomplete"
    } else {
        "generation-failed"
    }
}

/// The level a verified result reaches (`level`), and the assumptions left (`assumptions`: the
/// generated theorem's, else the result's `hypotheses`).
fn report_level(res: &mut serde_json::Map<String, Value>) {
    let level = match res.get("status").and_then(Value::as_str) {
        Some("verified-l4") => "L4",
        Some("verified-l2") => "L2",
        Some("verified-replacement") => "region",
        _ => return,
    };
    res.insert("level".into(), json!(level));
    if !res.contains_key("assumptions") {
        let hs = res.get("hypotheses").and_then(Value::as_array).cloned();
        res.insert(
            "assumptions".into(),
            json!(
                hs.unwrap_or_default()
                    .iter()
                    .map(assumption)
                    .collect::<Vec<_>>()
            ),
        );
    }
}

/// One entry of a result's `hypotheses` as an assumption `{name, kind, statement?}`: `kind` is
/// `environment` (loading, launch, handoff) or `input-contract` (what the caller guarantees).
fn assumption(h: &Value) -> Value {
    let name = h
        .get("name")
        .or(Some(h))
        .and_then(Value::as_str)
        .unwrap_or_default();
    let kind = match h.get("category").and_then(Value::as_str) {
        Some("input-contract") => "input-contract",
        Some(_) => "environment",
        None if matches!(name, "entries" | "retR" | "pre") => "input-contract",
        None => "environment",
    };
    let mut a = json!({"name": name, "kind": kind});
    if let Some(w) = h.get("what") {
        a["statement"] = w.clone();
    }
    a
}

#[derive(clap::Parser)]
#[command(name = "verify")]
struct VerifyCli {
    #[command(flatten)]
    args: VerifyArgs,
}

pub fn verify_main(args: &[String]) -> std::process::ExitCode {
    use clap::Parser;
    match VerifyCli::try_parse_from(
        std::iter::once("verify").chain(args.iter().map(String::as_str)),
    ) {
        Ok(cli) => cli.args.run(),
        Err(err) => {
            let code = err.exit_code();
            let _ = err.print();
            std::process::ExitCode::from(code as u8)
        }
    }
}

impl VerifyArgs {
    pub fn run(&self) -> std::process::ExitCode {
        // the ISA from the original ELF; the certificate module (or a deprecated flag's)
        let left_elf = crate::deploy::elf_path(&self.left)
            .or_else(|| elf_machine(&self.left).map(|_| self.left.as_str()));
        let right_elf = crate::deploy::elf_path(&self.right)
            .or_else(|| elf_machine(&self.right).map(|_| self.right.as_str()));
        let machine = left_elf.and_then(elf_machine);
        let certificate = self
            .certificate
            .as_deref()
            .or(self.a64_l4.as_deref())
            .or(self.thumb_l4_certificate.as_deref());
        let deployed = if !self.region_proof.is_empty()
            && multi_functions(&self.left, true).is_none()
        {
            Some((
                serde_json::Map::from_iter([
                    ("status".into(), json!("invalid-input")),
                    (
                        "error".into(),
                        json!("--region-proof applies to RV64 ORIG.elf:FUNC[,FUNC] CANDIDATE"),
                    ),
                ]),
                3,
            ))
        } else if let Some((elf, fs)) = multi_functions(&self.left, !self.region_proof.is_empty()) {
            Some(self.run_multi(elf, &fs))
        } else if self.thumb_l4 || machine == Some(EM_ARM) {
            Some(crate::deploy::verify_thumb_l4(
                left_elf.unwrap_or(&self.left),
                right_elf.unwrap_or(&self.right),
                certificate,
                self.keep.as_deref(),
            ))
        } else if let (Some(module), Some(EM_AARCH64)) = (certificate, machine) {
            Some(crate::deploy::verify_a64_l4(
                left_elf.unwrap_or(&self.left),
                right_elf.unwrap_or(&self.right),
                module,
                self.keep.as_deref(),
            ))
        } else if machine == Some(EM_RISCV) && right_elf.is_none() && !self.in_place {
            Some(self.run_l4())
        } else if crate::deploy::is_elf_pair(&self.left, &self.right) {
            Some(crate::deploy::verify(
                &self.left,
                &self.right,
                self.keep.as_deref(),
                self.in_place,
            ))
        } else {
            None
        };
        if let Some((mut res, code)) = deployed {
            report_level(&mut res);
            res.insert("schema_version".into(), json!(1));
            eprintln!("{}", res["status"].as_str().unwrap_or_default());
            println!("{}", Value::Object(res));
            return std::process::ExitCode::from(code);
        }
        if self.in_place {
            let res = json!({"status": "invalid-input", "schema_version": 1,
                "error": "--in-place applies to two linked ELF files"});
            eprintln!("invalid-input");
            println!("{res}");
            return std::process::ExitCode::from(3);
        }
        let o = Opts {
            left: self.left.clone(),
            right: self.right.clone(),
            keep: self.keep.clone(),
            infer: "lean".into(),
            kernel: true,
            prove: true,
            replacement: true,
            ..Opts::default()
        };
        let missing = [&o.left, &o.right].into_iter().find_map(|spec| {
            let (path, _) = source_spec(spec);
            std::fs::read_to_string(&path)
                .err()
                .map(|e| format!("{path}: {e}"))
        });
        let (mut res, code) = if let Some(error) = missing {
            (
                Map::from_iter([
                    ("status".into(), json!("invalid-input")),
                    ("error".into(), json!(error)),
                ]),
                3,
            )
        } else {
            match prove(&o) {
                Ok(result) => result,
                Err(e) => (Map::from_iter([("error".into(), json!(e))]), 6),
            }
        };
        let success = code == 0 && res.get("theorem").is_some();
        let code = if success {
            res.insert("status".into(), json!("verified-replacement"));
            report_level(&mut res);
            0
        } else {
            res.entry("status").or_insert_with(|| {
                json!(if code == 6 {
                    "tool-error"
                } else {
                    "not-established"
                })
            });
            match res["status"].as_str() {
                Some("invalid-input") => 3,
                Some("unsupported") => 4,
                Some("resource-limit") => 5,
                Some("tool-error") => 6,
                _ => 1,
            }
        };
        res.insert("schema_version".into(), json!(1));
        eprintln!("{}", res["status"].as_str().unwrap_or_default());
        println!("{}", Value::Object(res));
        std::process::ExitCode::from(code)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn registers() {
        assert_eq!(reg("a0").unwrap(), 10);
        assert_eq!(reg("a7").unwrap(), 17);
        assert_eq!(reg("s0").unwrap(), 8);
        assert_eq!(reg("fp").unwrap(), 8);
        assert_eq!(reg("s1").unwrap(), 9);
        assert_eq!(reg("s2").unwrap(), 18);
        assert_eq!(reg("s11").unwrap(), 27);
        assert_eq!(reg("t2").unwrap(), 7);
        assert_eq!(reg("t3").unwrap(), 28);
        assert_eq!(reg("t6").unwrap(), 31);
        assert_eq!(reg("x31").unwrap(), 31);
        assert!(reg("a8").is_err());
        assert!(reg("x32").is_err());
    }

    #[test]
    fn regions_and_ints() {
        assert_eq!(region("a0:0:40").unwrap(), "(10, 0, 40, true)");
        assert_eq!(region("sp:-0x10:16").unwrap(), "(2, -16, 16, true)");
        assert_eq!(int0("-31").unwrap(), -31);
        assert_eq!(int0("0x1f").unwrap(), 31);
    }

    #[test]
    fn args() {
        let a: Vec<String> = [
            "L.s:f",
            "R.s:f",
            "--outs",
            "a0,a1",
            "--range",
            "a2:-31:31",
            "--range=a1:0:31",
            "--bv",
            "--prove",
        ]
        .iter()
        .map(|s| s.to_string())
        .collect();
        let o = parse_args(&a).unwrap();
        assert_eq!(o.left, "L.s:f");
        assert_eq!(o.outs, "a0,a1");
        assert_eq!(o.range, vec!["a2:-31:31", "a1:0:31"]);
        assert!(o.bv);
        assert!(parse_args(&["L.s".to_string()]).is_err());
        assert!(
            parse_args(&["L.s".to_string(), "R.s".to_string(), "--bogus".to_string()]).is_err()
        );
    }

    #[test]
    fn scoped_axiom_report_and_trust_modes() {
        use nocompiler_typed::prove::reported_axioms;
        let native_policy = AxiomPolicy::Native(&["native_decide"]);
        let kernel = AxiomPolicy::Kernel;
        let report = |theorem: &str, axioms: &[&str]| {
            format!(
                "NOCOMPILER_AXIOMS {}",
                json!({"theorem": theorem, "axioms": axioms})
            )
        };
        let native = report(
            TOTAL_EQUIV,
            &["propext", "dagN_ok._native.native_decide.ax_1_1"],
        );
        let axs = reported_axioms(&native, TOTAL_EQUIV).unwrap();
        assert!(native_policy.unexpected(&axs).is_empty());
        assert_eq!(kernel.unexpected(&axs), vec![axs[1].clone()]);
        assert!(reported_axioms(&native, PARTIAL_EQUIV).is_none());
        assert!(
            reported_axioms("'total_equiv' depends on axioms: [propext]", TOTAL_EQUIV).is_none()
        );
        assert!(reported_axioms("NOCOMPILER_AXIOMS malformed", TOTAL_EQUIV).is_none());
        assert!(reported_axioms(&format!("{native}\n{native}"), TOTAL_EQUIV).is_none());
        let sorry = reported_axioms(&report(TOTAL_EQUIV, &["sorryAx"]), TOTAL_EQUIV).unwrap();
        assert_eq!(native_policy.unexpected(&sorry), vec!["sorryAx"]);
        assert_eq!(kernel.unexpected(&sorry), vec!["sorryAx"]);
    }

    #[test]
    fn lean_diagnostic_preserves_utf8_at_the_byte_limit() {
        let out = format!("λ{}", "x".repeat(1999));
        assert!(!out.is_char_boundary(out.len() - 2000));
        assert_eq!(lean_diagnostic(&out), &out[2..]);
        assert_eq!(lean_diagnostic("short λ"), "short λ");
        let error = "x.lean:3:4: error: boom";
        let out = format!("{error}\n{out}");
        assert_eq!(lean_diagnostic(&out), error);
        assert_eq!(errors(&out), vec![error]);
    }

    #[test]
    fn table_split_and_markers() {
        let (main, ents) =
            split_table("{ outs := [10], table := [((a, b), [c]), ((d), [])], cuts := [] }")
                .unwrap();
        assert_eq!(
            main,
            "{ outs := [10], table := [ref_0, ref_1], cuts := [] }"
        );
        assert_eq!(
            ents,
            vec!["((a, b), [c])".to_string(), "((d), [])".to_string()]
        );
        let (main, ents) = split_table("{ table := [], x := 1 }").unwrap();
        assert_eq!(main, "{ table := [], x := 1 }");
        assert!(ents.is_empty());
        let out = "noise\nREL verdict true\nREL cert { a := 1,\n  b := 2 }\nREL end\nREL why x\n";
        assert_eq!(rel_cert(out).unwrap(), "{ a := 1,\n  b := 2 }");
        assert_eq!(rel_line(out, "verdict"), Some("true"));
        assert_eq!(rel_line(out, "weaker"), None);
    }

    #[test]
    fn straight_line() {
        let s = |words: Vec<u32>| Side {
            src: String::new(),
            func: String::new(),
            base: 0x1000,
            size: 4 * words.len() as u64,
            words,
            halfwords: Vec::new(),
            thumb_dsp: false,
            entry: 0x1000,
            elf: String::new(),
            elf_sha256: String::new(),
            labels: BTreeMap::new(),
            callees: Vec::new(),
            export: None,
            signed: false,
        };
        assert!(straight(&s(vec![0x00a50533, RET])));
        assert!(!straight(&s(vec![0x00050463, RET]))); // beqz a0
    }
}
