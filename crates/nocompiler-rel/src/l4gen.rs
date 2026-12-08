//! `nocompiler-rel l4`: the L4 theorem instance for replacing one function of a static RV64 ELF
//! in place (docs/implementation/replacement-notes.md §14–16).
//!
//! From `ORIG.elf:START:END` and a typed candidate `CAND.s[:FUNCTION]`, it
//! 1. reads the ELF (static `ET_EXEC`, RV64, no relocation sections, no `PT_DYNAMIC`/`PT_INTERP`),
//!    finds the executable LOAD segment holding the region, and disassembles the region's words
//!    into typed assembly (the candidate's `#:` signature, labels for in-region targets);
//! 2. proves the region pair with `nocompiler-rel prove … --outs <all 31> --zone 0 --infer lean
//!    --kernel`, both sides linked at `START` (an `LD_LLD` wrapper adds `-Ttext=START`);
//! 3. finds the call sites (`auipc ra` + `jalr ra` targeting `START`) and prechecks the scans the
//!    kernel will decide (static jumps into the region, the address-taken scan);
//! 4. writes the Lean modules `L4Gen.<NAME>.{Region, RegionOk, Elf, Parsed, Cfi, Hyps, Addr,
//!    Main}` (a linear import chain, so a build stays sequential); `Main.l4_contracts` is the L4
//!    theorem under the input contracts and the environment assumption only;
//! 5. with `--build`, builds them (through `nc-lean` when it is on `PATH`).

use std::collections::BTreeSet;
use std::fmt::Write as _;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};

use nocompiler_rv::isa::{IOp, Instr, Reg, decode};

mod deadstack;
mod deadx;
pub(crate) mod export;

/// All 31 registers, in the order the region certificate lists them.
/// The registers a caller sees after the call besides the results (RISC-V psABI): the
/// callee-saved `s0`–`s11`, and `ra`, `sp`, `gp`, `tp`.
const ABI_KEPT: &str = "ra,sp,gp,tp,s0,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11";
/// The caller-saved registers (`t0`–`t6`, `a0`–`a7`).
const CALLER_SAVED: [u8; 15] = [5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 28, 29, 30, 31];

/// The result registers of the candidate function's signature (its `out` list, from the typed
/// parser's structured signature), as numbers; `None` for a register other than `a0`–`a7`, or
/// when the file does not parse or has no signature for `fname` (then every register is observed).
fn sig_outs(src: &str, fname: &str) -> Option<Vec<u8>> {
    let prog = nocompiler_typed::asm::parse(src).ok()?;
    let (sig, _) = prog.sigs.iter().find(|(s, _)| s.name == fname)?;
    sig.outs
        .iter()
        .map(|o| (10..=17).contains(&o.reg.0).then_some(o.reg.0))
        .collect()
}
const ALL_OUTS: &str = "a0,a1,a2,a3,a4,a5,a6,a7,ra,sp,gp,tp,t0,t1,t2,s0,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,t3,t4,t5,t6";
/// Text bytes per kernel walk (`walkT`) of the control-flow and immediate-pair scans. A walk's
/// memory grows with its chunk: 0xc000 bytes peaked at 8.8 GB (Person.Addr, benchmarks/optimization/person), 0x3000
/// stays under 3 GB.
const TEXT_CHUNK: u64 = 0x3000;
/// File bytes per kernel walk of the data scan (0x20000 bytes: 4.5 GB; 0x10000 about half).
const DATA_CHUNK: u64 = 0x10000;

#[derive(clap::Args, Default)]
pub struct L4Args {
    /// The original static RV64 ELF and the replaced region: hex addresses (END exclusive), or a
    /// function symbol of the ELF's `.symtab`.
    #[arg(value_name = "ORIG.elf:START:END | ORIG.elf:FUNC")]
    pub(crate) region: String,
    /// The candidate: typed assembly with a `#:` signature header.
    #[arg(value_name = "CAND.s[:FUNCTION]")]
    pub(crate) cand: String,
    /// Annotated assembly for the original region, with the same function name as the candidate.
    /// Its linked words must match the original ELF region.
    #[arg(long)]
    pub(crate) original_asm: Option<PathBuf>,
    /// Independently linked candidate at the original region address, with shared ELF context.
    #[arg(long)]
    pub(crate) linked_candidate: Option<PathBuf>,
    /// Module name: the modules are `L4Gen.<NAME>.*` (an identifier starting with a capital).
    #[arg(long)]
    pub(crate) name: String,
    /// The Lean project directory.
    #[arg(long, default_value = "lean")]
    pub(crate) lean: PathBuf,
    /// Work directory: the disassembled original, the prove artifacts, the candidate ELF.
    #[arg(long)]
    pub(crate) keep: Option<PathBuf>,
    /// Proposer for the region certificate. Lean always checks the resulting certificate.
    #[arg(long, default_value = "lean", value_parser = ["lean", "rust"])]
    pub(crate) infer: String,
    /// Use a supplied region cut certificate instead of inferring one.
    #[arg(long)]
    pub(crate) cert: Option<PathBuf>,
    /// Build the generated modules (`lake build L4Gen.<NAME>.Main`, through `nc-lean` if found).
    #[arg(long)]
    pub(crate) build: bool,
    /// Write the modules even if a precheck of a kernel scan fails.
    #[arg(long)]
    pub(crate) force: bool,
    /// Replace an existing `L4Gen/<NAME>` directory.
    #[arg(long)]
    pub(crate) overwrite: bool,
    /// A hand-written region proof `(module, theorem)` in place of the checker's certificate:
    /// `theorem : ∀ T, RegionEqV R.codeL R.codeR (regionDL R.fnL []) R.fnL.entry
    /// (sigPreRdV R.fnL R.fnR T) Elf.obsV` (Rel/ReplaceMixedDead; the module imports
    /// `L4Gen.<NAME>.Region`). Wired to a CLI flag by the caller.
    #[arg(skip)]
    pub region_proof: Option<(String, String)>,
    /// A hand-written region proof `MODULE:THEOREM` in place of the checker's certificate (sets
    /// `region_proof`): the module imports `L4Gen.<NAME>.Region` (written first by `proof export
    /// ORIG.elf:FUNC CAND.s --name NAME`) and the theorem states `proof export`'s
    /// `Obligation.region_obligation`.
    #[arg(long = "region-proof", value_name = "MODULE:THEOREM")]
    pub(crate) region_proof_arg: Option<String>,
    /// Export only (`proof export ORIG.elf:FUNC CAND.s`): write the region's definitions
    /// (`Region`) and the region equivalence a hand-written proof must give (`Obligation`),
    /// whatever the checkers say; no other module, no build.
    #[arg(skip)]
    pub export_only: bool,
    /// With `export_only`: write one Lean file here (`nocompiler export … -o FILE`,
    /// `l4gen/export.rs`) instead of the `L4Gen.<NAME>` modules.
    #[arg(skip)]
    pub export_file: Option<PathBuf>,
    /// The namespace of `export_file`.
    #[arg(skip)]
    pub export_ns: String,
    /// The region's stack zone: the bytes below the entry `sp` the candidate may leave different
    /// (`prove --zone N`). With `N > 0` they are followed after the region by the stack map
    /// (`Replacement/Mixed/DeadStackScan`, `stackOk`) until the original program overwrites
    /// them, under the obligations H-retsp and H-deadstack.
    #[arg(long, default_value_t = 0)]
    pub(crate) stack_zone: u64,
    /// The registers that may differ after the region (comma-separated ABI names), for the dead
    /// maps' walks; default: the caller-saved registers but the candidate's results. A smaller
    /// set needs the region's certificate (or hand proof) to observe the others.
    #[arg(long, hide = true, value_name = "REGS")]
    pub(crate) dead_regs: Option<String>,
}

/// The kind of a hypothesis the generated L4 theorem keeps, by its binder name in the templates
/// (`Main.lean.in`, `MainDead.lean.in`, `l4multi/Main.lean.in`; a multi-region binder carries the
/// region's number). The L4 theorem starts from the ELF entry with arbitrary input, so nothing
/// is an input precondition: what the original program's runs must satisfy is an obligation of
/// the original program, not a contract of its inputs.
pub(crate) fn l4_hypothesis_kind(name: &str) -> nocompiler_proof::report::AssumptionKind {
    use nocompiler_proof::report::AssumptionKind as K;
    match name.trim_end_matches(|c: char| c.is_ascii_digit()) {
        // both processes start from the same input, choices and auxiliary vector
        "h" | "aux" => K::Deployment,
        // the kernel's answers depend only on what the call reads
        "hloc" => K::Environment,
        // the candidate's readable footprint misses the replaced bytes
        "hrd" => K::CandidateObligation,
        // H-safe, H-term, H-dyn, H-call, H-callsp, H-pre, H-sp, H-miss-rest, H-sysmiss,
        // H-sysdead, and any binder a template adds later: about the original's runs
        _ => K::OriginalProgramObligation,
    }
}

/// The statement a hand-written region proof gives (`--region-proof`), over `L4Gen.<NAME>.R`
/// (`open NoCompiler NoCompiler.Rel NoCompiler.Rel.ReplaceCtxRV64 NoCompiler.Rel.ReplaceMixed`
/// and the instance's `R`). `Elf.region_equiv` takes it with `obsV` unfolded.
pub(crate) fn region_obligation(obs: &str) -> String {
    format!(
        "∀ T : Typed.TokEnv,\n    RegionEqV codeL codeR (regionDL fnL []) fnL.entry (sigPreRdV fnL fnR T)\n      (obsOf [{obs}])"
    )
}

/// The opens `region_obligation` needs, for instance `p`.
pub(crate) fn obligation_opens(p: &str) -> String {
    format!(
        "open NoCompiler NoCompiler.Rel NoCompiler.Rel.ReplaceCtxRV64 NoCompiler.Rel.ReplaceMixed\nopen {p}.R"
    )
}

/// The library modules (`NoCompiler.*`) the generated modules in `dir` import: the audit's
/// trusted roots (the caller adds the generated modules elaborated before any hand-written one).
pub(crate) fn generated_imports(dir: &Path) -> Vec<String> {
    let mut out = BTreeSet::new();
    if let Ok(rd) = fs::read_dir(dir) {
        for e in rd.flatten() {
            let Ok(text) = fs::read_to_string(e.path()) else {
                continue;
            };
            for l in text.lines() {
                if let Some(m) = l.strip_prefix("import ").map(str::trim)
                    && m.starts_with("NoCompiler.")
                {
                    out.insert(m.to_owned());
                }
            }
        }
    }
    out.into_iter().collect()
}

/// Build a generated L4 instance and audit its theorem (`nocompiler_typed::audit`): the proof
/// counts only when the build succeeds, the audit accepts the theorem in kernel mode (standard
/// axioms only, the generated statement, no elaboration-changing hand-written module), and the
/// input files are unchanged. Fail-closed: every other outcome is an error.
pub(crate) struct ProofBuild<'a> {
    pub(crate) lean: &'a Path,
    pub(crate) lean_dir: &'a Path,
    pub(crate) dir: &'a Path,
    pub(crate) keep: &'a Path,
    pub(crate) module: String,
    pub(crate) theorem: String,
    pub(crate) trusted: Vec<String>,
    pub(crate) untrusted: Vec<String>,
    /// `(role, path, sha256)` of each input the theorem is about; re-hashed after the build.
    pub(crate) artifacts: Vec<(String, PathBuf, String)>,
    pub(crate) tag: &'a str,
}

/// The prefix of an error from a failed build (`reason: build-failed`).
pub(crate) const BUILD_FAILED: &str = "lake build";
/// The prefix of an error from a failed proof audit (`reason: audit-failed`).
pub(crate) const AUDIT_FAILED: &str = "proof audit failed";

impl ProofBuild<'_> {
    pub(crate) fn build_and_audit(&self, report: &mut serde_json::Value) -> Result<(), String> {
        let target = &self.module;
        let generated: Vec<(PathBuf, String)> = fs::read_dir(self.dir)
            .map_err(|e| e.to_string())?
            .flatten()
            .filter(|e| e.path().extension().is_some_and(|x| x == "lean"))
            .map(|e| {
                let p = e.path();
                let h = fs::read(&p).map(|b| sha256_hex(&b)).unwrap_or_default();
                (p, h)
            })
            .collect();
        let nc = Command::new("sh")
            .args(["-c", "command -v nc-lean"])
            .output();
        let mut cmd = if nc.is_ok_and(|o| o.status.success()) {
            let mut c = Command::new("nc-lean");
            c.args(["-t", "5400", "--", "lake", "build", target]);
            c
        } else {
            let mut c = Command::new("lake");
            c.args(["build", target]);
            c
        };
        let out = cmd
            .current_dir(self.lean)
            .output()
            .map_err(|e| e.to_string())?;
        let log = String::from_utf8_lossy(&out.stdout).into_owned()
            + &String::from_utf8_lossy(&out.stderr);
        fs::write(self.keep.join("build.log"), &log).map_err(|e| e.to_string())?;
        if !out.status.success() {
            for d in diagnose(self.dir, &log) {
                eprintln!("{}: {d}", self.tag);
            }
            return Err(format!(
                "{BUILD_FAILED} {target} failed (log: {})",
                self.keep.join("build.log").display()
            ));
        }
        eprintln!("{}: built {target}", self.tag);
        report["built"] = serde_json::json!(true);
        let spec = nocompiler_proof::audit::AuditSpec {
            imports: std::iter::once(target.clone())
                .chain(self.untrusted.iter().cloned())
                .collect(),
            trusted: self.trusted.clone(),
            untrusted: self.untrusted.clone(),
            theorem: Some((self.theorem.clone(), target.clone())),
            expected: None,
        };
        let audit = nocompiler_proof::audit::run_audit(
            self.lean_dir,
            &spec,
            nocompiler_typed::prove::AxiomPolicy::Kernel,
        );
        if let Some(r) = &audit.report {
            report["audit"] = serde_json::json!({
                "theorem": r.theorem,
                "axioms": r.axioms,
                "untrusted_modules": r.untrusted_modules,
                "statement_deps": r.statement_deps,
                "violations": r.violations,
            });
        }
        let axioms = audit.verdict.map_err(|e| format!("{AUDIT_FAILED}: {e}"))?;
        // The generated modules and the inputs are the ones the theorem was built from.
        for (p, h) in &generated {
            if fs::read(p).map(|b| sha256_hex(&b)).ok().as_ref() != Some(h) {
                return Err(format!(
                    "{AUDIT_FAILED}: {} changed during the build",
                    p.display()
                ));
            }
        }
        let mut artifacts = serde_json::Map::new();
        for (role, path, h) in &self.artifacts {
            if fs::read(path).map(|b| sha256_hex(&b)).ok().as_ref() != Some(h) {
                return Err(format!(
                    "{AUDIT_FAILED}: {} changed during verification",
                    path.display()
                ));
            }
            artifacts.insert(
                role.clone(),
                serde_json::json!({"path": path.display().to_string(), "sha256": h}),
            );
        }
        report["axioms"] = serde_json::json!(axioms);
        report["artifacts"] = serde_json::Value::Object(artifacts);
        report["trust"] = serde_json::json!("kernel");
        report["verified"] = serde_json::json!(true);
        Ok(())
    }
}

#[derive(PartialEq, Eq)]
pub(crate) struct Seg {
    pub(crate) vaddr: u64,
    pub(crate) off: u64,
    pub(crate) filesz: u64,
    pub(crate) memsz: u64,
    pub(crate) flags: u32,
}

pub(crate) struct ElfFile {
    pub(crate) bytes: Vec<u8>,
    pub(crate) entry: u64,
    pub(crate) phdr: u64,
    pub(crate) phnum: u64,
    pub(crate) segs: Vec<Seg>,
}

fn rd(b: &[u8], at: usize, n: usize) -> Result<u64, String> {
    let s = b.get(at..at + n).ok_or("truncated ELF")?;
    Ok(s.iter().rev().fold(0u64, |a, &x| (a << 8) | x as u64))
}

pub(crate) fn parse_elf(bytes: Vec<u8>) -> Result<ElfFile, String> {
    let b = &bytes[..];
    if b.len() < 64 || &b[0..4] != b"\x7fELF" {
        return Err("not an ELF file".into());
    }
    if b[4] != 2 || b[5] != 1 {
        return Err("not a little-endian ELF64 file".into());
    }
    if rd(b, 16, 2)? != 2 {
        return Err("not ET_EXEC: only static executables are supported".into());
    }
    if rd(b, 18, 2)? != 243 {
        return Err("not RISC-V (e_machine 243)".into());
    }
    let entry = rd(b, 24, 8)?;
    let phoff = rd(b, 32, 8)?;
    let shoff = rd(b, 40, 8)?;
    let phnum = rd(b, 56, 2)?;
    let shnum = rd(b, 60, 2)?;
    if rd(b, 54, 2)? != 56 {
        return Err("unexpected program header size".into());
    }
    let mut segs = Vec::new();
    for i in 0..phnum {
        let p = (phoff + 56 * i) as usize;
        match rd(b, p, 4)? {
            1 => segs.push(Seg {
                flags: rd(b, p + 4, 4)? as u32,
                off: rd(b, p + 8, 8)?,
                vaddr: rd(b, p + 16, 8)?,
                filesz: rd(b, p + 32, 8)?,
                memsz: rd(b, p + 40, 8)?,
            }),
            2 => return Err("PT_DYNAMIC: only static executables are supported".into()),
            3 => return Err("PT_INTERP: only static executables are supported".into()),
            _ => {}
        }
    }
    if shoff != 0 {
        for i in 0..shnum {
            let s = (shoff + 64 * i) as usize;
            let ty = rd(b, s + 4, 4)?;
            if ty == 4 || ty == 9 {
                return Err(
                    "the file has a relocation section (.rela/.rel): the address-taken scan \
                     needs an image without relocations"
                        .into(),
                );
            }
        }
    }
    let holder: Vec<&Seg> = segs
        .iter()
        .filter(|s| s.off <= phoff && phoff < s.off + s.filesz)
        .collect();
    let [s] = holder[..] else {
        return Err("the program headers are not in exactly one LOAD segment".into());
    };
    let phdr = s.vaddr + phoff - s.off;
    Ok(ElfFile {
        bytes,
        entry,
        phdr,
        phnum,
        segs,
    })
}

/// The text segment as a reader of halfwords and words at virtual addresses.
struct Text<'a> {
    bytes: &'a [u8],
    base: u64,
    off: u64,
    size: u64,
}

impl Text<'_> {
    fn get(&self, va: u64, n: u64) -> Option<u32> {
        if va < self.base || va + n > self.base + self.size {
            return None;
        }
        let at = (self.off + va - self.base) as usize;
        rd(self.bytes, at, n as usize).ok().map(|v| v as u32)
    }

    /// The instruction fetched at `va`: its width and, for a 4-byte one, its decoding.
    fn fetch(&self, va: u64) -> Option<(u64, u32)> {
        let h = self.get(va, 2)?;
        if h & 3 != 3 {
            Some((2, h))
        } else if h & 0x1f == 0x1f {
            None
        } else {
            Some((4, self.get(va, 4)?))
        }
    }
}

fn sext(v: u64, bits: u32) -> i64 {
    ((v << (64 - bits)) as i64) >> (64 - bits)
}

fn bit(x: u32, i: u32) -> u64 {
    ((x >> i) & 1) as u64
}

/// The static jump target of a compressed `c.j`, `c.beqz`, `c.bnez`.
fn cjump(h: u32, pc: u64) -> Option<u64> {
    if h & 3 != 1 {
        return None;
    }
    let off = match h >> 13 {
        5 => sext(
            bit(h, 12) << 11
                | bit(h, 11) << 4
                | bit(h, 10) << 9
                | bit(h, 9) << 8
                | bit(h, 8) << 10
                | bit(h, 7) << 6
                | bit(h, 6) << 7
                | bit(h, 5) << 3
                | bit(h, 4) << 2
                | bit(h, 3) << 1
                | bit(h, 2) << 5,
            12,
        ),
        6 | 7 => sext(
            bit(h, 12) << 8
                | bit(h, 11) << 4
                | bit(h, 10) << 3
                | bit(h, 6) << 7
                | bit(h, 5) << 6
                | bit(h, 4) << 2
                | bit(h, 3) << 1
                | bit(h, 2) << 5,
            9,
        ),
        _ => return None,
    };
    Some(pc.wrapping_add(off as u64))
}

fn upper(imm: u32) -> i64 {
    ((imm << 12) as i32) as i64
}

/// `auipc`/`lui rd` (ordinary, or compressed `c.lui`): destination and value.
fn upper_of(t: &Text, pc: u64) -> Option<(u8, u64)> {
    let (w, x) = t.fetch(pc)?;
    if w == 4 {
        match decode(x)? {
            Instr::Auipc(Reg(r), i) => Some((r, pc.wrapping_add(upper(i.value) as u64))),
            Instr::Lui(Reg(r), i) => Some((r, upper(i.value) as u64)),
            _ => None,
        }
    } else {
        let r = ((x >> 7) & 31) as u8;
        if x & 3 == 1 && x >> 13 == 3 && r != 0 && r != 2 {
            let v = sext(bit(x, 12) << 17 | (((x >> 2) & 31) as u64) << 12, 18);
            Some((r, v as u64))
        } else {
            None
        }
    }
}

/// An instruction adding an immediate to a base register: base, immediate, destination, `jalr`.
fn low_of(t: &Text, pc: u64) -> Option<(u8, i64, u8, bool)> {
    let (w, x) = t.fetch(pc)?;
    if w == 4 {
        return match decode(x)? {
            Instr::IOp(IOp::Addi, Reg(d), Reg(b), i) => Some((b, i.signed(), d, false)),
            Instr::Addiw(Reg(d), Reg(b), i) => Some((b, i.signed(), d, false)),
            Instr::Jalr(Reg(d), Reg(b), i) => Some((b, i.signed(), d, true)),
            Instr::Load(_, Reg(d), Reg(b), i) => Some((b, i.signed(), d, false)),
            _ => None,
        };
    }
    let r = ((x >> 7) & 31) as u8;
    let imm6 = sext(bit(x, 12) << 5 | ((x >> 2) & 31) as u64, 6);
    match (x & 3, x >> 13) {
        (1, 0) if r != 0 => Some((r, imm6, r, false)),
        (1, 1) if r != 0 => Some((r, imm6, r, false)),
        (2, 4) if r != 0 && (x >> 2) & 31 == 0 => Some((r, 0, bit(x, 12) as u8, true)),
        _ => None,
    }
}

/// The precheck of `addrOk` (Rel/ReplaceMixedAddr) at `pc`.
fn addr_ok(t: &Text, e: u64, sites: &BTreeSet<u64>, pc: u64) -> bool {
    let Some((r, hi)) = upper_of(t, pc) else {
        return true;
    };
    if r == 0 || e.wrapping_sub(hi).wrapping_add(2048) >= 4096 {
        return true;
    }
    let w = t.fetch(pc).map_or(4, |f| f.0);
    match low_of(t, pc + w) {
        Some((b, off, d, j)) => {
            b == r
                && d == r
                && (hi.wrapping_add(off as u64) & !1 != e
                    || (j && r == 1 && sites.contains(&(pc + w))))
        }
        None => false,
    }
}

pub(crate) fn hex(v: u64) -> String {
    format!("0x{v:x}")
}

pub(crate) fn parse_hex(s: &str) -> Result<u64, String> {
    u64::from_str_radix(s.trim_start_matches("0x"), 16).map_err(|_| format!("bad hex address {s}"))
}

pub(crate) fn fill(template: &str, vars: &[(&str, String)]) -> String {
    let mut out = template.to_owned();
    for (k, v) in vars {
        out = out.replace(&format!("@{k}@"), v);
    }
    out
}

/// The chunk boundaries `[a, b)` of walks over `[lo, hi)`, at multiples of `c`.
fn chunks(lo: u64, hi: u64, c: u64) -> Vec<(u64, u64)> {
    let mut v = Vec::new();
    let mut a = lo;
    while a < hi {
        let b = hi.min((a / c + 1) * c);
        v.push((a, b));
        a = b;
    }
    v
}

/// The by-cases chain picking the walk of a chunk: `walks x h1 h2 : ∃ lo hi, …`.
fn pick_chain(out: &mut String, cs: &[(u64, u64)], walk: &str) {
    let n = cs.len();
    for (i, (a, b)) in cs.iter().enumerate() {
        if i + 1 < n {
            let _ = writeln!(
                out,
                "  by_cases h{i} : x < {}\n  · exact ⟨_, _, (by omega : {} ≤ x), h{i}, {walk}_{i}⟩",
                hex(*b),
                hex(*a)
            );
        } else {
            let _ = writeln!(
                out,
                "  · exact ⟨_, _, (by omega : {} ≤ x), (by omega : x < {}), {walk}_{i}⟩",
                hex(*a),
                hex(*b)
            );
        }
    }
}

struct Gen {
    p: String,
    vars: Vec<(&'static str, String)>,
}

impl L4Args {
    /// The proposer (`--infer`; `lean` when built in code with `Default`).
    fn infer(&self) -> &str {
        if self.infer.is_empty() {
            "lean"
        } else {
            &self.infer
        }
    }

    pub fn run(mut self) -> ExitCode {
        if let Some(a) = self.region_proof_arg.take() {
            match a.split_once(':') {
                Some((m, t)) if !m.is_empty() && !t.is_empty() => {
                    self.region_proof = Some((m.to_owned(), t.to_owned()));
                }
                _ => {
                    eprintln!("nocompiler-rel l4: --region-proof takes MODULE:THEOREM, got `{a}`");
                    return ExitCode::from(2);
                }
            }
        }
        match self.generate() {
            Ok(report) => {
                println!("{report}");
                ExitCode::SUCCESS
            }
            Err(e) => {
                eprintln!("nocompiler-rel l4: {e}");
                ExitCode::from(3)
            }
        }
    }

    /// Generate (and with `build`, build) the L4 modules; the report (`verify` and `l4multi`
    /// call this; `l4` prints it).
    pub(crate) fn generate(&self) -> Result<serde_json::Value, String> {
        let parts: Vec<&str> = self.region.rsplitn(3, ':').collect();
        let (path, range) = match parts[..] {
            [end, start, path] if parse_hex(start).is_ok() && parse_hex(end).is_ok() => {
                (path.to_owned(), Some((parse_hex(start)?, parse_hex(end)?)))
            }
            _ => match self.region.rsplit_once(':') {
                Some((path, _)) => (path.to_owned(), None),
                None => return Err("expected ORIG.elf:START:END or ORIG.elf:FUNC".into()),
            },
        };
        let path = path.as_str();
        if !self
            .name
            .chars()
            .next()
            .is_some_and(|c| c.is_ascii_uppercase())
            || !self.name.chars().all(|c| c.is_ascii_alphanumeric())
        {
            return Err("--name must be an identifier starting with a capital letter".into());
        }
        let elf_path = fs::canonicalize(path).map_err(|e| format!("{path}: {e}"))?;
        let elf = parse_elf(fs::read(&elf_path).map_err(|e| format!("{path}: {e}"))?)?;
        let (lo, hi) = match range {
            Some(r) => r,
            None => {
                let sym = self.region.rsplit_once(':').map_or("", |x| x.1);
                let (v, n) = find_symbol(&elf.bytes, sym)?;
                eprintln!("l4: {sym} = [{}, {})", hex(v), hex(v + n));
                (v, v + n)
            }
        };
        let dir = self.lean.join("L4Gen").join(&self.name);
        let lean_dir = fs::canonicalize(&self.lean).map_err(|e| e.to_string())?;
        let lakefile = fs::read_to_string(self.lean.join("lakefile.toml"))
            .map_err(|e| format!("{}: {e}", self.lean.join("lakefile.toml").display()))?;
        let to_file = self.export_only && self.export_file.is_some();
        if !to_file && !lakefile.contains("name = \"L4Gen\"") {
            return Err(format!(
                "{}: no `L4Gen` lean_lib (add `[[lean_lib]] name = \"L4Gen\" globs = [\"L4Gen.+\"]`)",
                self.lean.join("lakefile.toml").display()
            ));
        }
        if !to_file && dir.exists() && !self.overwrite {
            return Err(format!(
                "{} exists (--overwrite replaces it)",
                dir.display()
            ));
        }
        let fsize = elf.bytes.len() as u64;
        let len = hi
            .checked_sub(lo)
            .filter(|l| *l > 0 && l % 4 == 0 && lo % 4 == 0)
            .ok_or("the region must be non-empty, 4-aligned and a whole number of words")?;
        if hi >= 1 << 32 {
            return Err("the region must lie below 4 GiB (4-byte data scan)".into());
        }
        let xs: Vec<&Seg> = elf.segs.iter().filter(|s| s.flags & 1 != 0).collect();
        let [ts] = xs[..] else {
            return Err("expected exactly one executable LOAD segment".into());
        };
        if ts.filesz != ts.memsz || lo < ts.vaddr || hi > ts.vaddr + ts.filesz || ts.vaddr < 2 {
            return Err("the region is not inside the file part of the executable segment".into());
        }
        let text = Text {
            bytes: &elf.bytes,
            base: ts.vaddr,
            off: ts.off,
            size: ts.filesz,
        };
        let fo = ts.off + lo - ts.vaddr;
        let in_region = |x: u64| lo <= x && x < hi;
        // Segment coverage of the text (segmentAt_of_covers): no other segment's pages meet it.
        let page = |a: u64| a - a % 4096;
        let page_end = |a: u64| a.div_ceil(4096) * 4096;
        for s in &elf.segs {
            if !std::ptr::eq(s, ts)
                && !(page_end(s.vaddr + s.memsz) <= ts.vaddr
                    || ts.vaddr + ts.filesz <= page(s.vaddr))
            {
                return Err("another LOAD segment shares a page with the text".into());
            }
        }

        let linked_words = self
            .linked_candidate
            .as_ref()
            .map(|path| linked_candidate_words(path, &elf, ts, lo, hi))
            .transpose()?;

        // The candidate: function name and signature header.
        let (cand_path, cand_fn) = match self.cand.rsplit_once(':') {
            Some((p, f)) if !p.is_empty() => (p.to_owned(), Some(f.to_owned())),
            _ => (self.cand.clone(), None),
        };
        let cand_src = fs::read_to_string(&cand_path).map_err(|e| format!("{cand_path}: {e}"))?;
        let header: Vec<&str> = cand_src.lines().filter(|l| l.starts_with("#:")).collect();
        let fname = match cand_fn {
            Some(f) => f,
            None => header
                .iter()
                .find_map(|l| {
                    l.strip_prefix("#: fn ")
                        .and_then(|r| r.split_whitespace().next())
                })
                .ok_or("the candidate has no `#: fn NAME` signature")?
                .to_owned(),
        };

        // The region, disassembled.
        let mut instrs = Vec::new();
        let mut targets = BTreeSet::new();
        for pc in (lo..hi).step_by(4) {
            let w = text.get(pc, 4).ok_or("region outside the text")?;
            let i = decode(w).filter(|_| w & 3 == 3).ok_or_else(|| {
                format!("{}: not a 4-byte integer instruction ({w:#010x})", hex(pc))
            })?;
            if let Instr::Jal(_, off) | Instr::Branch(_, _, _, off) = i {
                let t = pc.wrapping_add(off.signed() as u64);
                if !in_region(t) {
                    return Err(format!("{}: static jump out of the region", hex(pc)));
                }
                targets.insert(t);
            }
            instrs.push((pc, i));
        }
        let mut orig = String::new();
        for l in &header {
            let _ = writeln!(orig, "{l}");
        }
        let _ = writeln!(orig, "\t.text\n\t.globl\t{fname}\n\t.p2align\t2\n{fname}:");
        for (pc, i) in &instrs {
            if targets.contains(pc) {
                let _ = writeln!(orig, ".Lt{pc:x}:");
            }
            let mut s = i.asm(*pc);
            if let Instr::Jal(_, off) | Instr::Branch(_, _, _, off) = i {
                let t = pc.wrapping_add(off.signed() as u64);
                let h = hex(t);
                s = format!("{}.Lt{t:x}", s.strip_suffix(&h).unwrap_or(&s));
            }
            let _ = writeln!(orig, "\t{s}");
        }

        // The observed registers: the ABI outputs when the registers they leave out are dead
        // after every return site (`dead_map`), else all.
        let rets: Vec<u64> = call_sites(&text, ts.vaddr, ts.vaddr + ts.filesz, lo)
            .into_iter()
            .map(|s| s + 4)
            .collect();
        let outs_r = sig_outs(&cand_src, &fname);
        // The registers that may differ after the region: `--dead-regs`, else the caller-saved
        // ones but the results.
        let dead_regs: Option<BTreeSet<u8>> = match &self.dead_regs {
            Some(list) => Some(
                list.split(',')
                    .map(|r| {
                        crate::prove::reg(r.trim())
                            .map_err(|_| format!("--dead-regs: unknown register `{r}`"))
                    })
                    .collect::<Result<_, _>>()?,
            ),
            None => outs_r.as_ref().map(|o| {
                CALLER_SAVED
                    .into_iter()
                    .filter(|r| !o.contains(r))
                    .collect()
            }),
        };
        let dead = dead_regs
            .as_ref()
            .and_then(|k0| dead_map(&text, &rets, k0, lo, hi));
        // A hand-written region proof always takes the dead-register route (an empty dead map
        // and all registers observed when the walk does not close).
        let dead_closed = dead.is_some();
        let hand_route = self.region_proof.is_some() || self.export_only;
        let dead = if hand_route {
            Some(dead.unwrap_or_default())
        } else {
            dead
        };
        // The region's stack zone, followed after the region by the stack map.
        let stack = if self.stack_zone > 0 {
            if hand_route {
                return Err("--stack-zone with a hand-written region proof or export".into());
            }
            let k = dead.clone().unwrap_or_default();
            let s = deadstack::stack_map(
                &text,
                &deadx::functions(&elf.bytes),
                &rets,
                &k,
                self.stack_zone,
                lo,
                hi,
            )
            .ok_or("the stack map (--stack-zone) gave up: an instruction writes sp other than by `addi sp, sp, imm`, an unmodelled instruction, a dynamic jump other than a `ret` or an `auipc ra` call, or the region, is met with the window nonempty")?;
            eprintln!(
                "l4: stack map: {} pcs; H-deadstack reads at {} pcs, jumps at {} pcs",
                s.map.len(),
                s.xr.len(),
                s.xj.len()
            );
            Some(s)
        } else {
            None
        };
        let abi_outs = match &outs_r {
            Some(o) => {
                o.iter()
                    .map(|r| format!("a{},", r - 10))
                    .collect::<String>()
                    + ABI_KEPT
            }
            None => ALL_OUTS.into(),
        };
        // Where the plain scan gives up: the dead map with exceptions (`deadx`), whose jumps
        // the input contract H-deadjump covers (reported only; `Rel/ReplaceMixedDeadX`).
        // It stops at the region's entry, listing the registers still dead when the region is
        // entered again (`Rel/Replacement/Mixed/DeadEntry`); `dead_map_x` in the report.
        let dead_xmap = match (dead_closed, &dead_regs) {
            (false, Some(k0)) => {
                deadx::dead_map_x(&text, &deadx::functions(&elf.bytes), &rets, k0, lo, hi)
            }
            _ => None,
        };
        let dead_x = dead_xmap
            .as_ref()
            .map(|(_, xs)| xs.iter().map(|x| hex(*x)).collect::<Vec<_>>());
        if let Some(xs) = &dead_x {
            eprintln!(
                "l4: dead map with the jump contract H-deadjump at {}",
                xs.join(", ")
            );
        }
        eprintln!(
            "l4: observed registers: {}",
            if dead.is_some() {
                "ABI outputs and callee-saved (dead map)"
            } else {
                "all"
            }
        );

        // The region proof.
        let keep = match &self.keep {
            Some(k) => k.clone(),
            None => std::env::temp_dir().join(format!("nocompiler-l4-{}", self.name)),
        };
        fs::create_dir_all(&keep).map_err(|e| format!("{}: {e}", keep.display()))?;
        let keep = fs::canonicalize(&keep).map_err(|e| e.to_string())?;
        let orig_s = keep.join("orig.s");
        if let Some(path) = &self.original_asm {
            orig = fs::read_to_string(path).map_err(|e| format!("{}: {e}", path.display()))?;
        }
        fs::write(&orig_s, &orig).map_err(|e| e.to_string())?;
        let ld = std::env::var("LD_LLD").unwrap_or_else(|_| "ld.lld".into());
        let wrapper = keep.join("ld-at.sh");
        fs::write(
            &wrapper,
            format!("#!/bin/sh\nexec {ld} -Ttext={} \"$@\"\n", hex(lo)),
        )
        .map_err(|e| e.to_string())?;
        set_exec(&wrapper)?;
        let pdir = keep.join("prove");
        eprintln!("l4: proving the region pair ({} bytes at {})", len, hex(lo));
        let mut prove = crate::prove::self_command("prove")?;
        prove
            .arg(format!("{}:{fname}", orig_s.display()))
            .arg(format!("{cand_path}:{fname}"))
            .args([
                "--target",
                "riscv64",
                "--outs",
                if dead.is_some() { &abi_outs } else { ALL_OUTS },
                "--zone",
                &self.stack_zone.to_string(),
                "--infer",
                self.infer(),
                "--kernel",
                "--require-typed",
                "--no-dag",
                "--keep",
            ])
            .arg(&pdir)
            .env("NOCOMPILER_LEAN_DIR", &lean_dir)
            .env("LD_LLD", &wrapper);
        if let Some(cert) = &self.cert {
            prove.arg("--cert").arg(cert);
        }
        // A hand-written region proof (or an export for one) needs the region's definitions, not
        // the checkers' verdicts: export the functions even when the typed checker rejects them
        // (the statement `Elf.region_equiv` carries the signatures' pre and the observation).
        if hand_route {
            prove.env("REL_EXPORT_REJECTED", "1");
        }
        let out = prove.output().map_err(|e| e.to_string())?;
        fs::write(keep.join("prove.stdout"), &out.stdout).map_err(|e| e.to_string())?;
        fs::write(keep.join("prove.stderr"), &out.stderr).map_err(|e| e.to_string())?;
        let stdout = String::from_utf8_lossy(&out.stdout);
        let report: serde_json::Value = serde_json::from_str(stdout.trim()).map_err(|_| {
            format!(
                "prove failed:\n{stdout}{}",
                String::from_utf8_lossy(&out.stderr)
            )
        })?;
        let hand = self.region_proof.clone();
        let accepted = report["status"] == "checker-accepted" && report["typed"] == true;
        if !accepted && !(hand_route && report["typed"] == true) {
            let why: Vec<String> = report["error"]
                .as_str()
                .into_iter()
                .chain(
                    report["why"]
                        .as_array()
                        .into_iter()
                        .flatten()
                        .filter_map(serde_json::Value::as_str),
                )
                .map(|why| format!("  why: {why}"))
                .collect();
            if hand.is_some() && report["typed"] != true {
                // a hand-written region proof is stated over both functions' typed definitions
                return Err(format!(
                    "--region-proof needs both functions' typed definitions, and one side has none \
                     (no signature, or the typed checker stopped before checking the body: see \
                     {}/prove.stderr, lines `typed left:` and `typed right:`)",
                    keep.display()
                ));
            }
            return Err(format!(
                "the region pair is not accepted: status {}, typed {} (the original disassembled is {}; \
                 prove artifacts in {}){}{}",
                report["status"],
                report["typed"],
                orig_s.display(),
                pdir.display(),
                if why.is_empty() { "" } else { "\n" },
                why.join("\n")
            ));
        }
        let stage1 = fs::read_to_string(pdir.join("Stage1.lean")).map_err(|e| e.to_string())?;
        // The certificate, unless a hand-written region proof replaces it.
        let cert = if !hand_route {
            Some(fs::read_to_string(pdir.join("cert.lean")).map_err(|e| e.to_string())?)
        } else {
            None
        };

        let left = region_words(&stage1, "L", lo, len)?;
        if left.iter().copied().ne((lo..hi)
            .step_by(4)
            .map(|pc| text.get(pc, 4).expect("validated original region")))
        {
            return Err("the original assembly's linked words differ from the ELF region".into());
        }
        let words = region_words(&stage1, "R", lo, len)?;
        // The candidate's region entered with the registers the dead map lists at its entry.
        let dead_map_x = dead_xmap.as_ref().map(|(map, xs)| {
            let kin: BTreeSet<u8> = map
                .iter()
                .find(|(pc, _)| *pc == lo)
                .map(|(_, k)| k.iter().copied().collect())
                .unwrap_or_default();
            let inner = deadx::region_map(&words, lo, &kin);
            let regs = |k: &[u8]| k.iter().map(|r| format!("x{r}")).collect::<Vec<_>>();
            serde_json::json!({
                "map": map.iter().map(|(pc, k)| (hex(*pc), regs(k))).collect::<Vec<_>>(),
                "jumps": xs.iter().map(|x| hex(*x)).collect::<Vec<_>>(),
                "entry": regs(&kin.iter().copied().collect::<Vec<_>>()),
                "region": inner.map(|m| m.iter().map(|(pc, k)| (hex(*pc), regs(k))).collect::<Vec<_>>()),
            })
        });
        if linked_words.is_some_and(|linked| linked != words) {
            return Err("linked candidate words differ from the checked assembly".into());
        }
        let mut cand_elf = elf.bytes.clone();
        for (k, w) in words.iter().enumerate() {
            let at = fo as usize + 4 * k;
            cand_elf[at..at + 4].copy_from_slice(&w.to_le_bytes());
        }
        fs::write(keep.join("cand.elf"), &cand_elf).map_err(|e| e.to_string())?;

        if let (true, Some(out)) = (self.export_only, &self.export_file) {
            let ns = &self.export_ns;
            let exports = stage1_exports(&stage1, ns)?;
            let code_r = stage1
                .lines()
                .find(|l| l.starts_with("def codeR : Code"))
                .ok_or("Stage1.lean: no `def codeR : Code`")?
                .to_owned();
            // The certificate, when the relational checker produced one (definitions only).
            let cert = match fs::read_to_string(pdir.join("cert.lean")) {
                Ok(c) => Some(cert_defs(c.trim())?.0),
                Err(_) => None,
            };
            let typed = export::TypedPart {
                exports,
                code_r,
                fname: fname.clone(),
                cert,
                obligation: region_obligation(&obs_list(dead_closed, outs_r.as_deref())),
                cand_path: fs::canonicalize(&cand_path)
                    .map_or(cand_path.clone(), |p| p.display().to_string()),
                cand_sha: sha256_hex(cand_src.as_bytes()),
                checker: serde_json::json!({"status": report["status"], "typed": report["typed"]}),
            };
            let func = self.region.rsplit_once(':').map_or("", |x| x.1);
            let b = export::Bound {
                elf_abs: &elf_path,
                elf: &elf,
                ts,
                lo,
                hi,
                func,
            };
            fs::write(out, export::source(ns, &b, Some(&typed))?)
                .map_err(|e| format!("{}: {e}", out.display()))?;
            return Ok(export::report(ns, out, &b, Some(&typed)));
        }
        if self.export_only {
            let p = format!("L4Gen.{}", self.name);
            let g = Gen {
                p: p.clone(),
                vars: vec![],
            };
            fs::create_dir_all(&dir).map_err(|e| format!("{}: {e}", dir.display()))?;
            let region = g.region(&stage1, None, &fname, path, &cand_path, self.infer())?;
            fs::write(dir.join("Region.lean"), region).map_err(|e| format!("Region.lean: {e}"))?;
            let obs = obs_list(dead_closed, outs_r.as_deref());
            let statement = region_obligation(&obs);
            fs::write(
                dir.join("Obligation.lean"),
                format!(
                    "import {p}.Region\nimport NoCompiler.Rel.ReplaceMixedDead\n\n/-!\nGenerated by `proof export` (crates/nocompiler-rel/src/l4gen.rs): the region equivalence a\nhand-written proof must give for `--region-proof` (`Elf.region_equiv` uses it).\n-/\nnamespace {p}.Obligation\n{}\n\ndef region_obligation : Prop :=\n  {statement}\n\nend {p}.Obligation\n",
                    obligation_opens(&p)
                ),
            )
            .map_err(|e| format!("Obligation.lean: {e}"))?;
            let sha = sha256_hex(&elf.bytes);
            return Ok(serde_json::json!({
                "modules": [format!("{p}.Region"), format!("{p}.Obligation")],
                "dir": dir.display().to_string(),
                "keep": keep.display().to_string(),
                "checker": {"status": report["status"], "typed": report["typed"]},
                "obligation": format!("{p}.Obligation.region_obligation"),
                "statement": statement,
                "opens": obligation_opens(&p),
                "remaining_obligations": [{
                    "name": "region_equiv",
                    "kind": "candidate-obligation",
                    "statement": statement,
                }],
                "artifacts": {
                    "original_elf": {"path": elf_path.display().to_string(), "sha256": sha},
                    "candidate": {"path": cand_path, "sha256": sha256_hex(cand_src.as_bytes())},
                },
            }));
        }

        // Call sites, and the prechecks of the kernel scans.
        let mut sites = BTreeSet::new();
        let mut problems = Vec::new();
        for pc in (ts.vaddr..ts.vaddr + ts.filesz).step_by(2) {
            if let (Some(w1), Some(w2)) = (text.get(pc, 4), text.get(pc + 4, 4))
                && let (Some(Instr::Auipc(Reg(1), i)), Some(Instr::Jalr(Reg(1), Reg(1), o))) = (
                    decode(w1).filter(|_| w1 & 3 == 3),
                    decode(w2).filter(|_| w2 & 3 == 3),
                )
                && pc
                    .wrapping_add(upper(i.value) as u64)
                    .wrapping_add(o.signed() as u64)
                    & !1
                    == lo
            {
                if (pc + 8) % 4 != 0 {
                    problems.push(format!(
                        "call site {}: return address not 4-aligned (callOk)",
                        hex(pc + 4)
                    ));
                }
                sites.insert(pc + 4);
            }
            if in_region(pc) {
                continue;
            }
            let succ = match text.fetch(pc) {
                Some((4, w)) => match decode(w) {
                    Some(Instr::Jal(_, o) | Instr::Branch(_, _, _, o)) => {
                        Some(pc.wrapping_add(o.signed() as u64))
                    }
                    _ => None,
                },
                Some((_, h)) => cjump(h, pc),
                None => None,
            };
            let falls = match text.fetch(pc) {
                Some((4, w)) => {
                    in_region(pc + 4)
                        && !matches!(
                            decode(w),
                            None | Some(Instr::Jal(..) | Instr::Jalr(..) | Instr::Ecall)
                        )
                }
                Some((_, h)) => {
                    in_region(pc + 2)
                        && h != 0
                        && cjump(h, pc).is_none()
                        && !(h & 3 == 2 && h >> 13 == 4 && (h >> 2) & 31 == 0)
                }
                None => false,
            };
            if falls {
                problems.push(format!(
                    "{}: falls through into the region (cfiOk)",
                    hex(pc)
                ));
            }
            if succ.is_some_and(in_region) {
                problems.push(format!("{}: static jump into the region (cfiOk)", hex(pc)));
            }
            if !addr_ok(&text, lo, &sites, pc) {
                problems.push(format!(
                    "{}: auipc/lui pair may materialize the entry (addrOk)",
                    hex(pc)
                ));
            }
        }
        // Data: the file part of the LOAD segments, merged, without the region.
        let mut ranges: Vec<(u64, u64)> = Vec::new();
        let mut parts: Vec<(u64, u64)> =
            elf.segs.iter().map(|s| (s.off, s.off + s.filesz)).collect();
        parts.sort();
        for (a, b) in parts {
            match ranges.last_mut() {
                Some(l) if a <= l.1 => l.1 = l.1.max(b),
                _ => ranges.push((a, b)),
            }
        }
        let ranges: Vec<(u64, u64)> = ranges
            .into_iter()
            .flat_map(|(a, b)| {
                if fo + len <= a || b <= fo {
                    vec![(a, b)]
                } else {
                    vec![(a, fo), (fo + len, b)]
                }
            })
            .filter(|(a, b)| a + 4 <= *b)
            .collect();
        for (a, b) in &ranges {
            for x in *a..b - 3 {
                if rd(&elf.bytes, x as usize, 4)? == lo {
                    problems.push(format!(
                        "file offset {}: the entry as data (data_free)",
                        hex(x)
                    ));
                }
            }
        }
        if !problems.is_empty() {
            for p in &problems {
                eprintln!("l4: precheck: {p}");
            }
            if !self.force {
                return Err(
                    "a precheck of a kernel scan failed (--force writes the modules anyway)".into(),
                );
            }
        }

        // The Lean modules.
        let p = format!("L4Gen.{}", self.name);
        let d = (0..64).find(|d| 8u64 << d >= fsize).unwrap_or(63);
        let seg = |s: &Seg| {
            format!(
                "⟨{}, {}, {}, {}, {}⟩",
                hex(s.vaddr),
                hex(s.off),
                hex(s.filesz),
                hex(s.memsz),
                s.flags
            )
        };
        let segs = format!(
            "[{}]",
            elf.segs.iter().map(seg).collect::<Vec<_>>().join(", ")
        );
        let sites_l = format!(
            "[{}]",
            sites.iter().map(|s| hex(*s)).collect::<Vec<_>>().join(", ")
        );
        let sha = sha256_hex(&elf.bytes);
        let (t0, tsz, base) = (ts.off, ts.filesz, ts.vaddr);
        // H-pre and H-rdz: checked (`freePre`, `noFpR`) when the signatures allow, else input
        // contracts.
        let (sig_l, sig_r) = sig_lines(&stage1)?;
        let (free, nofp) = (free_pre(&sig_l), no_fp(&sig_r));
        let contract = |b: bool, s: &str| if b { String::new() } else { s.to_owned() };
        let pre_param = contract(
            free,
            "\n    (hpre : PreHyp E imgL fullDom (initM elfL inL chL fp) fnL T)",
        );
        let rd_param = contract(
            nofp,
            "\n    (hrd : RdHyp E imgL fullDom (initM elfL inL chL fp) fnL fnR T Z)",
        );
        let (xr, xj) = stack
            .as_ref()
            .map_or((vec![], vec![]), |s| (s.xr.clone(), s.xj.clone()));
        let hexs = |v: &[u64]| {
            format!(
                "[{}]",
                v.iter().map(|x| hex(*x)).collect::<Vec<_>>().join(", ")
            )
        };
        let g = Gen {
            p: p.clone(),
            vars: vec![
                ("P", p.clone()),
                ("ELFPATH", relative(&elf_path, &dir)),
                ("ELFNAME", path.to_owned()),
                ("CAND", cand_path.clone()),
                ("SHA", sha.clone()),
                ("D", d.to_string()),
                ("FS", fsize.to_string()),
                ("SEGS", segs),
                ("TEXTSEG", seg(ts)),
                ("ENTRY", hex(elf.entry)),
                ("PHDR", hex(elf.phdr)),
                ("PHNUM", elf.phnum.to_string()),
                ("FO", hex(fo)),
                ("LEN", len.to_string()),
                ("LO", hex(lo)),
                ("HI", hex(hi)),
                ("BASE", hex(base)),
                ("T0", hex(t0)),
                ("TS", hex(tsz)),
                ("JLO", hex(lo - base)),
                ("JHI", hex(hi - base)),
                ("NW", (len / 4).to_string()),
                ("NH", (len / 2).to_string()),
                ("SITES", sites_l),
                (
                    "OUTSOK",
                    if dead.is_some() || cert.is_none() {
                        String::new()
                    } else {
                        "theorem outs_ok : outsAll cert = true := by decide +kernel\n".into()
                    },
                ),
                (
                    "DEADK",
                    match &dead {
                        None if stack.is_some() => "[]".into(),
                        Some(k) => format!(
                            "[{}]",
                            k.iter()
                                .map(|(pc, rs)| format!(
                                    "({}, [{}])",
                                    hex(*pc),
                                    rs.iter().map(u8::to_string).collect::<Vec<_>>().join(", ")
                                ))
                                .collect::<Vec<_>>()
                                .join(", ")
                        ),
                        None => String::new(),
                    },
                ),
                (
                    "SIGPRE",
                    match &cert {
                        Some(c) => sig_pre_thms(c)?,
                        None => String::new(),
                    },
                ),
                (
                    "OBSV",
                    match (&cert, &hand) {
                        (Some(_), _) => "outsV cert".to_string(),
                        (None, _) => {
                            format!("obsOf [{}]", obs_list(dead_closed, outs_r.as_deref()))
                        }
                    },
                ),
                (
                    "REGIONEQPF",
                    match &hand {
                        Some((_, thm)) => format!("{thm} T"),
                        None => format!(
                            "by\n  rw [show obsV = outsV cert from rfl]\n  exact regionEqV_typed T {p}.RegionOk.region_ok tab_ok zone_ok (noEcall_bindB bindR _)\n    dom_ok entry_ok"
                        ),
                    },
                ),
                (
                    "ZONEOK",
                    if cert.is_some() {
                        format!(
                            "theorem zone_ok : cert.zone = {} := by decide +kernel\n",
                            self.stack_zone
                        )
                    } else {
                        String::new()
                    },
                ),
                (
                    "FREE",
                    if free {
                        "theorem free_ok : freePre fnL.sig = true := by decide +kernel\n".into()
                    } else {
                        String::new()
                    },
                ),
                (
                    "PREARG",
                    if free {
                        "(preHyp_of_free free_ok)"
                    } else {
                        "hpre"
                    }
                    .into(),
                ),
                ("PREUSE", contract(free, " hpre")),
                ("PREPARAM", pre_param),
                (
                    "NOFP",
                    if nofp {
                        "theorem noFp_ok : noFpR fnR = true := by decide +kernel\n".into()
                    } else {
                        String::new()
                    },
                ),
                (
                    "RDARG",
                    if nofp {
                        "(rdHyp_of_noFp _ _ _ _ noFp_ok)"
                    } else {
                        "hrd"
                    }
                    .into(),
                ),
                ("RDUSE", contract(nofp, " hrd")),
                ("RDPARAM", rd_param),
                (
                    "CONTRACTS",
                    match (free, nofp) {
                        (true, true) => String::new(),
                        (false, true) => " H-pre (`PreHyp`),".into(),
                        (true, false) => " H-rdz (`RdHyp`),".into(),
                        (false, false) => " H-pre (`PreHyp`), H-rdz (`RdHyp`),".into(),
                    },
                ),
                ("ZONE", self.stack_zone.to_string()),
                (
                    "STACKS",
                    stack.as_ref().map_or("[]".into(), deadstack::lean_map),
                ),
                ("STACKXR", hexs(&xr)),
                ("STACKXJ", hexs(&xj)),
                ("RETS", hexs(&rets)),
                (
                    "STACKRDPARAM",
                    contract(
                        xr.is_empty(),
                        "\n    (hrds : DeadStackReadHyp E imgL fullDom (initM elfL inL chL fp) stackS stackXr)",
                    ),
                ),
                (
                    "STACKRDARG",
                    if xr.is_empty() {
                        "deadStackReadHyp_nil"
                    } else {
                        "hrds"
                    }
                    .into(),
                ),
                ("STACKRDUSE", contract(xr.is_empty(), " hrds")),
                (
                    "STACKJPARAM",
                    contract(
                        xj.is_empty(),
                        "\n    (hjs : DeadStackJumpHyp E imgL fullDom (initM elfL inL chL fp) stackS stackXj)",
                    ),
                ),
                (
                    "STACKJARG",
                    if xj.is_empty() {
                        "deadStackJumpHyp_nil"
                    } else {
                        "hjs"
                    }
                    .into(),
                ),
                ("STACKJUSE", contract(xj.is_empty(), " hjs")),
                (
                    "STACKCONTRACTS",
                    contract(
                        xr.is_empty(),
                        "; at the reads of `Elf.stackXr`, the read misses the zone's bytes still different (`DeadStackReadHyp`)",
                    ) + &contract(
                        xj.is_empty(),
                        "; at the dynamic jumps of `Elf.stackXj`, the window where the jump lands covers the one before it (`DeadStackJumpHyp`)",
                    ),
                ),
            ],
        };
        fs::create_dir_all(&dir).map_err(|e| format!("{}: {e}", dir.display()))?;
        let write = |m: &str, s: String| {
            fs::write(dir.join(format!("{m}.lean")), s).map_err(|e| format!("{m}.lean: {e}"))
        };
        write(
            "Region",
            g.region(
                &stage1,
                cert.as_deref(),
                &fname,
                path,
                &cand_path,
                self.infer(),
            )?,
        )?;
        match &hand {
            Some((module, _)) => write(
                "RegionOk",
                g.fill(&format!(
                    "import @P@.Region\nimport {module}\n\n/-!\nGenerated by `nocompiler-rel l4`: the region's equivalence is the hand-written proof in\n`{module}` (`Elf.region_equiv` fixes its statement), not the checker's certificate.\n-/\n"
                )),
            )?,
            None => write("RegionOk", g.fill(include_str!("l4gen/RegionOk.lean.in")))?,
        }
        let l4thm = if stack.is_some() {
            include_str!("l4gen/ElfL4Stack.lean.in")
        } else if dead.is_some() {
            include_str!("l4gen/ElfL4Dead.lean.in")
        } else {
            include_str!("l4gen/ElfL4.lean.in")
        };
        let mut elf_in = include_str!("l4gen/Elf.lean.in").replace("@L4THM@", l4thm);
        if stack.is_some() {
            elf_in = elf_in.replacen(
                "import NoCompiler.Rel.ReplaceMixedDead\n",
                "import NoCompiler.Rel.ReplaceMixedDead\nimport NoCompiler.Replacement.Mixed.DeadStackScan\n",
                1,
            );
        }
        write("Elf", g.fill(&elf_in))?;
        write("Parsed", g.fill(include_str!("l4gen/Parsed.lean.in")))?;
        let tcs = chunks(t0, t0 + tsz, TEXT_CHUNK);
        let mut walks = String::new();
        for (i, (a, b)) in tcs.iter().enumerate() {
            let _ = writeln!(
                walks,
                "theorem walk_{i} : walkT (chkLeaf {} {} {} {fsize} D 0 {a2} {b2}) {a2} {b2} {d} origTree 0 0 = true := by\n  decide +kernel\n",
                hex(base),
                hex(t0),
                hex(tsz),
                a2 = hex(*a),
                b2 = hex(*b)
            );
        }
        let _ = writeln!(
            walks,
            "theorem walks (x : Nat) (h1 : {} ≤ x) (h2 : x < {} + {}) : ∃ lo hi, lo ≤ x ∧ x < hi ∧\n    walkT (chkLeaf {} {} {} {fsize} D 0 lo hi) lo hi {d} origTree 0 0 = true := by",
            hex(t0),
            hex(t0),
            hex(tsz),
            hex(base),
            hex(t0),
            hex(tsz)
        );
        pick_chain(&mut walks, &tcs, "walk");
        write(
            "Cfi",
            g.fill(&include_str!("l4gen/Cfi.lean.in").replace("@WALKS@", &walks)),
        )?;
        let hyps_dead = if dead.is_some() || stack.is_some() {
            include_str!("l4gen/HypsDead.lean.in")
        } else {
            ""
        };
        write(
            "Hyps",
            g.fill(&include_str!("l4gen/Hyps.lean.in").replace("@HYPSDEAD@", hyps_dead)),
        )?;
        let mut tw = String::new();
        for (i, (a, b)) in tcs.iter().enumerate() {
            let _ = writeln!(
                tw,
                "theorem text_{i} : walkT (addrLeaf {} {} {} {fsize} {} callSites {a2} {b2}) {a2} {b2} {d} origTree 0 0 = true := by\n  decide +kernel\n",
                hex(base),
                hex(t0),
                hex(tsz),
                hex(lo),
                a2 = hex(*a),
                b2 = hex(*b)
            );
        }
        let _ = writeln!(
            tw,
            "theorem text_walks (x : Nat) (h1 : {} ≤ x) (h2 : x < {} + {}) : ∃ lo hi, lo ≤ x ∧ x < hi ∧\n    walkT (addrLeaf {} {} {} {fsize} {} callSites lo hi) lo hi {d} origTree 0 0 = true := by",
            hex(t0),
            hex(t0),
            hex(tsz),
            hex(base),
            hex(t0),
            hex(tsz),
            hex(lo)
        );
        pick_chain(&mut tw, &tcs, "text");
        let mut dw = String::new();
        let mut dcs = Vec::new();
        for (a, b) in &ranges {
            for (x, y) in chunks(*a, *b, DATA_CHUNK) {
                dcs.push((x, if y < *b { y + 3 } else { y }));
            }
        }
        for (i, (a, b)) in dcs.iter().enumerate() {
            let _ = writeln!(
                dw,
                "theorem data_{i} : walkT (dataLeaf {} {a2} {b2}) {a2} {b2} {d} origTree 0 0 = true := by\n  decide +kernel\n",
                hex(lo),
                a2 = hex(*a),
                b2 = hex(*b)
            );
        }
        let cond = ranges
            .iter()
            .map(|(a, b)| format!("({} ≤ x ∧ x + 4 ≤ {})", hex(*a), hex(*b)))
            .collect::<Vec<_>>()
            .join(" ∨ ");
        let _ = writeln!(
            dw,
            "/-- **No 4-byte value of the loaded file bytes outside the region is the entry.** -/\ntheorem data_free (x : Nat) (hx : {cond}) :\n    le32At {d} origTree x ≠ some {} := by",
            hex(lo)
        );
        for (i, (a, b)) in dcs.iter().enumerate() {
            let _ = writeln!(
                dw,
                "  by_cases c{i} : {} ≤ x ∧ x + 4 ≤ {}\n  · exact dataFree_of_walk (by decide) data_{i} x c{i}.1 c{i}.2",
                hex(*a),
                hex(*b)
            );
        }
        let _ = writeln!(dw, "  omega");
        write(
            "Addr",
            g.fill(
                &include_str!("l4gen/Addr.lean.in")
                    .replace("@TEXTWALKS@", &tw)
                    .replace("@DATAWALKS@", &dw),
            ),
        )?;
        write(
            "Main",
            g.fill(if stack.is_some() {
                include_str!("l4gen/MainStack.lean.in")
            } else if dead.is_some() {
                include_str!("l4gen/MainDead.lean.in")
            } else {
                include_str!("l4gen/Main.lean.in")
            }),
        )?;
        let mut report = serde_json::json!({
            "modules": format!("{p}.Main"),
            "dir": dir.display().to_string(),
            "keep": keep.display().to_string(),
            "candidate_elf": keep.join("cand.elf").display().to_string(),
            "call_sites": sites.iter().map(|s| hex(*s)).collect::<Vec<_>>(),
            "prechecks": problems,
            "dead_jump_contract": dead_x,
            "dead_map_x": dead_map_x,
            "dead_stack": stack.as_ref().map(|s| serde_json::json!({
                "zone": self.stack_zone,
                "pcs": s.map.len(),
                "read_contract": s.xr.iter().map(|x| hex(*x)).collect::<Vec<_>>(),
                "jump_contract": s.xj.iter().map(|x| hex(*x)).collect::<Vec<_>>(),
            })),
            "theorem": format!("{p}.Main.l4_contracts"),
            "built": false,
            "verified": false,
        });
        if self.build {
            let module = format!("{p}.Main");
            let mut trusted = generated_imports(&dir);
            trusted.push(format!("{p}.Region"));
            let proof = ProofBuild {
                lean: &self.lean,
                lean_dir: &lean_dir,
                dir: &dir,
                keep: &keep,
                module: module.clone(),
                theorem: format!("{module}.l4_contracts"),
                trusted,
                untrusted: hand.iter().map(|(m, _)| m.clone()).collect(),
                artifacts: vec![
                    ("original_elf".into(), elf_path.clone(), sha.clone()),
                    (
                        "candidate".into(),
                        fs::canonicalize(&cand_path).map_err(|e| e.to_string())?,
                        sha256_hex(cand_src.as_bytes()),
                    ),
                    (
                        "candidate_elf".into(),
                        keep.join("cand.elf"),
                        sha256_hex(&cand_elf),
                    ),
                ],
                tag: "l4",
            };
            proof.build_and_audit(&mut report)?;
        }
        Ok(report)
    }
}

impl Gen {
    fn fill(&self, t: &str) -> String {
        let out = fill(t, &self.vars);
        assert!(
            !out.split('@')
                .skip(1)
                .step_by(2)
                .any(|k| !k.is_empty() && k.chars().all(|c| c.is_ascii_uppercase())),
            "l4gen: a template placeholder is left"
        );
        out
    }

    /// `Region.lean`: the typed exports of both sides and the region certificate.
    fn region(
        &self,
        stage1: &str,
        cert: Option<&str>,
        fname: &str,
        orig: &str,
        cand: &str,
        infer: &str,
    ) -> Result<String, String> {
        let p = &self.p;
        let exports = stage1_exports(stage1, p)?;
        let line = |pre: &str| {
            stage1
                .lines()
                .find(|l| l.starts_with(pre))
                .map(str::to_owned)
                .ok_or(format!("Stage1.lean: no `{pre}`"))
        };
        Ok(format!(
            "import NoCompiler.Rel.InferTyped\nimport NoCompiler.Typed.Sound.Main\nset_option maxRecDepth 200000\nset_option maxHeartbeats 0\n\n\
/-!\nGenerated by `nocompiler-rel l4` (crates/nocompiler-rel/src/l4gen.rs): `nocompiler-rel prove orig.s:{fname} {cand}:{fname} --outs <all 31> --zone 0 --infer {infer} --kernel`,\n\
both sides linked at the region's address (`orig.s`: the region of `{orig}`, disassembled).\nThe typed exports `Left` (the original's words)\n\
and `Right` (the candidate), and the region certificate `R.cert` (none when a hand-written region\n\
proof replaces it).\n-/\n\
{exports}\n\nnamespace {p}.R\nopen NoCompiler NoCompiler.Rel\n{code_l}\n{code_r}\nopen {p}.Left in\ndef fnL : Typed.Fn := fn_{fname}\nopen {p}.Right in\ndef fnR : Typed.Fn := fn_{fname}\n\
{tabs}\nend {p}.R\n",
            code_l = line("def codeL : Code")?,
            code_r = line("def codeR : Code")?,
            tabs = match cert {
                Some(c) => table_thms(c.trim())?,
                None => String::new(),
            },
        ))
    }
}

/// Read the candidate's actual relocations after linking, with the exact shared context.
fn linked_candidate_words(
    path: &Path,
    original: &ElfFile,
    text: &Seg,
    lo: u64,
    hi: u64,
) -> Result<Vec<u32>, String> {
    let candidate = parse_elf(fs::read(path).map_err(|e| format!("{}: {e}", path.display()))?)?;
    if candidate.segs != original.segs
        || candidate.entry != original.entry
        || candidate.phdr != original.phdr
        || candidate.phnum != original.phnum
    {
        return Err("linked candidate changed the ELF load layout".into());
    }
    let from = text.off + lo - text.vaddr;
    let to = from + hi - lo;
    for seg in &original.segs {
        let end = seg
            .off
            .checked_add(seg.filesz)
            .ok_or("ELF segment size overflow")?;
        if end > original.bytes.len() as u64 || end > candidate.bytes.len() as u64 {
            return Err("linked context has a truncated load segment".into());
        }
        for offset in seg.off..end {
            // The separately linked file can place its section headers differently. The output
            // ELF is patched from the original and retains every original ELF metadata byte.
            if !(from..to).contains(&offset)
                && !(40..48).contains(&offset)
                && original.bytes[offset as usize] != candidate.bytes[offset as usize]
            {
                return Err(format!(
                    "linked candidate changed loaded bytes at {}",
                    hex(offset)
                ));
            }
        }
    }
    let image = Text {
        bytes: &candidate.bytes,
        base: text.vaddr,
        off: text.off,
        size: text.filesz,
    };
    let mut words = Vec::new();
    for pc in (lo..hi).step_by(4) {
        let word = image
            .get(pc, 4)
            .ok_or("linked candidate region is truncated")?;
        let instr = decode(word)
            .filter(|_| word & 3 == 3)
            .ok_or_else(|| format!("{}: invalid linked candidate word", hex(pc)))?;
        let dependency = match instr {
            Instr::Jal(_, off) | Instr::Branch(_, _, _, off) => {
                Some((pc.wrapping_add(off.signed() as u64), "control flow"))
            }
            Instr::Auipc(Reg(reg), imm) if pc + 4 < hi => low_of(&image, pc + 4)
                .filter(|(base, ..)| *base == reg)
                .map(|(_, low, _, jump)| {
                    let address = pc
                        .wrapping_add(upper(imm.value) as u64)
                        .wrapping_add(low as u64);
                    if jump {
                        (address & !1, "call or tail transfer")
                    } else {
                        (address, "data")
                    }
                }),
            _ => None,
        };
        if let Some((address, kind)) = dependency.filter(|(addr, _)| !(lo..hi).contains(addr)) {
            return Err(format!(
                "linked candidate requires external {kind} at {} (instruction {})",
                hex(address),
                hex(pc)
            ));
        }
        words.push(word);
    }
    Ok(words)
}

/// Recover exactly the linked code region from the relational checker's Lean export.
fn region_words(stage: &str, side: &str, lo: u64, len: u64) -> Result<Vec<u32>, String> {
    let prefix = format!("def code{side} : Code := ⟨{}#64, #[", hex(lo));
    let body = stage
        .lines()
        .find_map(|line| line.strip_prefix(&prefix))
        .and_then(|line| line.strip_suffix("]⟩"))
        .ok_or_else(|| format!("Stage1.lean: code{side} does not start at {}", hex(lo)))?;
    let words = body
        .split(',')
        .map(|word| {
            word.trim()
                .strip_prefix("0x")
                .and_then(|w| w.strip_suffix("#32"))
                .and_then(|w| u32::from_str_radix(w, 16).ok())
                .ok_or_else(|| format!("Stage1.lean: malformed code{side} word {word}"))
        })
        .collect::<Result<Vec<_>, _>>()?;
    if words.len() as u64 * 4 != len {
        return Err(format!(
            "code{side} has {} bytes; expected {len}",
            words.len() * 4
        ));
    }
    Ok(words)
}

/// `RegionOk`: one kernel `decide` per entry fact of the certificate (`pre_ok_k`; one `decide`
/// over all of them can exceed the memory cap), combined into `sig_pre`.
fn sig_pre_thms(cert: &str) -> Result<String, String> {
    let (_, pres) = split_list(cert, "pre := [", "pre")?;
    let mut t = String::new();
    let mut names = Vec::new();
    for k in 0..pres.len() {
        t += &format!(
            "theorem pre_ok_{k} : (sigEntails fnL.sig pre_{k} || sigEntails fnR.sig pre_{k}) = true := by\n  decide +kernel\n\n"
        );
        names.push(format!("pre_ok_{k}"));
    }
    let list: Vec<String> = (0..pres.len()).map(|k| format!("pre_{k}")).collect();
    t += &format!(
        "theorem sig_pre : sigPreOk2 fnL.sig fnR.sig cert.pre = true := by\n  unfold sigPreOk2\n  rw [show cert.pre = [{}] from rfl]\n  simp only [List.all_cons, List.all_nil{}{}]\n",
        list.join(", "),
        names.iter().map(|n| format!(", {n}")).collect::<String>(),
        ", Bool.and_true"
    );
    Ok(t)
}

/// The list after `key` (`key` ends with `[`) in `cert`: its items (split at top-level commas),
/// and `cert` with the items replaced by `{name}_k`.
fn split_list(cert: &str, key: &str, name: &str) -> Result<(String, Vec<String>), String> {
    let i = cert
        .find(key)
        .ok_or(format!("no `{key}` in the certificate"))?
        + key.len();
    let (mut depth, mut items, mut cur) = (1i32, Vec::new(), String::new());
    let mut end = None;
    for (j, ch) in cert[i..].char_indices() {
        match ch {
            '(' | '[' | '⟨' | '{' => depth += 1,
            ')' | ']' | '⟩' | '}' => depth -= 1,
            _ => {}
        }
        if depth == 0 {
            end = Some(i + j);
            break;
        }
        if depth == 1 && ch == ',' {
            items.push(cur.trim().to_owned());
            cur.clear();
        } else {
            cur.push(ch);
        }
    }
    let end = end.ok_or(format!("unbalanced `{key}` list"))?;
    if !cur.trim().is_empty() {
        items.push(cur.trim().to_owned());
    }
    let names: Vec<String> = (0..items.len()).map(|k| format!("{name}_{k}")).collect();
    Ok((
        format!("{}{}{}", &cert[..i], names.join(", "), &cert[end..]),
        items,
    ))
}

/// The left and the right signature lines of `Stage1.lean` (the line after each `def sig_… : Sig
/// :=`, left export first).
fn sig_lines(stage1: &str) -> Result<(String, String), String> {
    let ls: Vec<&str> = stage1.lines().collect();
    let v: Vec<String> = ls
        .iter()
        .enumerate()
        .filter(|(_, l)| l.starts_with("def sig_") && l.trim_end().ends_with(": Sig :="))
        .filter_map(|(i, _)| ls.get(i + 1).map(|l| l.trim().to_owned()))
        .collect();
    match v.as_slice() {
        [l, r, ..] => Ok((l.clone(), r.clone())),
        _ => Err("Stage1.lean: no left and right signature".into()),
    }
}

/// Rust mirror of `noFpR` on a signature line: no borrows, no takes, no stack.
fn no_fp(sig: &str) -> bool {
    sig.contains("borrow := [], take := []") && sig.trim_end().ends_with("stack := 0 }")
}

/// Rust mirror of `freePre` on a signature line: `noFpR`, precondition `tt`, the input registers
/// distinct plain variables.
fn free_pre(sig: &str) -> bool {
    let Some(a) = sig.find("inRegs := [") else {
        return false;
    };
    let Some(b) = sig.find("], borrow := ") else {
        return false;
    };
    let regs = &sig[a + "inRegs := [".len()..b];
    let mut vars = BTreeSet::new();
    for e in regs.split('⟨').skip(1) {
        let Some(e) = e.split('⟩').next() else {
            return false;
        };
        let Some(k) = e
            .strip_prefix("0, [(1, ")
            .and_then(|k| k.strip_suffix(")]"))
        else {
            return false;
        };
        if !vars.insert(k.to_owned()) {
            return false;
        }
    }
    no_fp(sig) && sig.contains("take := [], pre := .tt,")
}

/// The observed registers as numbers: the results and `ABI_KEPT` when the dead map closed, else
/// all of `x1`–`x31`.
fn obs_list(closed: bool, results: Option<&[u8]>) -> String {
    let v: Vec<u8> = match results {
        Some(r) if closed => r
            .iter()
            .copied()
            .chain([1, 2, 3, 4, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27])
            .collect(),
        _ => (1..32).collect(),
    };
    v.iter().map(u8::to_string).collect::<Vec<_>>().join(", ")
}

/// The `jalr ra` of each `auipc ra; jalr ra` pair in `[a, b)` targeting `lo`.
fn call_sites(text: &Text, a: u64, b: u64, lo: u64) -> BTreeSet<u64> {
    let mut sites = BTreeSet::new();
    for pc in (a..b).step_by(2) {
        if let (Some(w1), Some(w2)) = (text.get(pc, 4), text.get(pc + 4, 4))
            && let (Some(Instr::Auipc(Reg(1), i)), Some(Instr::Jalr(Reg(1), Reg(1), o))) = (
                decode(w1).filter(|_| w1 & 3 == 3),
                decode(w2).filter(|_| w2 & 3 == 3),
            )
            && pc
                .wrapping_add(upper(i.value) as u64)
                .wrapping_add(o.signed() as u64)
                & !1
                == lo
        {
            sites.insert(pc + 4);
        }
    }
    sites
}

/// The dead map (`Rel/ReplaceMixedDead`, `deadOk`): forward from each return site with the
/// registers `k0` (caller-saved, not results), each instruction dropping the register it writes, until none is left.
/// `None` when an instruction reads one of them, a dynamic jump or a compressed or undecoded
/// instruction is met with one left, or the walk enters the region `[lo, hi)`. An `ecall` keeps
/// them (`SysDeadHyp` asks that the call reads none); a pc fetching nothing ends the walk.
fn dead_map(
    text: &Text,
    rets: &[u64],
    k0: &BTreeSet<u8>,
    lo: u64,
    hi: u64,
) -> Option<Vec<(u64, Vec<u8>)>> {
    use std::collections::BTreeMap;
    let mut map: BTreeMap<u64, BTreeSet<u8>> = BTreeMap::new();
    let mut work: Vec<u64> = Vec::new();
    let join =
        |map: &mut BTreeMap<u64, BTreeSet<u8>>, work: &mut Vec<u64>, q: u64, k: &BTreeSet<u8>| {
            let e = map.entry(q).or_default();
            if !k.is_subset(e) {
                e.extend(k.iter().copied());
                work.push(q);
            }
        };
    for &q in rets {
        join(&mut map, &mut work, q, k0);
    }
    let mut fuel = 100_000;
    while let Some(pc) = work.pop() {
        fuel -= 1;
        if fuel == 0 || (lo <= pc && pc < hi) {
            return None;
        }
        let k = map[&pc].clone();
        let w = match text.fetch(pc) {
            None => continue,
            Some((4, w)) => w,
            Some(_) => return None,
        };
        let i = decode(w)?;
        if let Instr::Ecall = i {
            join(&mut map, &mut work, pc + 4, &k);
            continue;
        }
        if i.srcs().iter().any(|r| k.contains(&r.0)) {
            return None;
        }
        let mut k2 = k.clone();
        if let Some(rd) = i.dest() {
            k2.remove(&rd.0);
        }
        if k2.is_empty() {
            continue;
        }
        let succs = match i {
            Instr::Jal(_, o) => vec![pc.wrapping_add(o.signed() as u64)],
            Instr::Branch(_, _, _, o) => vec![pc + 4, pc.wrapping_add(o.signed() as u64)],
            Instr::Jalr(..) | Instr::Unimp | Instr::Ecall => return None,
            _ => vec![pc + 4],
        };
        for q in succs {
            join(&mut map, &mut work, q, &k2);
        }
    }
    Some(
        map.into_iter()
            .filter(|(_, k)| !k.is_empty())
            .map(|(pc, k)| (pc, k.into_iter().collect()))
            .collect(),
    )
}

/// The certificate with its agreement table's entries split out (`ref_k`), each entry checked by
/// its own kernel `decide` (`tab_k`), and `tab_ok : TableOk cert.table`.
/// The typed exports of `Stage1.lean`, in `{p}.Left` and `{p}.Right`.
fn stage1_exports(stage1: &str, p: &str) -> Result<String, String> {
    let a = stage1
        .find("namespace NoCompiler.Typed.Export.left")
        .ok_or("Stage1.lean: no left export")?;
    let b = stage1
        .find("end NoCompiler.Typed.Export.right")
        .ok_or("Stage1.lean: no right export")?;
    Ok(stage1[a..b + "end NoCompiler.Typed.Export.right".len()]
        .replace("NoCompiler.Typed.Export.left", &format!("{p}.Left"))
        .replace("NoCompiler.Typed.Export.right", &format!("{p}.Right")))
}

/// The certificate's definitions (`pre_k`, `ref_k`, `cert`) and its number of table entries.
fn cert_defs(cert: &str) -> Result<(String, usize), String> {
    let (main, ents) = crate::prove::split_table(cert)?;
    let (main, pres) = split_list(&main, "pre := [", "pre")?;
    let mut t = String::new();
    for (k, e) in pres.iter().enumerate() {
        t += &format!("def pre_{k} : Tm := {e}\n");
    }
    for (k, e) in ents.iter().enumerate() {
        t += &format!("def ref_{k} : List (Tm × Bool) × List Typed.Cert := {e}\n");
    }
    t += &format!("def cert : Cert := {main}\n");
    Ok((t, ents.len()))
}

fn table_thms(cert: &str) -> Result<String, String> {
    let (mut t, n) = cert_defs(cert)?;
    let ents = 0..n;
    let mut v = Vec::new();
    for k in ents.clone() {
        t += &format!(
            "theorem tab_{k} : (refuteQuery ref_{k}.1).check ref_{k}.2 = true := by decide +kernel\n"
        );
        v.push(format!("tab_{k}"));
    }
    v.push("trivial".into());
    let tab = if n == 0 {
        "trivial".to_string()
    } else {
        format!("⟨{}⟩", v.join(", "))
    };
    t += &format!("theorem tab_ok : TableOk cert.table := {tab}");
    Ok(t)
}

/// The ELF symbol `name` (`.symtab`, a function): its address and size.
pub(crate) fn find_symbol(b: &[u8], name: &str) -> Result<(u64, u64), String> {
    let (shoff, shnum) = (rd(b, 40, 8)?, rd(b, 60, 2)?);
    for i in 0..shnum {
        let s = (shoff + 64 * i) as usize;
        if rd(b, s + 4, 4)? != 2 {
            continue;
        }
        let (off, size, link) = (rd(b, s + 24, 8)?, rd(b, s + 32, 8)?, rd(b, s + 40, 4)?);
        let strs = rd(b, (shoff + 64 * link) as usize + 24, 8)? as usize;
        for k in 0..size / 24 {
            let e = (off + 24 * k) as usize;
            let n = strs + rd(b, e, 4)? as usize;
            let end = b[n..].iter().position(|&c| c == 0).map_or(n, |z| n + z);
            if &b[n..end] == name.as_bytes() && b[e + 4] & 0xf == 2 {
                let (v, sz) = (rd(b, e + 8, 8)?, rd(b, e + 16, 8)?);
                if sz == 0 {
                    return Err(format!("symbol {name} has size 0: give START:END"));
                }
                return Ok((v, sz));
            }
        }
    }
    Err(format!(
        "no function symbol {name} in .symtab (give START:END)"
    ))
}

/// What a failing generated theorem checks, for the build log's errors in `dir`.
pub(crate) fn diagnose(dir: &Path, log: &str) -> Vec<String> {
    let mut out = Vec::new();
    for l in log.lines() {
        let Some(rest) = l.strip_prefix("error: ") else {
            continue;
        };
        let Some((file, pos)) = rest.split_once(".lean:") else {
            continue;
        };
        let module = file.rsplit('/').next().unwrap_or(file);
        let line: usize = pos
            .split(':')
            .next()
            .and_then(|n| n.parse().ok())
            .unwrap_or(0);
        let src = fs::read_to_string(dir.join(format!("{module}.lean"))).unwrap_or_default();
        let thm = src
            .lines()
            .take(line)
            .filter_map(|x| {
                x.strip_prefix("theorem ")
                    .and_then(|t| t.split_whitespace().next())
            })
            .last()
            .unwrap_or("?");
        let what = match (module, thm.trim_end_matches(|c: char| c.is_ascii_digit())) {
            ("RegionOk", "left_ok" | "left_leaf") => "the original's typed check of the region",
            ("RegionOk", "right_ok") => "the candidate's typed check",
            ("RegionOk", "rel_ok") => "the region certificate (rel check)",
            ("RegionOk", "sig_ok") => "the signatures: precondition, weaker, memory-free candidate",
            ("Parsed", _) => "the ELF header parse differs from the generated `elfL`",
            ("Elf", "bindL" | "bindR") => "the region words in the code images",
            ("Elf", "noFp_ok") => "the candidate has an entry capability or a stack frame (noFpR)",
            ("Elf", _) => "an image fact (generator bug: please report)",
            ("Cfi", "walk_") => {
                "a static successor (jump, branch, fall-through) of an instruction outside the region lies in it, in this chunk of file offsets"
            }
            ("Cfi", "atEntry") => "the ELF entry point lies in the region",
            ("Hyps", "calls_all") => {
                "a call site is not a 4-byte `jalr ra` with an aligned return address outside the region"
            }
            ("Hyps", "region_scan") => {
                "a region instruction writes ra or sp, is a call, an ecall or a jump other than `ret`, or leaves word alignment"
            }
            ("Hyps", "free_ok") => "the signature has facts, capabilities or a stack (freePre)",
            ("Hyps", "noEcall_scan") => "a halfword of the region fetches as ecall",
            ("Addr", "text_") => {
                "an auipc/lui pair in this chunk may materialize the entry (address taken)"
            }
            ("Addr", "data_") => {
                "a 4-byte value equal to the entry in this chunk of file offsets (address taken)"
            }
            _ => "",
        };
        out.push(format!(
            "{module}.{thm} (line {line}) failed{}{what}",
            if what.is_empty() { "" } else { ": " }
        ));
    }
    out.dedup();
    out
}

/// `target` relative to the directory `from`, for `file_tree`, which reads a relative path from the
/// module's directory: the generated modules move with the checkout.
pub(crate) fn relative(target: &Path, from: &Path) -> String {
    let from = std::env::current_dir().map_or(from.to_path_buf(), |c| c.join(from));
    let from: Vec<_> = from
        .components()
        .filter(|c| !matches!(c, std::path::Component::CurDir))
        .collect();
    let to: Vec<_> = target.components().collect();
    let n = from.iter().zip(&to).take_while(|(a, b)| a == b).count();
    if n <= 1 {
        return target.display().to_string();
    }
    let mut r = PathBuf::new();
    for _ in n..from.len() {
        r.push("..");
    }
    for c in &to[n..] {
        r.push(c);
    }
    r.display().to_string()
}

fn set_exec(p: &Path) -> Result<(), String> {
    use std::os::unix::fs::PermissionsExt;
    fs::set_permissions(p, fs::Permissions::from_mode(0o755)).map_err(|e| e.to_string())
}

pub(crate) fn sha256_hex(b: &[u8]) -> String {
    use sha2::Digest;
    sha2::Sha256::digest(b)
        .iter()
        .map(|x| format!("{x:02x}"))
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    const CAND: &str = "#: fn identity [n]
#:   in a0: int(n)
#:   where 0 ≤ n
#:   out a1: int
#:   stack 0
    .text
    .globl identity
identity:
    mv a1, a0
    ret
";

    /// The result registers come from the parsed signature of the named function.
    #[test]
    fn sig_outs_from_the_structured_signature() {
        assert_eq!(sig_outs(CAND, "identity"), Some(vec![11]));
        // another function: no signature, every register observed
        assert_eq!(sig_outs(CAND, "other"), None);
        // a result outside a0–a7
        let s0 = CAND.replace("out a1: int", "out s0: int");
        assert_eq!(sig_outs(&s0, "identity"), None);
        // a commented-out `out` line is not a result (the old text scan read any `#: … out`)
        let two = CAND.replace("#:   stack 0", "#:   stack 0\n# out a2: int");
        assert_eq!(sig_outs(&two, "identity"), Some(vec![11]));
    }
}
