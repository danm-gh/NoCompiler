//! The AArch64 counterpart of `exec.rs`: every function the AArch64
//! checker accepts is run on the linked image, from random entry states that satisfy its
//! signature, by upstream's evaluator under nocompiler's step relation (`A64.Step c P`, the
//! relation the theorems are about; `lean/tools/A64Exec.lean`, built as `lake build a64exec`).
//! `P` is the signature's permission (the capabilities' ranges, `rw` for writes, the stack below
//! the entry `sp`), the memory `P` names is mapped with the matching hardware permission
//! (`A64.Mapped`), and the run must stay in the code region of the function and its callees.
//! A step that does not exist (an instruction outside the profile, an access outside `P`, a
//! fault status), leaving the code region, a run that does not end, or a return that breaks the
//! signature (x19 to x29, sp, the low halves of v8 to v15, `out`, the exit constraint, exit
//! fields) means the checker or a rule is wrong. It cannot show there is no hole; it can find
//! one.
//!
//! Callees: a function of the image runs for real. One without a body (an `extern` or
//! body-less `unsafe` signature) is placed at an unused address and modelled by its contract:
//! checks of what the caller provides, then the callee's effects as the signature allows them
//! (what the caller's theorem assumes, `Lib.Ok`). `a64_extern_bodies_meet_their_declarations`
//! instead links the body another corpus file has (as benchmarks/memory-safety/musl-a64/prove.sh does),
//! which checks the declarations, not the checker.
//!
//! Needs clang, ld.lld and lake with the Lean project built; prints SKIPPED without them.

mod oracle;

use nocompiler_typed::a64;
use nocompiler_typed::formula::Formula;
use nocompiler_typed::lin::{Lin, TWO64, Var};
use nocompiler_typed::sig::{CapKind, Sig};
use nocompiler_typed::syntax::{FnKind, Mode};
use std::collections::{BTreeMap, BTreeSet};
use std::io::{BufRead, BufReader, Write};
use std::path::{Path, PathBuf};
use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};

// ---------------------------------------------------------------------------------------------
// valuations (as exec.rs)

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

fn eval_lin(e: &Lin, v: &BTreeMap<Var, i128>) -> Option<i128> {
    let mut s = e.konst;
    for (x, c) in &e.terms {
        s = s.checked_add(c.checked_mul(*v.get(x)?)?)?;
    }
    Some(s)
}

fn eval_f(f: &Formula, v: &BTreeMap<Var, i128>) -> Option<bool> {
    Some(match f {
        Formula::True => true,
        Formula::False => false,
        Formula::Ge(e) => eval_lin(e, v)? >= 0,
        Formula::Eq(e) => eval_lin(e, v)? == 0,
        Formula::Dvd(c, e) => eval_lin(e, v)?.rem_euclid(*c) == 0,
        Formula::And(g) => {
            for h in g {
                if !eval_f(h, v)? {
                    return Some(false);
                }
            }
            true
        }
        Formula::Or(g) => {
            for h in g {
                if eval_f(h, v)? {
                    return Some(true);
                }
            }
            false
        }
        Formula::Not(g) => !eval_f(g, v)?,
    })
}

/// Variables the entry constraint fixes (`c·x + k = 0`): the data symbols' addresses
/// (`ℓ = address`, from the image).
fn pinned(s: &Sig) -> BTreeMap<Var, i128> {
    let mut out = BTreeMap::new();
    for f in &s.pre {
        if let Formula::Eq(e) = f
            && e.terms.len() == 1
        {
            let (x, c) = e.terms.iter().map(|(a, b)| (*a, *b)).next().unwrap();
            if c != 0 && e.konst % c == 0 {
                out.insert(x, -e.konst / c);
            }
        }
    }
    out
}

/// (base, length, mode, fields, byte fields, 4-byte fields) of one capability's memory.
type Layout = (
    u64,
    u64,
    Mode,
    BTreeMap<i128, Lin>,
    BTreeMap<i128, Lin>,
    BTreeMap<i128, Lin>,
);

/// A valuation and memory layout for `s` (exec.rs's `sample`); `None` if the signature is
/// outside what this tester handles or no sample satisfies it.
fn sample(
    s: &Sig,
    fixed: &BTreeMap<Var, i128>,
    rng: &mut Rng,
) -> Option<(BTreeMap<Var, i128>, Vec<Layout>)> {
    let caps: Vec<_> = s.borrow.iter().chain(&s.take).collect();
    if caps.iter().any(|c| c.guard != Formula::True) {
        return None;
    }
    let caps: Vec<_> = caps
        .into_iter()
        .filter(|c| !matches!(c.kind, CapKind::Token(_)))
        .collect();
    let mut bases: Vec<Var> = Vec::new();
    for c in &caps {
        if let CapKind::Bytes { base, .. } = &c.kind {
            bases.push(base.as_var()?);
        }
    }
    'try_: for _ in 0..400 {
        let mut v: BTreeMap<Var, i128> = fixed.clone();
        for p in &s.params {
            if bases.contains(p) || v.contains_key(p) {
                continue;
            }
            let x = match rng.below(9) {
                6 => -(rng.below(8) as i128) - 1,
                7 => (1i128 << 63) + rng.below(4) as i128,
                8 => (1i128 << 31) - 2 + rng.below(4) as i128,
                0 => 0,
                1 => 1,
                2 => rng.below(8) as i128,
                3 => rng.below(70) as i128,
                4 => (rng.below(4) as i128) * 8,
                _ => rng.below(300) as i128,
            };
            v.insert(*p, x);
        }
        let mut layout = Vec::new();
        let mut next_area: u64 = 0x4000_0000;
        for c in &caps {
            let CapKind::Bytes {
                base,
                len,
                mode,
                fields,
                u8s,
                i32s,
                ..
            } = &c.kind
            else {
                unreachable!()
            };
            let b = base.as_var()?;
            let mis = match rng.below(4) {
                0 => rng.below(16),
                _ => 0,
            };
            let a = match v.get(&b) {
                Some(x) => *x as u64,
                None => {
                    let a = next_area + mis;
                    v.insert(b, a as i128);
                    a
                }
            };
            let Some(n) = eval_lin(len, &v) else {
                continue 'try_;
            };
            if !(0..=1 << 20).contains(&n) {
                continue 'try_;
            }
            layout.push((
                a,
                n as u64,
                *mode,
                fields.clone(),
                u8s.clone(),
                i32s.clone(),
            ));
            next_area += 0x100_0000;
        }
        // pointers into a capability: a parameter used in no range may be re-drawn as some
        // capability's base plus a small offset
        let in_ranges: Vec<Var> = caps
            .iter()
            .filter_map(|c| match &c.kind {
                CapKind::Bytes { base, len, .. } => {
                    Some(base.vars().chain(len.vars()).collect::<Vec<_>>())
                }
                _ => None,
            })
            .flatten()
            .collect();
        if !layout.is_empty() {
            for p in &s.params {
                if !in_ranges.contains(p) && !fixed.contains_key(p) && rng.below(2) == 0 {
                    let (a, n, _, _, _, _) = layout[rng.below(layout.len() as u64) as usize];
                    v.insert(*p, (a + rng.below(n + 1)) as i128);
                }
            }
        }
        if eval_f(&Formula::and(s.pre.clone()), &v) != Some(true) {
            continue;
        }
        for (a, n, _, f, u, w4) in &layout {
            for k in f.keys() {
                if *k + 8 > *n as i128 || (*a as i128 + k) % 8 != 0 {
                    continue 'try_;
                }
            }
            if u.keys().any(|k| *k + 1 > *n as i128) {
                continue 'try_;
            }
            for (k, e) in w4 {
                let in_range = eval_lin(e, &v).is_some_and(|x| (-(1 << 31)..1 << 31).contains(&x));
                if *k + 4 > *n as i128 || (*a as i128 + k) % 4 != 0 || !in_range {
                    continue 'try_;
                }
            }
        }
        return Some((v, layout));
    }
    None
}

// ---------------------------------------------------------------------------------------------
// the machine (lean/tools/A64Exec.lean)

struct Driver {
    _child: Child,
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
        Driver {
            _child: child,
            stdin,
            out,
        }
    }
    fn send(&mut self, line: &str) {
        writeln!(self.stdin, "{line}").unwrap();
        if let Ok(f) = std::env::var("NC_A64_EXEC_TRACE") {
            let mut o = std::fs::OpenOptions::new()
                .append(true)
                .create(true)
                .open(f)
                .unwrap();
            writeln!(o, "{line}").unwrap();
        }
    }
    fn ask(&mut self, line: &str) -> String {
        self.send(line);
        self.stdin.flush().unwrap();
        let mut s = String::new();
        self.out.read_line(&mut s).unwrap();
        assert!(
            !s.starts_with("error") && !s.is_empty(),
            "a64exec: {s} (after {line})"
        );
        s.trim().to_string()
    }
    fn mem(&mut self, a: u64, perm: &str, bytes: &[u8]) {
        for (k, ch) in bytes.chunks(1 << 16).enumerate() {
            let h: String = ch.iter().map(|b| format!("{b:02x}")).collect();
            self.send(&format!("mem {:x} {perm} {h}", a + (k as u64) * (1 << 16)));
        }
    }
    fn regs(&mut self) -> Regs {
        let l = self.ask("regs");
        let v: Vec<u64> = l
            .split(' ')
            .skip(1)
            .map(|t| u64::from_str_radix(t, 16).unwrap())
            .collect();
        Regs {
            x: v[..31].try_into().unwrap(),
            sp: v[31],
            pc: v[32],
            nzcv: v[33],
            vlo: v[34..42].try_into().unwrap(),
        }
    }
    fn read(&mut self, a: u64, n: u64) -> Vec<u8> {
        let l = self.ask(&format!("read {a:x} {n:x}"));
        let h = l.strip_prefix("bytes ").unwrap_or("");
        (0..h.len() / 2)
            .map(|k| u8::from_str_radix(&h[2 * k..2 * k + 2], 16).unwrap())
            .collect()
    }
}

#[derive(Clone, Debug, PartialEq)]
struct Regs {
    x: [u64; 31],
    sp: u64,
    pc: u64,
    #[allow(dead_code)]
    nzcv: u64,
    vlo: [u64; 8],
}

impl Regs {
    fn get(&self, r: u8) -> u64 {
        if r < 31 { self.x[r as usize] } else { self.sp }
    }
}

const RET_MAGIC: u64 = 0xdead_0000;
const STUB_BASE: u64 = 0x0800_0000;
const STACK_TOP: u64 = 0x7000_0000;
const MAX_STEPS: u64 = 100_000;
/// x19 to x29 and sp (AAPCS64's callee-saved general registers, `A64.preservedRegs`).
const PRESERVED: [u8; 12] = [19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31];

// ---------------------------------------------------------------------------------------------
// images

fn have(tool: &str) -> bool {
    Command::new(tool)
        .arg("--version")
        .output()
        .is_ok_and(|o| o.status.success())
}

fn root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..")
}

/// `lean/.lake/build/bin/a64exec`, built if needed; `None` without lake or a built project.
/// Built once per test binary: two `lake build`s of one workspace at once fail.
fn driver_bin() -> Option<PathBuf> {
    static BIN: std::sync::OnceLock<Option<PathBuf>> = std::sync::OnceLock::new();
    BIN.get_or_init(build_driver).clone()
}

fn build_driver() -> Option<PathBuf> {
    let lean = root().join("lean");
    if !have("clang") || !have("ld.lld") || !have("lake") || !lean.join(".lake/build").exists() {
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

struct Image {
    syms: BTreeMap<String, u64>,
    sizes: BTreeMap<String, u64>,
    text: (u64, Vec<u32>),
    /// Callees without a body, at their stub addresses.
    stubs: BTreeMap<u64, String>,
    /// The allocated sections that are not code: (address, writable, bytes), as a loader maps
    /// them (`SHT_NOBITS` zero).
    data: Vec<(u64, bool, Vec<u8>)>,
}

/// The allocated, non-executable sections of an ELF64 little-endian file.
fn data_sections(b: &[u8]) -> Vec<(u64, bool, Vec<u8>)> {
    let u16_ = |o: usize| u16::from_le_bytes([b[o], b[o + 1]]) as usize;
    let u32_ = |o: usize| u32::from_le_bytes(b[o..o + 4].try_into().unwrap());
    let u64_ = |o: usize| u64::from_le_bytes(b[o..o + 8].try_into().unwrap());
    let (shoff, shentsize, shnum) = (u64_(0x28) as usize, u16_(0x3a), u16_(0x3c));
    let mut out = Vec::new();
    for k in 0..shnum {
        let h = shoff + k * shentsize;
        let (ty, flags, addr, off, size) = (
            u32_(h + 4),
            u64_(h + 8),
            u64_(h + 0x10),
            u64_(h + 0x18) as usize,
            u64_(h + 0x20),
        );
        const ALLOC: u64 = 2;
        const WRITE: u64 = 1;
        const EXEC: u64 = 4;
        if flags & ALLOC == 0 || flags & EXEC != 0 || size == 0 {
            continue;
        }
        let bytes = if ty == 8 {
            vec![0; size as usize]
        } else {
            b[off..off + size as usize].to_vec()
        };
        out.push((addr, flags & WRITE != 0, bytes));
    }
    out
}

/// Assembles and links `src` (`--no-relax`, as `safe prove`); an `extern` callee is linked
/// from the corpus file of `dir` that defines it, else placed at a stub address.
fn build(
    dir: &Path,
    file: &Path,
    prog: &a64::parse::Program,
    tmp: &Path,
    bodies: bool,
) -> Option<Image> {
    let stem = file.file_stem().unwrap().to_string_lossy().to_string();
    let ok = |c: &mut Command| c.output().is_ok_and(|o| o.status.success());
    let obj = tmp.join(format!("{stem}.o"));
    if !ok(Command::new("clang")
        .args([
            "--target=aarch64-unknown-elf",
            "-march=armv8.2-a+dotprod",
            "-c",
        ])
        .arg(file)
        .arg("-o")
        .arg(&obj))
    {
        return None;
    }
    let mut objs = vec![obj];
    let mut defsyms = Vec::new();
    let mut stubs = BTreeMap::new();
    let defined: BTreeSet<&str> = prog.funcs.iter().map(|f| f.name.as_str()).collect();
    let others: Vec<PathBuf> = std::fs::read_dir(dir)
        .unwrap()
        .map(|e| e.unwrap().path())
        .filter(|p| p.extension().is_some_and(|x| x == "s") && p != file)
        .collect();
    for (s, _) in &prog.sigs {
        if s.kind == FnKind::Safe || defined.contains(s.name.as_str()) {
            continue;
        }
        let globl = format!("\t.globl {}", s.name);
        let body = others.iter().filter(|_| bodies).find(|p| {
            std::fs::read_to_string(p).is_ok_and(|t| t.lines().any(|l| l.trim_end() == globl))
        });
        match body {
            Some(p) => {
                let o = tmp.join(format!("{stem}.ext.{}.o", s.name));
                if !ok(Command::new("clang")
                    .args([
                        "--target=aarch64-unknown-elf",
                        "-march=armv8.2-a+dotprod",
                        "-c",
                    ])
                    .arg(p)
                    .arg("-o")
                    .arg(&o))
                {
                    return None;
                }
                objs.push(o);
            }
            None => {
                let a = STUB_BASE + 0x100 * stubs.len() as u64;
                defsyms.push(format!("--defsym={}={a:#x}", s.name));
                stubs.insert(a, s.name.clone());
            }
        }
    }
    let elf = tmp.join(format!("{stem}.elf"));
    if !ok(Command::new("ld.lld")
        .args(["--entry=0", "--no-relax", "--unresolved-symbols=ignore-all"])
        .args(&defsyms)
        .arg("-o")
        .arg(&elf)
        .args(&objs))
    {
        return None;
    }
    let bytes = std::fs::read(&elf).unwrap();
    let syms = nocompiler_typed::object::symbol_addresses(&bytes).ok()?;
    let sizes = nocompiler_typed::object::symbol_sizes_any(&bytes).ok()?;
    let text = nocompiler_typed::object::text_words(&bytes).ok()?;
    let data = data_sections(&bytes);
    Some(Image {
        syms,
        sizes,
        text,
        stubs,
        data,
    })
}

/// The linked address of each data symbol (a64/cli.rs's `data_addresses`): the symbol table,
/// or for an assembler-local label the `adrp` and its `:lo12:` decoded from the image.
fn data_addresses(prog: &a64::parse::Program, img: &Image) -> BTreeMap<String, u64> {
    use a64::parse::{Addr, Ins};
    let mut out: BTreeMap<String, u64> = prog
        .data
        .keys()
        .filter_map(|n| img.syms.get(n).map(|a| (n.clone(), *a)))
        .collect();
    let text = &img.text;
    let word = |a: u64| -> Option<u32> {
        let k = a.checked_sub(text.0)? / 4;
        text.1.get(k as usize).copied()
    };
    for f in &prog.funcs {
        let Some(&entry) = img.syms.get(&f.name) else {
            continue;
        };
        for (k, p) in f.instrs.iter().enumerate() {
            let Ins::Adr { at, page, .. } = &p.ins else {
                continue;
            };
            if out.contains_key(&at.sym) || !prog.data.contains_key(&at.sym) {
                continue;
            }
            let pc = entry + 4 * k as u64;
            let Some(w) = word(pc) else { continue };
            let imm = (((w >> 5) & 0x7ffff) << 2 | ((w >> 29) & 3)) as i64;
            let imm = (imm << 43) >> 43;
            let a = if *page {
                let lo = f.instrs.iter().enumerate().find_map(|(m, q)| {
                    let w = word(entry + 4 * m as u64)?;
                    let imm12 = ((w >> 10) & 0xfff) as u64;
                    match &q.ins {
                        Ins::AddLo12 { at: b, .. } if b == at => Some(imm12),
                        Ins::Ldr {
                            addr: Addr::Lo12(_, b),
                            ..
                        } if b == at => Some(imm12 << (w >> 30)),
                        _ => None,
                    }
                });
                let Some(lo) = lo else { continue };
                ((pc & !0xfff) as i64 + (imm << 12) + lo as i64 - at.off) as u64
            } else {
                (pc as i64 + imm - at.off) as u64
            };
            out.insert(at.sym.clone(), a);
        }
    }
    out
}

// ---------------------------------------------------------------------------------------------
// one run

#[derive(Clone, Debug)]
struct Region {
    lo: u64,
    hi: u64,
    write: bool,
}

struct Case<'a> {
    d: &'a mut Driver,
    sigs: &'a BTreeMap<String, Sig>,
    stubs: &'a BTreeMap<u64, String>,
    regions: Vec<Region>,
    revoked: Vec<(u64, u64)>,
    next_alloc: u64,
}

#[derive(Debug)]
enum Stop {
    Returned(Box<Regs>),
    /// The process ended (exit or exit_group): `Done`'s exit branch, nothing more to check.
    Exited,
    Fault(String),
    /// The environment could not be modelled for this run (no sample of a contract).
    Skip,
}

impl Case<'_> {
    fn allowed(&self, a: u64, w: u64, write: bool) -> bool {
        (0..w).all(|i| {
            let b = a.wrapping_add(i);
            !self.revoked.iter().any(|(lo, hi)| *lo <= b && b < *hi)
                && self
                    .regions
                    .iter()
                    .any(|r| r.lo <= b && b < r.hi && (!write || r.write))
        })
    }

    /// Sends the permission: the regions less the revoked ranges.
    fn sync_perm(&mut self) {
        self.d.send("clearperm");
        for r in &self.regions {
            let mut pieces = vec![(r.lo, r.hi)];
            for (lo, hi) in &self.revoked {
                pieces = pieces
                    .into_iter()
                    .flat_map(|(a, b)| {
                        let mut v = Vec::new();
                        if a < *lo.min(&b) {
                            v.push((a, *lo.min(&b)));
                        }
                        if *hi.max(&a) < b {
                            v.push((*hi.max(&a), b));
                        }
                        v
                    })
                    .collect();
            }
            for (a, b) in pieces {
                if b > a {
                    let k = if r.write { "wr" } else { "rd" };
                    self.d.send(&format!("allow {k} {a:x} {:x}", b - a));
                }
            }
        }
    }

    fn run(&mut self, budget: u64, rng: &mut Rng) -> Stop {
        let mut steps = 0;
        loop {
            let l = self.d.ask(&format!("run {:x}", budget - steps));
            let w: Vec<&str> = l.splitn(3, ' ').collect();
            let k = u64::from_str_radix(w[1], 16).unwrap();
            match w[0] {
                "stop" => {
                    steps += u64::from_str_radix(w[2], 16).unwrap();
                    let pc = k;
                    let regs = self.d.regs();
                    if pc == RET_MAGIC {
                        return Stop::Returned(Box::new(regs));
                    }
                    let name = self.stubs[&pc].clone();
                    let Some(sig) = self.sigs.get(&name) else {
                        return Stop::Fault(format!("call of '{name}' without a signature"));
                    };
                    let sig = sig.clone();
                    match self.contract(&sig, &regs, rng) {
                        Ok(true) => {}
                        Ok(false) => return Stop::Skip,
                        Err(e) => return Stop::Fault(e),
                    }
                }
                "exit" => return Stop::Exited,
                "fault" => return Stop::Fault(format!("after {k} steps: {}", w[2])),
                _ => return Stop::Fault(format!("did not end in {budget} steps")),
            }
        }
    }

    /// A call of a function known only by its contract (exec.rs's `contract`): check what the
    /// caller must provide, then act as some function satisfying the contract would, and
    /// return to x30. `Ok(false)`: no valuation found (the run is skipped).
    fn contract(&mut self, sig: &Sig, regs: &Regs, rng: &mut Rng) -> Result<bool, String> {
        let mut cands: Vec<BTreeMap<Var, i128>> = vec![BTreeMap::new()];
        for (r, e) in &sig.ins {
            if let Some(v) = e.as_var().filter(|v| sig.params.contains(v)) {
                let u = regs.get(r.0) as i128;
                let mut next = Vec::new();
                for c in &cands {
                    for x in [u, u - TWO64] {
                        let mut c2 = c.clone();
                        c2.insert(v, x);
                        next.push(c2);
                    }
                }
                cands = next;
                cands.truncate(16);
            }
        }
        for c in &mut cands {
            for cl in sig.borrow.iter().chain(&sig.take) {
                if let CapKind::Bytes { base, len, .. } = &cl.kind
                    && let (Some(b), Some(lv)) = (eval_lin(base, c), len.as_var())
                    && !c.contains_key(&lv)
                    && let Some(rg) = self.regions.iter().find(|rg| rg.lo as i128 == b)
                {
                    c.insert(lv, (rg.hi - rg.lo) as i128);
                }
            }
        }
        let pre = Formula::and(sig.pre.clone());
        let Some(th) = cands.into_iter().find(|c| eval_f(&pre, c) == Some(true)) else {
            if sig
                .params
                .iter()
                .all(|v| sig.ins.iter().any(|(_, e)| e.as_var() == Some(*v)))
            {
                return Err(format!(
                    "call of '{}': no valuation of the arguments satisfies the precondition",
                    sig.name
                ));
            }
            return Ok(false);
        };
        if sig.params.iter().any(|v| !th.contains_key(v)) {
            return Ok(false);
        }
        // the callee's stack: below sp, inside what the caller may write
        let sp = regs.sp;
        if sp % 16 != 0 {
            return Err(format!("call of '{}': sp {sp:#x} not 16-aligned", sig.name));
        }
        let st = sig.stack as u64;
        if st > 0 && !self.allowed(sp.wrapping_sub(st), st, true) {
            return Err(format!(
                "call of '{}': its {st} bytes of stack below sp {sp:#x} are not the caller's",
                sig.name
            ));
        }
        let mut rw_ranges = Vec::new();
        for (k, cl) in sig.borrow.iter().chain(&sig.take).enumerate() {
            let CapKind::Bytes {
                base, len, mode, ..
            } = &cl.kind
            else {
                continue;
            };
            let (b, n) = (eval_lin(base, &th).unwrap(), eval_lin(len, &th).unwrap());
            if n < 0 {
                return Err(format!("call of '{}': negative length {n}", sig.name));
            }
            if n > 0
                && (b < 0 || b + n > TWO64 || !self.allowed(b as u64, n as u64, *mode == Mode::Rw))
            {
                return Err(format!(
                    "call of '{}': clause {} range [{b:#x}, +{n}) not permitted to the caller",
                    sig.name,
                    k + 1
                ));
            }
            if *mode == Mode::Rw {
                rw_ranges.push((b as u64, n as u64));
            }
            if k >= sig.borrow.len() {
                self.revoked.push((b as u64, (b + n) as u64));
            }
        }
        // the callee may write what it was lent rw and its stack
        if st > 0 {
            rw_ranges.push((sp - st, st));
        }
        for (b, n) in &rw_ranges {
            let bytes: Vec<u8> = (0..*n).map(|_| rng.next() as u8).collect();
            self.d.mem(*b, "rw", &bytes);
        }
        // AAPCS64: x0 to x18 and x30 are not preserved, nor are the flags
        let ret = regs.x[30];
        for r in (0..=18).chain([30]) {
            let v = rng.next();
            self.d.send(&format!("reg {r:x} {v:x}"));
        }
        self.d.send(&format!("nzcv {:x}", rng.below(16)));
        // results: given capabilities; the other result variables sampled
        for _ in 0..300 {
            let mut t2 = th.clone();
            for g in &sig.give {
                if let CapKind::Bytes { base, .. } = &g.kind
                    && let Some(v) = base.as_var().filter(|v| sig.out_vars.contains(v))
                {
                    t2.insert(v, self.next_alloc as i128);
                }
            }
            for v in &sig.out_vars {
                if !t2.contains_key(v) {
                    let x = match rng.below(5) {
                        0 => 0,
                        1 => -1,
                        2 => rng.below(8) as i128,
                        3 => {
                            th.values()
                                .nth(rng.below(th.len().max(1) as u64) as usize)
                                .copied()
                                .unwrap_or(0)
                                - rng.below(3) as i128
                        }
                        _ => rng.below(100) as i128,
                    };
                    t2.insert(*v, x);
                }
            }
            if eval_f(&Formula::and(sig.post.clone()), &t2) != Some(true) {
                continue;
            }
            for g in &sig.give {
                if eval_f(&g.guard, &t2) != Some(true) {
                    continue;
                }
                if let CapKind::Bytes {
                    base, len, mode, ..
                } = &g.kind
                {
                    let (b, n) = (eval_lin(base, &t2).unwrap(), eval_lin(len, &t2).unwrap());
                    if n > 1 << 20 || b < 0 || n < 0 {
                        return Ok(false);
                    }
                    let (b, n) = (b as u64, n as u64);
                    if b >= self.next_alloc {
                        // fresh memory, mapped
                        let bytes: Vec<u8> = (0..n).map(|_| rng.next() as u8).collect();
                        let p = if *mode == Mode::Rw { "rw" } else { "r" };
                        self.d.mem(b, p, &bytes);
                        self.next_alloc = (b + n + 0x10_0000).next_multiple_of(0x1000);
                    }
                    // given back: no longer revoked
                    self.revoked.retain(|(lo, hi)| !(b <= *lo && *hi <= b + n));
                    self.regions.push(Region {
                        lo: b,
                        hi: b + n,
                        write: *mode == Mode::Rw,
                    });
                }
            }
            for cl in &sig.borrow {
                if let CapKind::Bytes { base, .. } = &cl.kind {
                    let b = eval_lin(base, &t2).unwrap();
                    for (k, e) in cl.exit_fields() {
                        if let Some(x) = eval_lin(&e, &t2) {
                            let v = x.rem_euclid(TWO64) as u64;
                            self.d.mem((b + k) as u64, "rw", &v.to_le_bytes());
                        }
                    }
                }
            }
            for (r, e) in &sig.outs {
                let x = eval_lin(e, &t2).unwrap();
                self.d
                    .send(&format!("reg {:x} {:x}", r.0, x.rem_euclid(TWO64) as u64));
            }
            self.sync_perm();
            self.d.send(&format!("pc {ret:x}"));
            return Ok(true);
        }
        Ok(false)
    }
}

/// The function's code region: its symbol and its callees' (transitively), from the image.
fn code_region(
    name: &str,
    rep: &a64::check::Report,
    img: &Image,
    prog: &a64::parse::Program,
) -> Vec<(u64, u64)> {
    let mut seen = BTreeSet::new();
    let mut todo = vec![name.to_string()];
    let mut out = Vec::new();
    while let Some(n) = todo.pop() {
        if !seen.insert(n.clone()) {
            continue;
        }
        // a function of the file: its instructions (the Lean record's region, 4 bytes each);
        // a linked body: its symbol size
        let len = match prog.funcs.iter().find(|f| f.name == n) {
            Some(f) => Some(4 * f.instrs.len() as u64),
            None => img.sizes.get(&n).copied(),
        };
        if let (Some(a), Some(s)) = (img.syms.get(&n), len)
            && !img.stubs.values().any(|x| x == &n)
        {
            out.push((*a, s));
        }
        if let Some(fr) = rep.funcs.iter().find(|f| f.name == n) {
            todo.extend(fr.callees.iter().cloned());
            for (_, cs) in &fr.blrs {
                todo.extend(cs.iter().cloned());
            }
        }
        // an unsafe function with a body, or a linked extern body: what it calls by name
        if !rep
            .funcs
            .iter()
            .any(|f| f.name == n && f.kind == FnKind::Safe)
            && let Some(f) = prog.funcs.iter().find(|f| f.name == n)
        {
            for p in &f.instrs {
                if let a64::parse::Ins::Bl { callee } | a64::parse::Ins::TailCall { callee } =
                    &p.ins
                {
                    todo.push(callee.clone());
                }
            }
        }
    }
    out
}

struct Unit<'a> {
    img: &'a Image,
    sigs: &'a BTreeMap<String, Sig>,
    dom: Vec<(u64, u64)>,
}

fn run_case(d: &mut Driver, u: &Unit, name: &str, s: &Sig, rng: &mut Rng) -> Result<bool, String> {
    let fixed = pinned(s);
    let Some((v, layout)) = sample(s, &fixed, rng) else {
        return Ok(false);
    };
    let entry = u.img.syms[name];
    d.send("new");
    // the image's data sections, mapped as a loader maps them (read-only or writable); in the
    // permission only where the signature lends them
    for (a, w, bytes) in &u.img.data {
        d.mem(*a, if *w { "rw" } else { "r" }, bytes);
    }
    let mut regions = Vec::new();
    let fixed_bases: BTreeSet<u64> = fixed.values().map(|x| *x as u64).collect();
    for (a, n, mode, _, _, _) in &layout {
        regions.push(Region {
            lo: *a,
            hi: a + n,
            write: *mode == Mode::Rw,
        });
        if fixed_bases.contains(a) {
            continue; // a data symbol: its bytes are the image's
        }
        if *mode != Mode::Rw {
            let bytes: Vec<u8> = (0..*n).map(|_| rng.next() as u8).collect();
            d.mem(*a, "r", &bytes);
        }
    }
    // capabilities may overlap: writable ones mapped writable after the read-only ones
    for (a, n, mode, _, _, _) in &layout {
        if *mode == Mode::Rw && !fixed_bases.contains(a) {
            let bytes: Vec<u8> = (0..*n).map(|_| rng.next() as u8).collect();
            d.mem(*a, "rw", &bytes);
        }
    }
    for (a, _, _, fields, bytes, w4) in &layout {
        for (k, e) in w4 {
            let x = eval_lin(e, &v).ok_or("i32 field of an unsampled variable")?;
            d.mem((*a as i128 + k) as u64, "r", &(x as i32).to_le_bytes());
        }
        for (k, e) in fields {
            let x = eval_lin(e, &v).ok_or("field of an unsampled variable")?;
            let p = if layout.iter().any(|(b, n, m, _, _, _)| {
                *m == Mode::Rw
                    && *b <= (*a as i128 + k) as u64
                    && (*a as i128 + k) as u64 + 8 <= b + n
            }) {
                "rw"
            } else {
                "r"
            };
            d.mem(
                (*a as i128 + k) as u64,
                p,
                &(x.rem_euclid(TWO64) as u64).to_le_bytes(),
            );
        }
        for (k, e) in bytes {
            let x = eval_lin(e, &v).ok_or("byte field of an unsampled variable")?;
            d.mem((*a as i128 + k) as u64, "r", &[x as u8]);
        }
    }
    let sp = STACK_TOP;
    if s.stack > 0 {
        let st = s.stack as u64;
        regions.push(Region {
            lo: sp - st,
            hi: sp,
            write: true,
        });
        let bytes: Vec<u8> = (0..st).map(|_| rng.next() as u8).collect();
        d.mem(sp - st, "rw", &bytes);
    }
    let mut x = [0u64; 31];
    for r in x.iter_mut() {
        *r = rng.next();
    }
    for (r, e) in &s.ins {
        let val = eval_lin(e, &v).ok_or("in-register of an unsampled variable")?;
        if r.0 < 31 {
            x[r.0 as usize] = val.rem_euclid(TWO64) as u64;
        }
    }
    x[30] = RET_MAGIC;
    for (k, r) in x.iter().enumerate() {
        d.send(&format!("reg {k:x} {r:x}"));
    }
    d.send(&format!("reg 1f {sp:x}"));
    d.send(&format!("pc {entry:x}"));
    d.send(&format!("nzcv {:x}", rng.below(16)));
    let mut vlo = [0u64; 8];
    for (k, w) in vlo.iter_mut().enumerate() {
        *w = rng.next();
        d.send(&format!("vreg {:x} {:x}{:016x}", k + 8, rng.next(), *w));
    }
    for (a, n) in &u.dom {
        d.send(&format!("dom {a:x} {n:x}"));
    }
    d.send(&format!("stop {RET_MAGIC:x}"));
    for a in u.img.stubs.keys() {
        d.send(&format!("stop {a:x}"));
    }
    let mut case = Case {
        d,
        sigs: u.sigs,
        stubs: &u.img.stubs,
        regions,
        revoked: vec![],
        next_alloc: 0x5000_0000,
    };
    case.sync_perm();
    let what = |msg: String| format!("{name} with {:?}: {msg}", v.values().collect::<Vec<_>>());
    // a `partial` function need not end: a shorter run says as much
    let budget = if s.partial { 10_000 } else { MAX_STEPS };
    if std::env::var("NC_A64_EXEC_TIMES").is_ok() {
        eprintln!("    {name}: {:?}", v.values().collect::<Vec<_>>());
    }
    let regs = match case.run(budget, rng) {
        Stop::Skip => return Ok(false),
        Stop::Exited => return Ok(true),
        Stop::Fault(msg) if s.partial && msg.starts_with("did not end") => return Ok(true),
        Stop::Fault(msg) => return Err(what(msg)),
        Stop::Returned(r) => r,
    };
    for r in PRESERVED {
        let before = if r == 31 { sp } else { x[r as usize] };
        if regs.get(r) != before {
            return Err(what(format!("x{r} (31 = sp) not preserved")));
        }
    }
    if regs.vlo != vlo {
        return Err(what("the low half of a v8..v15 not preserved".into()));
    }
    // Q2: some choice of the result variables satisfies the out types and the exit constraint
    let mut cands: Vec<BTreeMap<Var, i128>> = vec![v.clone()];
    for (r, e) in &s.outs {
        if let Some(xv) = e.as_var().filter(|x| s.out_vars.contains(x)) {
            let uv = regs.get(r.0) as i128;
            let mut next = Vec::new();
            for c in &cands {
                for val in [uv, uv - TWO64] {
                    let mut c2 = c.clone();
                    c2.insert(xv, val);
                    next.push(c2);
                }
            }
            cands = next;
            cands.truncate(64);
        }
    }
    let post = Formula::and(s.post.clone());
    let decided: Vec<bool> = cands
        .iter()
        .filter_map(|c| {
            let outs_ok = s.outs.iter().all(|(r, e)| {
                eval_lin(e, c).is_none_or(|xv| xv.rem_euclid(TWO64) as u64 == regs.get(r.0))
            });
            eval_f(&post, c).map(|p| p && outs_ok)
        })
        .collect();
    if !decided.is_empty() && !decided.iter().any(|b| *b) {
        return Err(what(
            "returned registers violate 'out'/the exit constraint".into(),
        ));
    }
    for cl in &s.borrow {
        if let CapKind::Bytes { base, .. } = &cl.kind
            && let Some(b) = eval_lin(base, &v)
        {
            for (k, e) in cl.exit_fields() {
                let Some(c) = cands.first() else { continue };
                if let Some(xv) = eval_lin(&e, c) {
                    let got = case.d.read((b + k) as u64, 8);
                    if u64::from_le_bytes(got.try_into().unwrap()) != xv.rem_euclid(TWO64) as u64 {
                        return Err(what(format!(
                            "exit field {k} of a borrowed capability is wrong"
                        )));
                    }
                }
            }
        }
    }
    Ok(true)
}

// ---------------------------------------------------------------------------------------------
// files

struct Loaded {
    prog: a64::parse::Program,
    img: Image,
    rep: a64::check::Report,
}

fn load(dir: &Path, file: &Path, tmp: &Path, bodies: bool) -> Result<Loaded, String> {
    let src = std::fs::read_to_string(file).unwrap();
    let prog = a64::parse::parse(&src).map_err(|e| format!("syntax line {}: {}", e.line, e.msg))?;
    let img = build(dir, file, &prog, tmp, bodies).ok_or("assemble or link failed")?;
    let mut sym_addr = data_addresses(&prog, &img);
    for (n, a) in &img.syms {
        sym_addr.entry(n.clone()).or_insert(*a);
    }
    let rep = a64::check::check_program_at(&prog, Some(&sym_addr));
    Ok(Loaded { prog, img, rep })
}

fn corpus_files() -> Vec<(PathBuf, PathBuf)> {
    let mut out = Vec::new();
    let mut dirs = vec![
        root().join("tests/typed/corpus/a64"),
        root().join("tests/typed/corpus/musl-a64"),
        root().join("examples/typed/a64"),
    ];
    if let Ok(extra) = std::env::var("NC_A64_EXEC_DIR") {
        dirs.push(PathBuf::from(extra));
    }
    for d in dirs {
        let Ok(rd) = std::fs::read_dir(&d) else {
            continue;
        };
        let mut fs: Vec<PathBuf> = rd
            .map(|e| e.unwrap().path())
            .filter(|p| p.extension().is_some_and(|x| x == "s"))
            .collect();
        fs.sort();
        // NC_A64_EXEC_ONLY=stem: one file (for timing and traces)
        let only = std::env::var("NC_A64_EXEC_ONLY").ok();
        out.extend(
            fs.into_iter()
                .filter(|f| {
                    only.as_ref()
                        .is_none_or(|o| f.file_stem().is_some_and(|s| s.to_string_lossy() == *o))
                })
                .map(|f| (d.clone(), f)),
        );
    }
    out
}

fn runs() -> usize {
    std::env::var("NC_A64_EXEC_RUNS")
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(100)
}

/// Runs `name` of `l` with signature `s` up to `n` times; the first error, and whether any
/// run was made.
fn exercise(
    d: &mut Driver,
    l: &Loaded,
    name: &str,
    s: &Sig,
    n: usize,
    rng: &mut Rng,
) -> (Option<String>, bool) {
    let u = Unit {
        img: &l.img,
        sigs: &l.rep.callees,
        dom: code_region(name, &l.rep, &l.img, &l.prog),
    };
    let mut any = false;
    for _ in 0..n {
        let t = std::time::Instant::now();
        let r = run_case(d, &u, name, s, rng);
        if std::env::var("NC_A64_EXEC_TIMES").is_ok() && t.elapsed().as_secs_f64() > 0.2 {
            eprintln!("    slow run of {name}: {:.2} s", t.elapsed().as_secs_f64());
        }
        match r {
            Ok(true) => any = true,
            Ok(false) => {}
            Err(e) => return (Some(e), any),
        }
    }
    (None, any)
}

#[test]
fn a64_accepted_functions_do_not_get_stuck() {
    let Some(bin) = driver_bin() else {
        oracle::skipped("needs clang, ld.lld, lake and a built lean/ project");
        return;
    };
    let tmp = tempfile::tempdir().unwrap();
    let mut d = Driver::start(&bin);
    let mut rng = Rng(0x2545_f491_4f6c_dd1d);
    let mut ran = Vec::new();
    let mut skipped = Vec::new();
    let mut bad = Vec::new();
    let t0 = std::time::Instant::now();
    for (dir, file) in corpus_files() {
        let l = match load(&dir, &file, tmp.path(), false) {
            Ok(l) => l,
            Err(e) => {
                skipped.push(format!("{}: {e}", file.display()));
                continue;
            }
        };
        d.send(&format!(
            "code {:x} {}",
            l.img.text.0,
            l.img
                .text
                .1
                .iter()
                .map(|w| format!("{w:x}"))
                .collect::<Vec<_>>()
                .join(" ")
        ));
        for fr in &l.rep.funcs {
            if fr.error.is_some() || fr.kind != FnKind::Safe {
                continue;
            }
            let s = fr.sig.as_ref().unwrap();
            let t1 = std::time::Instant::now();
            let (err, any) = exercise(&mut d, &l, &fr.name, s, runs(), &mut rng);
            let stem = file.file_stem().unwrap().to_string_lossy();
            if std::env::var("NC_A64_EXEC_TIMES").is_ok() {
                eprintln!("  {stem}:{} {:.2} s", fr.name, t1.elapsed().as_secs_f64());
            }
            if let Some(e) = err {
                bad.push(format!("{stem}: {e}"));
            } else if any {
                ran.push(format!("{stem}:{}", fr.name));
            } else {
                skipped.push(format!("{stem}: {} (no sample)", fr.name));
            }
        }
    }
    eprintln!(
        "a64 exec: ran {} accepted functions in {:.1} s; skipped {}:\n  {}",
        ran.len(),
        t0.elapsed().as_secs_f64(),
        skipped.len(),
        skipped.join("\n  ")
    );
    assert!(
        bad.is_empty(),
        "accepted functions that got stuck:\n{}",
        bad.join("\n")
    );
    assert!(ran.len() > 40, "too few functions ran: {ran:?}");
}

fn send_code(d: &mut Driver, img: &Image) {
    d.send(&format!(
        "code {:x} {}",
        img.text.0,
        img.text
            .1
            .iter()
            .map(|w| format!("{w:x}"))
            .collect::<Vec<_>>()
            .join(" ")
    ));
}

/// Every rejected function of the AArch64 corpus, run against its signature: the ones where
/// the tester finds a fault (printed). Diagnostic (`--ignored`): the list the next test checks
/// was taken from its output.
#[test]
#[ignore]
fn a64_rejected_functions_survey() {
    let Some(bin) = driver_bin() else {
        oracle::skipped("see the module comment");
        return;
    };
    let tmp = tempfile::tempdir().unwrap();
    let mut d = Driver::start(&bin);
    let mut rng = Rng(0x9e37_79b9_7f4a_7c15);
    for (dir, file) in corpus_files() {
        let Ok(l) = load(&dir, &file, tmp.path(), false) else {
            continue;
        };
        send_code(&mut d, &l.img);
        for fr in &l.rep.funcs {
            let (Some(e), Some(s)) = (&fr.error, &fr.sig) else {
                continue;
            };
            if fr.kind != FnKind::Safe || !l.img.syms.contains_key(&fr.name) {
                continue;
            }
            let (err, any) = exercise(&mut d, &l, &fr.name, s, 300, &mut rng);
            let stem = file.file_stem().unwrap().to_string_lossy();
            println!(
                "{stem}:{} [{}] {}",
                fr.name,
                e.rule.as_str(),
                match (err, any) {
                    (Some(m), _) => format!("FOUND {m}"),
                    (None, true) => "no fault".into(),
                    (None, false) => "no sample".into(),
                }
            );
        }
    }
}

/// The tester has teeth: on rejected functions whose code really breaks the signature, it
/// finds the fault (so a checker that wrongly accepted them would be caught). One or more per
/// kind of failure: a load or store outside a capability, a store through a read-only one,
/// the stack, static data, a 32-bit index, pairs, a callee-saved register or sp not restored,
/// a wrong result, a loop that does not end, an instruction outside the profile, and a real
/// bug of C code (gk reads before p). The list comes from `a64_rejected_functions_survey`.
/// (neg_computed_jump is not in it: `br` is a step of `A64.Step`, and with the image's jump
/// table the run is fine; the checker rejects it because it cannot follow it.)
#[test]
fn a64_tester_finds_the_known_holes() {
    let Some(bin) = driver_bin() else {
        oracle::skipped("see the module comment");
        return;
    };
    let cases = [
        ("a64", "neg_bsum_short", "bsum"),
        ("a64", "neg_copy_short", "copy"),
        ("a64", "neg_fill_ro", "fill"),
        ("a64", "neg_o0_get2_stack", "get2"),
        ("a64", "neg_static_tab_bound", "get"),
        ("a64", "neg_static_rw_nocap", "getc2"),
        ("a64", "neg_clamp_idx_x64", "clamp_idx"),
        ("a64", "neg_set_hi", "set"),
        ("a64", "neg_pair_short", "sumpairs"),
        ("a64", "neg_pair_short", "swapw"),
        ("a64", "neg_gk_before", "gk"),
        ("a64", "neg_sum_x19", "sum"),
        ("a64", "neg_sum_sp", "sum"),
        ("a64", "neg_mix_swap", "mix"),
        ("a64", "neg_tail_frame", "put1"),
        ("a64", "neg_bump_wrong", "bump"),
        ("a64", "neg_cset_swap", "nz"),
        ("a64", "neg_spin_total", "spin"),
        ("a64", "neg_sum_simd", "sum"),
        ("a64", "neg_o0_isum_short", "isum"),
        ("musl-a64", "strlen", "strlen"),
    ];
    let tmp = tempfile::tempdir().unwrap();
    let mut d = Driver::start(&bin);
    let mut rng = Rng(0x9e37_79b9_7f4a_7c15);
    let mut missed = Vec::new();
    for (sub, stem, name) in cases {
        let dir = root().join("tests/typed/corpus").join(sub);
        let l = load(&dir, &dir.join(format!("{stem}.s")), tmp.path(), false).unwrap();
        send_code(&mut d, &l.img);
        let fr = l.rep.funcs.iter().find(|f| f.name == name).unwrap();
        assert!(fr.error.is_some(), "{stem}:{name} is accepted");
        let (err, _) = exercise(&mut d, &l, name, fr.sig.as_ref().unwrap(), 2000, &mut rng);
        if err.is_none() {
            missed.push(format!("{stem}:{name}"));
        }
    }
    assert!(
        missed.is_empty(),
        "the tester found no fault in: {missed:?}"
    );
}

/// A rule that is too generous, simulated on the accepted functions: each mutation is what
/// the checker would have accepted with one rule made wrong in one direction, and the tester
/// must find a fault in some of the functions it applies to.
///  - `short`: every capability one byte shorter (a bounds rule one byte too wide);
///  - `ro`: `rw` capabilities read-only (a store rule that ignores the mode);
///  - `stack`: 16 bytes less stack (a frame rule off by one slot);
///  - `out`: an `out` value or exit constraint off by one (a value rule off by one).
#[test]
fn a64_tester_catches_broken_rules() {
    let Some(bin) = driver_bin() else {
        oracle::skipped("see the module comment");
        return;
    };
    type Mutation = fn(&Sig) -> Option<Sig>;
    fn short(s: &Sig) -> Option<Sig> {
        let mut t = s.clone();
        let mut any = false;
        let fixed = pinned(s);
        for c in t.borrow.iter_mut().chain(t.take.iter_mut()) {
            if let CapKind::Bytes { base, len, .. } = &mut c.kind
                && len.as_const() != Some(0)
                // a data symbol's capability is the image's, not the signature's to shrink
                && base.as_var().is_none_or(|b| !fixed.contains_key(&b))
            {
                *len = len.add_const(-1)?;
                any = true;
            }
        }
        any.then_some(t)
    }
    fn ro(s: &Sig) -> Option<Sig> {
        let mut t = s.clone();
        let mut any = false;
        for c in t.borrow.iter_mut().chain(t.take.iter_mut()) {
            if let CapKind::Bytes { mode, .. } = &mut c.kind
                && *mode == Mode::Rw
            {
                *mode = Mode::Ro;
                any = true;
            }
        }
        any.then_some(t)
    }
    fn stack(s: &Sig) -> Option<Sig> {
        let mut t = s.clone();
        (t.stack >= 16).then(|| {
            t.stack -= 16;
            t
        })
    }
    fn out(s: &Sig) -> Option<Sig> {
        let mut t = s.clone();
        for (_, e) in t.outs.iter_mut() {
            if e.as_var().is_none_or(|v| !s.out_vars.contains(&v)) {
                *e = e.add_const(1)?;
                return Some(t);
            }
        }
        // a bare out variable: shift it in the exit constraint
        let (_, e) = t.outs.first()?;
        let v = e.as_var()?;
        if t.post.is_empty() {
            return None;
        }
        let shifted = Lin::var(v).add_const(-1)?;
        let sub = |l: &Lin| -> Option<Lin> {
            let c = *l.terms.get(&v)?;
            let mut r = l.clone();
            r.terms.remove(&v);
            r.add(&shifted.scale(c)?)
        };
        fn map_f(f: &Formula, g: &dyn Fn(&Lin) -> Option<Lin>) -> Formula {
            match f {
                Formula::Ge(e) => Formula::Ge(g(e).unwrap_or_else(|| e.clone())),
                Formula::Eq(e) => Formula::Eq(g(e).unwrap_or_else(|| e.clone())),
                Formula::Dvd(c, e) => Formula::Dvd(*c, g(e).unwrap_or_else(|| e.clone())),
                Formula::And(h) => Formula::And(h.iter().map(|x| map_f(x, g)).collect()),
                Formula::Or(h) => Formula::Or(h.iter().map(|x| map_f(x, g)).collect()),
                Formula::Not(h) => Formula::Not(Box::new(map_f(h, g))),
                x => x.clone(),
            }
        }
        let post: Vec<Formula> = t.post.iter().map(|f| map_f(f, &sub)).collect();
        if post == t.post {
            return None;
        }
        t.post = post;
        Some(t)
    }
    let muts: [(&str, Mutation); 4] =
        [("short", short), ("ro", ro), ("stack", stack), ("out", out)];
    let tmp = tempfile::tempdir().unwrap();
    let mut d = Driver::start(&bin);
    let mut rng = Rng(0x1234_5678_9abc_def1);
    let mut tally: BTreeMap<&str, (usize, Vec<String>)> = BTreeMap::new();
    for (dir, file) in corpus_files() {
        let Ok(l) = load(&dir, &file, tmp.path(), false) else {
            continue;
        };
        send_code(&mut d, &l.img);
        for fr in &l.rep.funcs {
            if fr.error.is_some() || fr.kind != FnKind::Safe {
                continue;
            }
            for (m, f) in &muts {
                let Some(s) = f(fr.sig.as_ref().unwrap()) else {
                    continue;
                };
                let (err, _) = exercise(&mut d, &l, &fr.name, &s, 300, &mut rng);
                let e = tally.entry(m).or_default();
                e.0 += 1;
                if err.is_some() {
                    e.1.push(fr.name.clone());
                }
            }
        }
    }
    for (m, (n, caught)) in &tally {
        eprintln!(
            "mutation {m}: caught in {} of {n}: {}",
            caught.len(),
            caught.join(" ")
        );
    }
    for (m, _) in &muts {
        let (n, caught) = &tally[m];
        assert!(
            !caught.is_empty() && 2 * caught.len() >= *n,
            "mutation {m}: caught in only {} of {n}",
            caught.len()
        );
    }
}

/// Declarations against bodies: a caller's `extern` signature is what its proof assumes of
/// the callee (`Lib.Ok`). Where the corpus has the callee's code (another file of the same
/// directory), the caller is run with that code linked in, so a declaration the code does not
/// meet shows as a fault inside the callee. Not a checker bug: a wrong assumption of a corpus
/// file. The known ones are listed; a new one fails the test.
#[test]
fn a64_extern_bodies_meet_their_declarations() {
    let Some(bin) = driver_bin() else {
        oracle::skipped("see the module comment");
        return;
    };
    // declarations the linked code is known not to meet (none since the musl-a64 strncpy fix)
    const KNOWN: [&str; 0] = [];
    let tmp = tempfile::tempdir().unwrap();
    let mut d = Driver::start(&bin);
    let mut rng = Rng(0x0bad_cafe_f00d_1234);
    let mut found = Vec::new();
    let mut ran = Vec::new();
    for (dir, file) in corpus_files() {
        let Ok(l) = load(&dir, &file, tmp.path(), true) else {
            continue;
        };
        // only files where some extern got its body
        let externs: Vec<&String> = l
            .prog
            .sigs
            .iter()
            .filter(|(s, _)| s.kind != FnKind::Safe)
            .map(|(s, _)| &s.name)
            .filter(|n| {
                !l.prog.funcs.iter().any(|f| &f.name == *n)
                    && l.img.syms.contains_key(*n)
                    && !l.img.stubs.values().any(|x| x == *n)
            })
            .collect();
        if externs.is_empty() {
            continue;
        }
        send_code(&mut d, &l.img);
        let stem = file.file_stem().unwrap().to_string_lossy().to_string();
        for fr in &l.rep.funcs {
            if fr.error.is_some() || fr.kind != FnKind::Safe {
                continue;
            }
            let (err, _) = exercise(
                &mut d,
                &l,
                &fr.name,
                fr.sig.as_ref().unwrap(),
                runs(),
                &mut rng,
            );
            let key = format!("{stem}:{}", fr.name);
            ran.push(format!(
                "{key} (with {})",
                externs
                    .iter()
                    .map(|s| s.as_str())
                    .collect::<Vec<_>>()
                    .join(", ")
            ));
            if let Some(e) = err {
                eprintln!("{key}: {e}");
                found.push(key);
            }
        }
    }
    eprintln!("ran with linked bodies: {}", ran.join("; "));
    let unexpected: Vec<_> = found
        .iter()
        .filter(|k| !KNOWN.contains(&k.as_str()))
        .collect();
    assert!(
        unexpected.is_empty(),
        "declarations the linked code does not meet: {unexpected:?}"
    );
    let gone: Vec<_> = KNOWN
        .iter()
        .filter(|k| !found.iter().any(|f| f == *k))
        .collect();
    assert!(
        gone.is_empty(),
        "known mismatches no longer found (update KNOWN and the log): {gone:?}"
    );
}
