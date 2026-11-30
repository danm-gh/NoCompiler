//! Proposing relational certificates from sample runs.
//!
//! Both functions run from the same random entry states (`emu`); the runs whose results differ
//! are taken to be outside the precondition and dropped. At each candidate pair of cut points
//! (loop heads first, at the ratios 1:1, 2:1, 1:2) the states of the two runs at their k-th
//! visits are paired. Each register is then written as an affine combination, modulo 2^64, of
//! the entry registers and of the cut's variables (`linalg`); a register that is none becomes a
//! variable, the counters first. Candidate facts are the comparisons true in every sample. The
//! result is the text notation of `lean/scripts/relcert.py`; the Lean checker decides (after
//! dropping the facts that are not inductive).

use crate::emu::{Code, Mark, Mem, State, Stop};
use std::collections::HashMap;
use crate::linalg::solve;
use nocompiler_rv::isa::Instr;

pub const ABI: [&str; 32] = [
    "zero", "ra", "sp", "gp", "tp", "t0", "t1", "t2", "s0", "s1", "a0", "a1", "a2", "a3", "a4",
    "a5", "a6", "a7", "s2", "s3", "s4", "s5", "s6", "s7", "s8", "s9", "s10", "s11", "t3", "t4",
    "t5", "t6",
];

pub struct Opts {
    pub outs: Vec<usize>,
    pub zone: u64,
    /// Propose a zone (the stack bytes the functions use) when none is given.
    pub zone_auto: bool,
    pub runs: usize,
    pub seed: u64,
}

/// A tiny deterministic generator (xorshift64*).
pub struct Rng(u64);
impl Rng {
    pub fn next(&mut self) -> u64 {
        self.0 ^= self.0 >> 12;
        self.0 ^= self.0 << 25;
        self.0 ^= self.0 >> 27;
        self.0.wrapping_mul(0x2545F4914F6CDD1D)
    }
    /// A number below `n` from the high bits (the low bits of xorshift* are weak).
    pub fn below(&mut self, n: u64) -> u64 {
        ((self.next() >> 32) * n) >> 32
    }
}

/// Targets of backward branches and jumps inside the function (loop heads), and the block
/// leaders of each loop body after its head.
pub fn loops(code: &Code) -> Vec<Vec<u64>> {
    let mut targets = Vec::new();
    let mut leaders = Vec::new();
    let mut pc = code.lo;
    while pc < code.hi {
        let t = match code.instr(pc) {
            Some(Instr::Branch(_, _, _, imm)) | Some(Instr::Jal(_, imm)) => {
                Some(pc.wrapping_add(imm.signed() as u64))
            }
            _ => None,
        };
        if let Some(t) = t {
            leaders.push(t);
            leaders.push(pc + 4);
            if t <= pc && code.contains(t) {
                targets.push((t, pc));
            }
        }
        pc += 4;
    }
    let mut heads: Vec<u64> = targets.iter().map(|x| x.0).collect();
    heads.sort();
    heads.dedup();
    heads
        .iter()
        .map(|&h| {
            let last = targets.iter().filter(|x| x.0 == h).map(|x| x.1).max().unwrap_or(h);
            let mut ls: Vec<u64> =
                leaders.iter().copied().filter(|&l| h < l && l <= last && code.contains(l)).collect();
            ls.sort();
            ls.dedup();
            let mut v = vec![h];
            v.extend(ls);
            v
        })
        .collect()
}

/// One accepted run: the entry registers and the states at the marked points of each side.
pub struct Run {
    pub entry: [u64; 32],
    pub left: Vec<Mark>,
    pub right: Vec<Mark>,
}

fn entry_state(rng: &mut Rng) -> [u64; 32] {
    let mut regs = [0u64; 32];
    for r in regs.iter_mut().skip(1) {
        *r = rng.next();
    }
    regs[1] = 0x4000_0000 + 4 * rng.below(1 << 20); // a return address (never code)
    regs[2] = 0x7fff_f000_0000 - 16 * rng.below(64);
    for reg in regs.iter_mut().take(18).skip(10) {
        *reg = match rng.below(4) {
            0 | 1 => rng.below(13),                            // a small count
            2 => 0x1000_0000 + rng.below(1 << 32) * 4096,      // a buffer
            _ => rng.below(200),
        };
    }
    regs
}

/// The two runs from the same entry state, if both return with the same observation.
/// A sample run whose observations differ: the entry registers and both results.
pub struct Differ {
    pub entry: [u64; 32],
    pub left: Vec<u64>,
    pub right: Vec<u64>,
    pub what: String,
}

pub fn runs(l: &Code, el: u64, r: &Code, er: u64, marks_l: &[u64], marks_r: &[u64], o: &Opts)
    -> (Vec<Run>, Option<Differ>) {
    let mut rng = Rng(o.seed | 1);
    let mut out = Vec::new();
    let mut differ: Option<Differ> = None;
    for _ in 0..o.runs * 8 {
        if out.len() >= o.runs {
            break;
        }
        let regs = entry_state(&mut rng);
        // the return address must not be code of either function
        if l.contains(regs[1]) || r.contains(regs[1]) {
            continue;
        }
        let seed = rng.next();
        let mut sl = State { pc: el, regs, mem: Mem::new(seed) };
        let mut sr = State { pc: er, regs, mem: Mem::new(seed) };
        let ret = regs[1];
        let window = if o.zone > 0 { o.zone } else if o.zone_auto { 4096 } else { 0 };
        let (stl, vl) = sl.run(l, marks_l, 200_000, ret, regs[2], window);
        let (str_, vr) = sr.run(r, marks_r, 200_000, ret, regs[2], window);
        let dbg = std::env::var("REL_DEBUG").is_ok();
        if !matches!(stl, Stop::Returned) || !matches!(str_, Stop::Returned) {
            if dbg {
                eprintln!("run abandoned: left {} right {} (pc {:x} {:x})", matches!(stl, Stop::Returned),
                    matches!(str_, Stop::Returned), sl.pc, sr.pc);
            }
            continue;
        }
        if o.outs.iter().any(|&q| sl.regs[q] != sr.regs[q]) {
            if dbg {
                eprintln!("results differ");
            }
            if differ.is_none() {
                differ = Some(Differ {
                    entry: regs,
                    left: o.outs.iter().map(|&q| sl.regs[q]).collect(),
                    right: o.outs.iter().map(|&q| sr.regs[q]).collect(),
                    what: "results".into(),
                });
            }
            continue;
        }
        let sp = regs[2];
        let zone = if o.zone_auto && o.zone == 0 { 4096 } else { o.zone };
        let in_zone = |a: u64| sp.wrapping_sub(zone) <= a && a < sp;
        let same_mem = sl
            .mem
            .written
            .keys()
            .chain(sr.mem.written.keys())
            .all(|&a| in_zone(a) || sl.mem.byte(a) == sr.mem.byte(a));
        if !same_mem {
            if dbg {
                let bad: Vec<u64> = sl.mem.written.keys().chain(sr.mem.written.keys())
                    .filter(|&&a| !in_zone(a) && sl.mem.byte(a) != sr.mem.byte(a)).map(|a| sp.wrapping_sub(*a)).take(4).collect();
                eprintln!("memory differs (below sp by {bad:?})");
            }
            if differ.is_none() {
                differ = Some(Differ { entry: regs, left: vec![], right: vec![], what: "memory".into() });
            }
            continue;
        }
        out.push(Run { entry: regs, left: vl, right: vr });
    }
    (out, differ)
}

/// A paired sample at a cut: entry registers, left and right registers.
/// A paired sample at a cut: entry registers, left and right states, run, visit.
#[derive(Clone)]
pub struct Sample {
    pub e: [u64; 32],
    pub l: [u64; 32],
    pub r: [u64; 32],
    pub sl: HashMap<u64, u8>,
    pub sr: HashMap<u64, u8>,
    pub run: usize,
    pub visit: usize,
}

/// The samples of the cut (pl, pr) at ratio (kl, kr), if every run reaches it as often on both
/// sides.
pub fn pair(rs: &[Run], pl: u64, pr: u64, kl: usize, kr: usize) -> Option<Vec<Sample>> {
    let mut out = Vec::new();
    for (ri, run) in rs.iter().enumerate() {
        let vl: Vec<&Mark> = run.left.iter().filter(|x| x.pc == pl).collect();
        let vr: Vec<&Mark> = run.right.iter().filter(|x| x.pc == pr).collect();
        let (nl, nr) = (vl.len() / kl, vr.len() / kr);
        if nl != nr {
            return None;
        }
        for m in 0..nl {
            let (a, b) = (vl[(m + 1) * kl - 1], vr[(m + 1) * kr - 1]);
            out.push(Sample {
                e: run.entry,
                l: a.regs,
                r: b.regs,
                sl: a.stack.iter().copied().collect(),
                sr: b.stack.iter().copied().collect(),
                run: ri,
                visit: m,
            });
        }
    }
    (out.len() >= 3).then_some(out)
}

/// An affine term: constant and coefficients of the features (entry registers, variables).
#[derive(Clone, Debug)]
pub struct Affine(pub Vec<(String, u64)>, pub u64);

fn coef(c: u64) -> String {
    let s = c as i64;
    if s.unsigned_abs() < 1 << 32 { s.to_string() } else { format!("0x{c:x}") }
}

impl Affine {
    pub fn text(&self) -> String {
        let mut parts: Vec<String> = Vec::new();
        for (name, c) in &self.0 {
            let s = *c as i64;
            let t = match s {
                1 => name.clone(),
                -1 => format!("-{name}"),
                _ => format!("{}*{name}", coef(*c)),
            };
            parts.push(t);
        }
        if self.1 != 0 || parts.is_empty() {
            parts.push(coef(self.1));
        }
        let mut s = parts.remove(0);
        for p in parts {
            if let Some(q) = p.strip_prefix('-') {
                s += &format!(" - {q}");
            } else {
                s += &format!(" + {p}");
            }
        }
        s
    }
}

/// Features: the constant, the entry registers (except x0), then the variables.
struct Feats {
    names: Vec<String>,
    cols: Vec<Vec<u64>>, // per feature, its value in each sample
}

impl Feats {
    fn express(&self, y: &[u64]) -> Option<Affine> {
        let rows: Vec<Vec<u64>> =
            (0..y.len()).map(|i| self.cols.iter().map(|c| c[i]).collect()).collect();
        let x = solve(&rows, y)?;
        let mut terms = Vec::new();
        let mut k = 0;
        for (j, c) in x.iter().enumerate() {
            if *c == 0 {
                continue;
            }
            if j == 0 {
                k = *c;
            } else {
                terms.push((self.names[j].clone(), *c));
            }
        }
        Some(Affine(terms, k))
    }
}

/// The invariant of one cut from its samples.
pub struct CutInv {
    pub pl: u64,
    pub pr: u64,
    pub kl: usize,
    pub kr: usize,
    pub vars: Vec<String>,
    pub regs_l: Vec<(usize, Affine)>,
    pub regs_r: Vec<(usize, Affine)>,
    /// Stack slots: distance below the entry sp, width, value.
    pub slots_l: Vec<(u64, u64, Affine)>,
    pub slots_r: Vec<(u64, u64, Affine)>,
    /// The right side provides the common memory (the left one keeps slots, it none).
    pub base_r: bool,
    pub facts: Vec<String>,
}

/// The stack slots every sample has written: (distance below sp, width), aligned 8-, 4- or
/// 1-byte pieces, and their values.
fn slots_of(ms: &[&HashMap<u64, u8>]) -> Vec<(u64, u64, Vec<u64>)> {
    let Some(first) = ms.first() else { return vec![] };
    let mut common: Vec<u64> = first.keys().copied().filter(|d| ms.iter().all(|m| m.contains_key(d))).collect();
    common.sort();
    let has = |d: u64| common.binary_search(&d).is_ok();
    let mut out = Vec::new();
    let mut taken = std::collections::HashSet::new();
    // a byte at distance d is at address sp − d; a w-byte slot at address sp − d covers d, d−1, ..
    for w in [8u64, 4, 1] {
        for &d in &common {
            if taken.contains(&d) || d < w || (d % w) != 0 {
                continue;
            }
            if (0..w).all(|i| has(d - i) && !taken.contains(&(d - i))) {
                for i in 0..w {
                    taken.insert(d - i);
                }
                let vals = ms
                    .iter()
                    .map(|m| (0..w).fold(0u64, |acc, i| acc | (m[&(d - i)] as u64) << (8 * i)))
                    .collect();
                out.push((d, w, vals));
            }
        }
    }
    out.sort_by_key(|x| x.0);
    out
}

fn stride_rank(ss: &[Sample], col: &dyn Fn(&Sample) -> u64) -> u32 {
    // the 2-adic valuation of the per-visit change (counters, with an odd step, first)
    let mut best = 64;
    for w in ss.windows(2) {
        if w[0].run == w[1].run && w[1].visit == w[0].visit + 1 {
            let d = col(&w[1]).wrapping_sub(col(&w[0]));
            if d != 0 {
                best = best.min(d.trailing_zeros());
            }
        }
    }
    best
}

pub fn invariant(ss: &[Sample], pl: u64, pr: u64, kl: usize, kr: usize, prefix: &str) -> CutInv {
    let mut f = Feats { names: vec!["1".into()], cols: vec![vec![1; ss.len()]] };
    for r in 1..32 {
        f.names.push(ABI[r].into());
        f.cols.push(ss.iter().map(|s| s.e[r]).collect());
    }
    let mut vars = Vec::new();
    let mut regs_l = Vec::new();
    let mut order: Vec<usize> = (1..32).collect();
    order.sort_by_key(|&r| stride_rank(ss, &|s: &Sample| s.l[r]));
    let mut var_vals: Vec<(String, Vec<u64>)> = Vec::new();
    for &r in &order {
        let y: Vec<u64> = ss.iter().map(|s| s.l[r]).collect();
        match f.express(&y) {
            Some(a) => regs_l.push((r, a)),
            None => {
                let v = format!("{prefix}{}", vars.len() + 1);
                f.names.push(v.clone());
                f.cols.push(y.clone());
                var_vals.push((v.clone(), y));
                regs_l.push((r, Affine(vec![(v.clone(), 1)], 0)));
                vars.push(v);
            }
        }
    }
    // left slots, like registers
    let msl: Vec<&HashMap<u64, u8>> = ss.iter().map(|s| &s.sl).collect();
    let msr: Vec<&HashMap<u64, u8>> = ss.iter().map(|s| &s.sr).collect();
    let mut slots_l = Vec::new();
    for (d, w, y) in slots_of(&msl) {
        match f.express(&y) {
            Some(a) => slots_l.push((d, w, a)),
            None => {
                let v = format!("{prefix}{}", vars.len() + 1);
                f.names.push(v.clone());
                f.cols.push(y.clone());
                var_vals.push((v.clone(), y));
                slots_l.push((d, w, Affine(vec![(v.clone(), 1)], 0)));
                vars.push(v);
            }
        }
    }
    let mut regs_r = Vec::new();
    for r in 1..32 {
        let y: Vec<u64> = ss.iter().map(|s| s.r[r]).collect();
        match f.express(&y) {
            Some(a) => regs_r.push((r, a)),
            None => {
                let v = format!("{prefix}{}", vars.len() + 1);
                f.names.push(v.clone());
                f.cols.push(y.clone());
                var_vals.push((v.clone(), y));
                regs_r.push((r, Affine(vec![(v.clone(), 1)], 0)));
                vars.push(v);
            }
        }
    }
    let mut slots_r = Vec::new();
    for (d, w, y) in slots_of(&msr) {
        match f.express(&y) {
            Some(a) => slots_r.push((d, w, a)),
            None => {
                let v = format!("{prefix}{}", vars.len() + 1);
                f.names.push(v.clone());
                f.cols.push(y.clone());
                var_vals.push((v.clone(), y));
                slots_r.push((d, w, Affine(vec![(v.clone(), 1)], 0)));
                vars.push(v);
            }
        }
    }
    let base_r = slots_r.is_empty() && !slots_l.is_empty();
    regs_l.sort_by_key(|x| x.0);
    // candidate facts: comparisons of the variables with each other and the argument registers,
    // kept when true in every sample
    let mut facts = Vec::new();
    let args: Vec<(String, Vec<u64>)> =
        (10..18).map(|r| (ABI[r].to_string(), ss.iter().map(|s| s.e[r]).collect())).collect();
    for (v, xs) in &var_vals {
        if xs.iter().all(|&x| x != 0) {
            facts.push(format!("{v} != 0"));
        }
        for (a, ys) in args.iter().chain(var_vals.iter()) {
            if a == v {
                continue;
            }
            if xs.iter().zip(ys).all(|(x, y)| x <= y) {
                facts.push(format!("{v} <=u {a}"));
            }
            if xs.iter().zip(ys).all(|(x, y)| x < y) {
                facts.push(format!("{v} <u {a}"));
            }
        }
    }
    CutInv { pl, pr, kl, kr, vars, regs_l, regs_r, slots_l, slots_r, base_r, facts }
}

impl CutInv {
    pub fn text(&self) -> String {
        let mut s = format!("cut L 0x{:x} R 0x{:x}\n", self.pl, self.pr);
        if (self.kl, self.kr) != (1, 1) {
            s += &format!("  k {} {}\n", self.kl, self.kr);
        }
        if !self.vars.is_empty() {
            s += &format!("  vars {}\n", self.vars.join(" "));
        }
        for (side, regs) in [("L", &self.regs_l), ("R", &self.regs_r)] {
            for (r, a) in regs.iter() {
                let same = a.1 == 0 && a.0.len() == 1 && a.0[0].0 == ABI[*r] && a.0[0].1 == 1;
                if !same {
                    s += &format!("  {side} {} = {}\n", ABI[*r], a.text());
                }
            }
        }
        for (side, slots) in [("L", &self.slots_l), ("R", &self.slots_r)] {
            for (d, w, a) in slots.iter() {
                s += &format!("  slot {side} sp - {d} {w} = {}\n", a.text());
            }
        }
        if self.base_r {
            s += "  flags baseR\n";
        }
        for f in &self.facts {
            s += &format!("  fact {f}\n");
        }
        s
    }
}

/// Candidate certificates, best first.
pub fn infer(l: &Code, el: u64, r: &Code, er: u64, o: &Opts) -> (Vec<String>, Option<String>) {
    let ll = loops(l);
    let lr = loops(r);
    let head = format!(
        "outs {}\nzone {}\n",
        o.outs.iter().map(|&q| ABI[q]).collect::<Vec<_>>().join(" "),
        o.zone
    );
    if ll.is_empty() && lr.is_empty() {
        return (vec![head], None);
    }
    if ll.len() != lr.len() {
        if std::env::var("REL_DEBUG").is_ok() {
            eprintln!("loops differ: {ll:x?} {lr:x?}");
        }
        return (vec![], None);
    }
    let marks_l: Vec<u64> = ll.iter().flatten().copied().collect();
    let marks_r: Vec<u64> = lr.iter().flatten().copied().collect();
    let (rs, differ) = runs(l, el, r, er, &marks_l, &marks_r, o);
    // a run where the functions disagree: report it (a counterexample, unless the input breaks
    // a precondition the sampling does not know)
    let note = differ.map(|d| {
        let args: Vec<String> = (10..18).map(|q| format!("{}={:#x}", ABI[q], d.entry[q])).collect();
        if d.what == "results" {
            format!("# differs on {}: left {:x?} right {:x?}\n", args.join(" "), d.left, d.right)
        } else {
            format!("# differs on {}: memory\n", args.join(" "))
        }
    });
    if std::env::var("REL_DEBUG").is_ok() {
        eprintln!("loops {ll:x?} {lr:x?}; {} runs", rs.len());
    }
    if rs.is_empty() {
        return (vec![], note);
    }
    let head = if o.zone == 0 && o.zone_auto {
        let deep = rs
            .iter()
            .flat_map(|r| r.left.iter().chain(&r.right))
            .flat_map(|m| m.stack.iter().map(|x| x.0))
            .max()
            .unwrap_or(0);
        let z = deep.div_ceil(16) * 16;
        head.replace("zone 0\n", &format!("zone {z}\n"))
    } else {
        head
    };
    let mut out = Vec::new();
    // one cut per loop pair; choices: the heads first, then other points of the bodies
    for (kl, kr) in [(1, 1), (2, 1), (1, 2)] {
        let mut choices: Vec<Vec<(u64, u64)>> = vec![ll.iter().zip(&lr).map(|(a, b)| (a[0], b[0])).collect()];
        for (i, (a, b)) in ll.iter().zip(&lr).enumerate() {
            for &x in a {
                for &y in b {
                    if (x, y) != (a[0], b[0]) {
                        let mut c = choices[0].clone();
                        c[i] = (x, y);
                        choices.push(c);
                    }
                }
            }
        }
        for choice in choices {
            let mut text = head.clone();
            let mut ok = true;
            for (i, &(pl, pr)) in choice.iter().enumerate() {
                match pair(&rs, pl, pr, kl, kr) {
                    Some(ss) => {
                        let prefix = if choice.len() > 1 { format!("v{}_", i + 1) } else { "v".into() };
                        text += "\n";
                        text += &invariant(&ss, pl, pr, kl, kr, &prefix).text();
                    }
                    None => {
                        ok = false;
                        break;
                    }
                }
            }
            if ok {
                out.push(text);
            }
            if out.len() >= 6 {
                return (out, note);
            }
        }
    }
    (out, note)
}
