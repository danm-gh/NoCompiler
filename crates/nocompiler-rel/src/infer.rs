//! Proposing relational certificates from sample runs.
//!
//! Both functions run from the same random entry states (`emu`); the runs whose results differ
//! are taken to be outside the precondition and dropped. At each candidate pair of cut points
//! (loop heads first, at the ratios 1:1, 2:1, 1:2) the states of the two runs at their k-th
//! visits are paired. Each register is then written as an affine combination, modulo 2^64, of
//! the entry registers and of the cut's variables (`linalg`); a register that is none becomes a
//! variable, the counters first. Candidate facts are the comparisons true in every sample. The
//! result is the text notation of `src/relcert.rs`; the Lean checker decides (after
//! dropping the facts that are not inductive).

use crate::emu::{Code, Mark, Mem, State, Stop};
use crate::linalg::solve;
use nocompiler_rv::isa::Instr;
use std::collections::HashMap;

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
    /// Entry facts about the buffers the sample runs touched (`a0 <u a0 + L`, disjointness),
    /// with the lengths seen in the samples. They become the certificate's precondition, so a
    /// typed pair, whose precondition must follow from the signatures (`sigPreOk2`), turns them
    /// off (`--no-buffer-facts`) and takes the signatures' own bounds instead.
    pub buffer_facts: bool,
}

/// A tiny deterministic generator (xorshift64*).
pub struct Rng(pub(crate) u64);
impl Rng {
    #[allow(clippy::should_implement_trait)] // not an iterator: it never ends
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

/// Targets of backward branches and jumps inside the function that close a cycle (loop heads),
/// and the block leaders of each loop body after its head.
pub fn loops(code: &Code) -> Vec<Vec<u64>> {
    let target = |pc: u64| match code.instr(pc) {
        Some(Instr::Branch(_, _, _, imm)) | Some(Instr::Jal(_, imm)) => {
            Some(pc.wrapping_add(imm.signed() as u64))
        }
        _ => None,
    };
    // a plain jump and a return do not fall through; a call returns to the next instruction
    let falls = |pc: u64| match code.instr(pc) {
        Some(Instr::Jal(rd, _)) | Some(Instr::Jalr(rd, _, _)) => rd.0 != 0,
        _ => true,
    };
    // a branch compares registers: the latch itself is a cut point
    let latch = |pc: u64| pc;
    // the function's loops, then those of the functions it calls (run as part of it)
    let mut out = loop_points(code.lo, code.hi, target, falls, latch);
    for &(a, n) in &code.extra {
        out.extend(loop_points(a, a + n, target, falls, latch));
    }
    out
}

/// Loop heads (targets of backward edges that close a cycle: an acyclic backward branch is not a
/// loop) and the block leaders of each loop body after its head, then its latches, for 4-byte
/// instructions in `[lo, hi)`. `falls pc`: the instruction at `pc` can continue at `pc + 4`;
/// `latch pc`: the point that stands for the back edge at `pc` (a branch on flags: the
/// instruction before it, as the flags are not part of a cut's invariant).
pub(crate) fn loop_points(
    lo: u64,
    hi: u64,
    target: impl Fn(u64) -> Option<u64>,
    falls: impl Fn(u64) -> bool,
    latch: impl Fn(u64) -> u64,
) -> Vec<Vec<u64>> {
    let pcs: Vec<u64> = (lo..hi).step_by(4).collect();
    loop_points_at(&pcs, |p| p + 4, target, falls, latch)
}

/// `loop_points` over the instruction addresses `pcs` (sorted), `next pc` the address after
/// the instruction at `pc` (mixed-width encodings).
pub(crate) fn loop_points_at(
    pcs: &[u64],
    next: impl Fn(u64) -> u64,
    target: impl Fn(u64) -> Option<u64>,
    falls: impl Fn(u64) -> bool,
    latch: impl Fn(u64) -> u64,
) -> Vec<Vec<u64>> {
    let contains = |p: u64| pcs.binary_search(&p).is_ok();
    // `to` is reachable from `from` among `pcs` by fall-through and branch edges
    let reaches = |from: u64, to: u64| {
        let mut seen = std::collections::HashSet::new();
        let mut todo = vec![from];
        while let Some(p) = todo.pop() {
            if p == to {
                return true;
            }
            if !contains(p) || !seen.insert(p) {
                continue;
            }
            if falls(p) {
                todo.push(next(p));
            }
            if let Some(t) = target(p) {
                todo.push(t);
            }
        }
        false
    };
    let mut targets = Vec::new();
    let mut leaders = Vec::new();
    for &pc in pcs {
        if let Some(t) = target(pc) {
            leaders.push(t);
            leaders.push(next(pc));
            if t <= pc && contains(t) && reaches(t, pc) {
                targets.push((t, pc));
            }
        }
    }
    let mut heads: Vec<u64> = targets.iter().map(|x| x.0).collect();
    heads.sort();
    heads.dedup();
    heads
        .iter()
        .map(|&h| {
            let last = targets
                .iter()
                .filter(|x| x.0 == h)
                .map(|x| x.1)
                .max()
                .unwrap_or(h);
            let mut ls: Vec<u64> = leaders
                .iter()
                .copied()
                .filter(|&l| h < l && l <= last && contains(l))
                .collect();
            ls.sort();
            ls.dedup();
            let mut v = vec![h];
            v.extend(ls);
            // the latches (sources of the back edges): the end of an iteration, where an unrolled
            // loop and its original have done the same work (k:1 alignment)
            let mut latches: Vec<u64> = targets
                .iter()
                .filter(|x| x.0 == h)
                .map(|x| latch(x.1))
                .filter(|p| !v.contains(p) && h <= *p)
                .collect();
            latches.sort();
            latches.dedup();
            v.extend(latches);
            v
        })
        .collect()
}

/// One accepted run: the entry registers and the states at the marked points of each side.
pub struct Run {
    pub entry: [u64; 32],
    /// The accesses of both sides.
    pub log: Vec<(u64, u64, bool)>,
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
            0 | 1 => rng.below(13),                       // a small count
            2 => 0x1000_0000 + rng.below(1 << 32) * 4096, // a buffer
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

pub fn runs(
    l: &Code,
    el: u64,
    r: &Code,
    er: u64,
    marks_l: &[u64],
    marks_r: &[u64],
    o: &Opts,
) -> (Vec<Run>, Option<Differ>) {
    // the entry states, drawn in order (the result does not depend on the threads)
    let mut rng = Rng(o.seed | 1);
    let inputs: Vec<([u64; 32], u64)> = (0..o.runs * 8)
        .map(|_| {
            let regs = entry_state(&mut rng);
            (regs, rng.next())
        })
        .filter(|(regs, _)| !l.contains(regs[1]) && !r.contains(regs[1]))
        .collect();
    let threads = std::thread::available_parallelism()
        .map_or(4, |n| n.get())
        .min(16);
    let chunk = inputs.len().div_ceil(threads).max(1);
    let results: Vec<Result<Run, Option<Box<Differ>>>> = std::thread::scope(|sc| {
        let hs: Vec<_> = inputs
            .chunks(chunk)
            .map(|part| {
                sc.spawn(move || {
                    part.iter()
                        .map(|&(regs, seed)| one_run(l, el, r, er, marks_l, marks_r, o, regs, seed))
                        .collect::<Vec<_>>()
                })
            })
            .collect();
        hs.into_iter().flat_map(|h| h.join().unwrap()).collect()
    });
    let mut out = Vec::new();
    let mut differ = None;
    for res in results {
        match res {
            Ok(run) => {
                if out.len() < o.runs {
                    out.push(run)
                }
            }
            Err(Some(d)) => {
                if differ.is_none() {
                    differ = Some(*d)
                }
            }
            Err(None) => {}
        }
    }
    (out, differ)
}

/// One run of both functions from the same entry state: the run, or why it is not kept (a
/// differing observation, or none when a side does not return).
#[allow(clippy::too_many_arguments)]
fn one_run(
    l: &Code,
    el: u64,
    r: &Code,
    er: u64,
    marks_l: &[u64],
    marks_r: &[u64],
    o: &Opts,
    regs: [u64; 32],
    seed: u64,
) -> Result<Run, Option<Box<Differ>>> {
    let mut sl = State {
        pc: el,
        regs,
        mem: Mem::new(seed),
    };
    let mut sr = State {
        pc: er,
        regs,
        mem: Mem::new(seed),
    };
    let ret = regs[1];
    let window = if o.zone > 0 {
        o.zone
    } else if o.zone_auto {
        4096
    } else {
        0
    };
    let (stl, vl) = sl.run(l, marks_l, 200_000, ret, regs[2], window);
    let (str_, vr) = sr.run(r, marks_r, 200_000, ret, regs[2], window);
    if !matches!(stl, Stop::Returned) || !matches!(str_, Stop::Returned) {
        return Err(None);
    }
    if o.outs.iter().any(|&q| sl.regs[q] != sr.regs[q]) {
        return Err(Some(Box::new(Differ {
            entry: regs,
            left: o.outs.iter().map(|&q| sl.regs[q]).collect(),
            right: o.outs.iter().map(|&q| sr.regs[q]).collect(),
            what: "results".into(),
        })));
    }
    let sp = regs[2];
    let zone = if o.zone_auto && o.zone == 0 {
        4096
    } else {
        o.zone
    };
    let in_zone = |a: u64| sp.wrapping_sub(zone) <= a && a < sp;
    let same_mem = sl
        .mem
        .written
        .keys()
        .chain(sr.mem.written.keys())
        .all(|&a| in_zone(a) || sl.mem.byte(a) == sr.mem.byte(a));
    if !same_mem {
        return Err(Some(Box::new(Differ {
            entry: regs,
            left: vec![],
            right: vec![],
            what: "memory".into(),
        })));
    }
    let mut log = std::mem::take(&mut sl.mem.log);
    log.extend(std::mem::take(&mut sr.mem.log));
    Ok(Run {
        entry: regs,
        log,
        left: vl,
        right: vr,
    })
}

/// The buffers the arguments point to, from the accesses of every run: for each argument
/// register, the extent accessed from it (accesses at most 64 KiB above it, outside the stack)
/// and whether it is written.
pub fn buffers(rs: &[Run], zone: u64) -> Vec<(usize, u64, bool)> {
    buffers_of(rs, zone, 2, RV64.arg_start)
}

/// `buffers` for a register file: the stack pointer's index and the first argument register.
pub(crate) fn buffers_of(
    rs: &[Run],
    zone: u64,
    sp_reg: usize,
    arg_start: usize,
) -> Vec<(usize, u64, bool)> {
    let mut ext: HashMap<usize, (u64, bool)> = HashMap::new();
    for run in rs {
        let sp = run.entry[sp_reg];
        for &(a, w, st) in &run.log {
            if sp.wrapping_sub(a) <= zone.max(4096) && a < sp {
                continue; // the stack
            }
            if a < 0x1000_0000 {
                continue; // not in the buffers the sampling allocates (a small pointer value)
            }
            let owner = (arg_start..arg_start + 8)
                .filter(|&q| run.entry[q] >= 0x1000_0000 && a.wrapping_sub(run.entry[q]) < 1 << 16)
                .min_by_key(|&q| a.wrapping_sub(run.entry[q]));
            if let Some(q) = owner {
                let e = ext.entry(q).or_insert((0, false));
                e.0 = e.0.max(a.wrapping_sub(run.entry[q]) + w);
                e.1 |= st;
            }
        }
    }
    let mut v: Vec<(usize, u64, bool)> = ext.into_iter().map(|(q, (l, w))| (q, l, w)).collect();
    v.sort();
    v
}

/// Entry facts for the buffers: they do not wrap, a written one misses every other one and the
/// stack. They become the theorem's precondition (for untyped functions: the caller passes
/// separate buffers).
pub fn buffer_facts(bufs: &[(usize, u64, bool)], zone: u64) -> Vec<String> {
    buffer_facts_for(bufs, zone, &ABI)
}

/// `buffer_facts` with a register file's names.
pub(crate) fn buffer_facts_for(
    bufs: &[(usize, u64, bool)],
    zone: u64,
    names: &[&str; 32],
) -> Vec<String> {
    let mut out = Vec::new();
    if zone > 0 && !bufs.is_empty() {
        out.push(format!("{zone} <=u sp")); // the stack region does not wrap
    }
    for &(q, l, _) in bufs {
        out.push(format!("{} <u {} + {}", names[q], names[q], l)); // the end does not wrap
    }
    for (i, &(q, l, w)) in bufs.iter().enumerate() {
        for &(q2, l2, w2) in &bufs[i + 1..] {
            if w || w2 {
                out.push(format!(
                    "{a} + {l} <=u {b} || {b} + {l2} <=u {a}",
                    a = names[q],
                    b = names[q2]
                ));
            }
        }
        if zone > 0 {
            out.push(format!(
                "{a} + {l} <=u sp - {zone} || sp <=u {a}",
                a = names[q]
            ));
        }
    }
    out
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

/// Cut points for straight-line code: a left point about every 48 instructions, paired with the
/// right point, after the previous one, that holds the most of the left point's values (in a
/// register or a stack slot, equal in every run) and has made the same stores outside the stack.
pub fn straight_cuts(rs: &[Run], zone: u64) -> Vec<(u64, u64, Vec<Sample>)> {
    if rs.len() < 3 {
        return vec![];
    }
    // the points every run visits exactly once, in the order of the first run
    let once = |side: &dyn Fn(&Run) -> &Vec<Mark>| -> Vec<u64> {
        let first: Vec<u64> = side(&rs[0]).iter().map(|m| m.pc).collect();
        first
            .into_iter()
            .filter(|&p| {
                rs.iter()
                    .all(|r| side(r).iter().filter(|m| m.pc == p).count() == 1)
            })
            .collect()
    };
    let pl_list = once(&|r: &Run| &r.left);
    let pr_list = once(&|r: &Run| &r.right);
    let at =
        |marks: &Vec<Mark>, p: u64| -> Mark { marks.iter().find(|m| m.pc == p).unwrap().clone() };
    let slots = |m: &Mark| -> Vec<u64> {
        let st: HashMap<u64, u8> = m.stack.iter().copied().collect();
        let mut v = Vec::new();
        for d in (8..=zone).step_by(8) {
            if (0..8).all(|i| st.contains_key(&(d - i))) {
                v.push(d);
            }
        }
        v
    };
    // the values (over the runs) a side holds at a point: registers and 8-byte stack slots
    let values = |side: &dyn Fn(&Run) -> &Vec<Mark>, p: u64| -> Vec<Vec<u64>> {
        let ms: Vec<Mark> = rs.iter().map(|r| at(side(r), p)).collect();
        let mut out: Vec<Vec<u64>> = (1..32)
            .map(|q| ms.iter().map(|m| m.regs[q]).collect())
            .collect();
        let common: Vec<u64> = slots(&ms[0])
            .into_iter()
            .filter(|d| ms.iter().all(|m| slots(m).contains(d)))
            .collect();
        for d in common {
            out.push(
                ms.iter()
                    .map(|m| {
                        let st: HashMap<u64, u8> = m.stack.iter().copied().collect();
                        (0..8).fold(0u64, |acc, i| acc | (st[&(d - i)] as u64) << (8 * i))
                    })
                    .collect(),
            );
        }
        out
    };
    let outside = |side: &dyn Fn(&Run) -> &Vec<Mark>, p: u64| -> Vec<usize> {
        rs.iter().map(|r| at(side(r), p).outside).collect()
    };
    let mut cuts = Vec::new();
    let step = 48;
    let mut from_r = 0;
    let mut k = step;
    while k + 8 < pl_list.len() {
        let pl = pl_list[k];
        let lv: Vec<Vec<u64>> = values(&|r: &Run| &r.left, pl);
        let lo = outside(&|r: &Run| &r.left, pl);
        let mut best: Option<(usize, usize)> = None;
        for (j, &pr) in pr_list.iter().enumerate().skip(from_r) {
            if outside(&|r: &Run| &r.right, pr) != lo {
                continue;
            }
            let rv: std::collections::HashSet<Vec<u64>> =
                values(&|r: &Run| &r.right, pr).into_iter().collect();
            let n = lv.iter().filter(|v| rv.contains(*v)).count();
            if best.is_none_or(|(_, b)| n > b) {
                best = Some((j, n));
            }
        }
        if let Some((j, _)) = best {
            let pr = pr_list[j];
            let ss: Vec<Sample> = rs
                .iter()
                .enumerate()
                .map(|(ri, run)| {
                    let (a, b) = (at(&run.left, pl), at(&run.right, pr));
                    Sample {
                        e: run.entry,
                        l: a.regs,
                        r: b.regs,
                        sl: a.stack.iter().copied().collect(),
                        sr: b.stack.iter().copied().collect(),
                        run: ri,
                        visit: 0,
                    }
                })
                .collect();
            cuts.push((pl, pr, ss));
            from_r = j + 1;
        }
        k += step;
    }
    cuts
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
    if s.unsigned_abs() < 1 << 32 {
        s.to_string()
    } else {
        format!("0x{c:x}")
    }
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
    prefer_equal: bool,
    /// Affine combinations (64-bit registers); else only equal columns (32-bit registers held
    /// as 64-bit terms, where an affine form would miss the wrap-around at 2^32).
    affine: bool,
    cols: Vec<Vec<u64>>, // per feature, its value in each sample
    /// Each feature's tier: the solve tries the features up to tier 0 (the constant, the
    /// variables), then 1 (the argument registers), 2 (stack and return registers), 3 (all).
    /// With few runs (a large unrolling ratio) the entry registers are dependent over the
    /// samples, and a solution over all of them can have huge coefficients.
    major: Vec<u8>,
}

impl Feats {
    /// `y = (±column + k) mod 2^32` in every sample, as a masked term.
    fn offset32(&self, y: &[u64]) -> Option<Affine> {
        const M: u64 = 0xffff_ffff;
        let y0 = *y.first()?;
        for neg in [false, true] {
            for i in 1..self.cols.len() {
                let c = &self.cols[i];
                let s = |x: u64| if neg { x.wrapping_neg() } else { x };
                let k = y0.wrapping_sub(s(c[0])) & M;
                if c.iter()
                    .zip(y)
                    .all(|(&x, &v)| v == s(x).wrapping_add(k) & M)
                {
                    let ks = k as u32 as i32;
                    let name = &self.names[i];
                    let t = match (neg, ks) {
                        (false, 0) => return Some(Affine(vec![(name.clone(), 1)], 0)),
                        (false, _) if ks < 0 => format!("({name} - {}) & 0xffffffff", -(ks as i64)),
                        (false, _) => format!("({name} + {ks}) & 0xffffffff"),
                        (true, _) => format!("({k} - {name}) & 0xffffffff"),
                    };
                    return Some(Affine(vec![(t, 1)], 0));
                }
            }
        }
        None
    }

    fn express(&self, y: &[u64]) -> Option<Affine> {
        // With aligned SP/LR and partitioned input samples, elimination can
        // select a large coefficient even for a column already in the basis.
        if self.prefer_equal
            && let Some(i) = self.cols.iter().position(|c| c == y)
        {
            return Some(if i == 0 {
                Affine(vec![], 1)
            } else {
                Affine(vec![(self.names[i].clone(), 1)], 0)
            });
        }
        if !self.affine {
            // a constant is exact at any width
            if !y.is_empty() && y.iter().all(|&v| v == y[0]) {
                return Some(Affine(vec![], y[0]));
            }
            // 32-bit registers: a column plus a constant, or a constant minus a column, modulo
            // 2^32 (offset pointers, negated counters), written with the mask
            return self.offset32(y);
        }
        // a column plus a constant (a frame pointer `sp - 16`): the elimination may pick another
        // basis with large coefficients for it
        if self.prefer_equal
            && !y.is_empty()
            && let Some(i) = (1..self.cols.len()).find(|&i| {
                let k = y[0].wrapping_sub(self.cols[i][0]);
                self.cols[i]
                    .iter()
                    .zip(y)
                    .all(|(c, v)| v.wrapping_sub(*c) == k)
            })
        {
            return Some(Affine(
                vec![(self.names[i].clone(), 1)],
                y[0].wrapping_sub(self.cols[i][0]),
            ));
        }
        let top = self.major.iter().copied().max().unwrap_or(0);
        let tier = |j: usize| self.major.get(j).copied().unwrap_or(0);
        // tier 0, then tier 0 with one tier-1 feature (a single argument), then whole tiers
        let mut subsets: Vec<Vec<usize>> = vec![];
        if top > 0 {
            let base: Vec<usize> = (0..self.cols.len()).filter(|&j| tier(j) == 0).collect();
            subsets.push(base.clone());
            for j in (0..self.cols.len()).filter(|&j| tier(j) == 1) {
                let mut b = base.clone();
                b.push(j);
                b.sort();
                subsets.push(b);
            }
        }
        for t in 1..top {
            subsets.push((0..self.cols.len()).filter(|&j| tier(j) <= t).collect());
        }
        for keep in subsets {
            let small = Feats {
                names: keep.iter().map(|&j| self.names[j].clone()).collect(),
                prefer_equal: false,
                affine: self.affine,
                cols: keep.iter().map(|&j| self.cols[j].clone()).collect(),
                major: vec![],
            };
            if let Some(a) = small.express(y) {
                return Some(a);
            }
        }
        let rows: Vec<Vec<u64>> = (0..y.len())
            .map(|i| self.cols.iter().map(|c| c[i]).collect())
            .collect();
        let x = solve(&rows, y)?;
        let huge = |x: &[u64]| {
            x.iter()
                .skip(1)
                .any(|&c| (c as i64).unsigned_abs() > 1 << 20)
        };
        // modulo 2^64 a solution is not unique when the samples satisfy a congruence (a
        // remainder `v = a mod 4` makes `2^62·(a − v)` vanish): the coefficients cut to their
        // low 32 or 48 bits (sign-extended), if that still fits every sample
        let fits = |x: &[u64]| {
            rows.iter().zip(y).all(|(r, b)| {
                r.iter()
                    .zip(x)
                    .fold(0u64, |acc, (a, c)| acc.wrapping_add(a.wrapping_mul(*c)))
                    == *b
            })
        };
        let x = if huge(&x) {
            [32u32, 48]
                .iter()
                .map(|&bits| {
                    x.iter()
                        .enumerate()
                        .map(|(j, &c)| {
                            if j == 0 {
                                c
                            } else {
                                (((c << (64 - bits)) as i64) >> (64 - bits)) as u64
                            }
                        })
                        .collect::<Vec<u64>>()
                })
                .find(|x| fits(x))
                .unwrap_or(x)
        } else {
            x
        };
        // a huge coefficient (e.g. an inverse modulo 2^64) is no useful relation: a variable then
        if huge(&x) {
            return None;
        }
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
    let Some(first) = ms.first() else {
        return vec![];
    };
    let mut common: Vec<u64> = first
        .keys()
        .copied()
        .filter(|d| ms.iter().all(|m| m.contains_key(d)))
        .collect();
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

#[derive(Clone, Copy)]
pub(crate) struct Registers {
    pub names: &'static [&'static str; 32],
    pub first: usize,
    /// One past the last register the cuts relate (32, or 15 for Thumb's r0..lr).
    pub end: usize,
    pub arg_start: usize,
    pub prefer_equal: bool,
    /// Affine invariants over the registers (false: equalities only, 32-bit registers).
    pub affine: bool,
}

const RV64: Registers = Registers {
    names: &ABI,
    first: 1,
    end: 32,
    arg_start: 10,
    prefer_equal: false,
    affine: true,
};

pub fn invariant(ss: &[Sample], pl: u64, pr: u64, kl: usize, kr: usize, prefix: &str) -> CutInv {
    fit(ss, (pl, pr), (kl, kr), prefix, RV64)
}

/// The number of features before the variables: the constant and the entry registers.
fn abi_feats(abi: Registers) -> usize {
    1 + (abi.end - abi.first)
}

fn fit(
    ss: &[Sample],
    (pl, pr): (u64, u64),
    (kl, kr): (usize, usize),
    prefix: &str,
    abi: Registers,
) -> CutInv {
    let mut f = Feats {
        names: vec!["1".into()],
        prefer_equal: abi.prefer_equal,
        affine: abi.affine,
        cols: vec![vec![1; ss.len()]],
        major: vec![0],
    };
    for r in abi.first..abi.end {
        f.names.push(abi.names[r].into());
        f.cols.push(ss.iter().map(|s| s.e[r]).collect());
        f.major
            .push(if (abi.arg_start..abi.arg_start + 8).contains(&r) {
                1
            } else if ["ra", "sp", "x30"].contains(&abi.names[r]) {
                2
            } else {
                3
            });
    }
    let mut vars = Vec::new();
    let mut regs_l = Vec::new();
    let mut order: Vec<usize> = (abi.first..abi.end).collect();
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
                f.major.push(0);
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
                f.major.push(0);
                var_vals.push((v.clone(), y));
                slots_l.push((d, w, Affine(vec![(v.clone(), 1)], 0)));
                vars.push(v);
            }
        }
    }
    let mut regs_r = Vec::new();
    for r in abi.first..abi.end {
        let y: Vec<u64> = ss.iter().map(|s| s.r[r]).collect();
        match f.express(&y) {
            Some(a) => regs_r.push((r, a)),
            None => {
                let v = format!("{prefix}{}", vars.len() + 1);
                f.names.push(v.clone());
                f.cols.push(y.clone());
                f.major.push(0);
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
                f.major.push(0);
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
    let args: Vec<(String, Vec<u64>)> = (abi.arg_start..abi.arg_start + 8)
        .map(|r| {
            (
                abi.names[r].to_string(),
                ss.iter().map(|s| s.e[r]).collect(),
            )
        })
        .collect();
    // relations and comparisons are about counters and pointers: variables whose change per
    // visit is one constant (a value loaded or summed from memory is not compared)
    let counter = |xs: &[u64]| -> bool {
        let mut step = None;
        for (w, x) in ss.windows(2).zip(xs.windows(2)) {
            if w[0].run == w[1].run && w[1].visit == w[0].visit + 1 {
                let d = x[1].wrapping_sub(x[0]);
                if *step.get_or_insert(d) != d {
                    return false;
                }
            }
        }
        true
    };
    type Vals = Vec<(String, Vec<u64>)>;
    let (var_vals, others): (Vals, Vals) = var_vals.into_iter().partition(|(_, xs)| counter(xs));
    // degree-2 relations (strength reduction: `t = (i − 1)·k` against `t += k`; a hoisted
    // `a·a + 1`): a variable as an affine term of two factors and their product, each factor a
    // counter or an argument, over a basis small enough that the samples determine it
    let factors: Vec<&(String, Vec<u64>)> = var_vals.iter().chain(args.iter()).collect();
    let mut deg2: Vec<(String, Affine)> = Vec::new();
    for (v, ys) in var_vals.iter().chain(others.iter()) {
        'found: for (i, (p, ps)) in factors.iter().map(|x| (&x.0, &x.1)).enumerate() {
            for (q, qs) in factors[i..].iter().map(|x| (&x.0, &x.1)) {
                // a product of two counters is not tried, nor a variable as its own factor
                if p == v || q == v || (i < var_vals.len() && var_vals.iter().any(|x| &x.0 == q)) {
                    continue;
                }
                let prod: Vec<u64> = ps.iter().zip(qs).map(|(a, b)| a.wrapping_mul(*b)).collect();
                let pname = format!("({p} * {q})");
                let (names, cols) = if p == q {
                    (
                        vec!["1".into(), p.clone(), pname.clone()],
                        vec![vec![1; ss.len()], ps.clone(), prod],
                    )
                } else {
                    (
                        vec!["1".into(), p.clone(), q.clone(), pname.clone()],
                        vec![vec![1; ss.len()], ps.clone(), qs.clone(), prod],
                    )
                };
                let small = Feats {
                    names,
                    prefer_equal: false,
                    affine: abi.affine,
                    cols,
                    major: vec![],
                };
                if ss.len() < small.cols.len() + 4 {
                    continue;
                }
                if let Some(e) = small.express(ys)
                    && e.0.iter().any(|(n, _)| *n == pname)
                {
                    deg2.push((v.clone(), e));
                    break 'found;
                }
            }
        }
    }
    // linear relations among the variables (an unrolled counter against the original one and a
    // remainder): each variable as an affine term of the entry registers and the later
    // variables, from the last one back; a variable so related is left out of the others' terms
    let mut dependent: Vec<usize> = Vec::new();
    for j in (0..var_vals.len()).rev() {
        let others: Vec<usize> = (j + 1..var_vals.len())
            .filter(|i| !dependent.contains(i))
            .collect();
        if others.is_empty() {
            continue;
        }
        let later = Feats {
            names: f.names[..abi_feats(abi)]
                .iter()
                .cloned()
                .chain(others.iter().map(|&i| var_vals[i].0.clone()))
                .collect(),
            prefer_equal: false,
            affine: abi.affine,
            cols: f.cols[..abi_feats(abi)]
                .iter()
                .cloned()
                .chain(others.iter().map(|&i| var_vals[i].1.clone()))
                .collect(),
            major: f.major[..abi_feats(abi)].to_vec(),
        };
        if let Some(a) = later.express(&var_vals[j].1)
            && a.0.iter().any(|(n, _)| var_vals.iter().any(|x| &x.0 == n))
        {
            facts.push(format!("{} == {}", var_vals[j].0, a.text()));
            dependent.push(j);
        }
    }
    // a variable that is a polynomial of the arguments alone (a hoisted value) is that term in the
    // registers, so both sides' products meet syntactically; others are facts
    let token = |text: &str, v: &str| {
        text.split(|ch: char| !ch.is_alphanumeric() && ch != '_')
            .any(|w| w == v)
    };
    let mut hoisted: Vec<(String, Affine)> = Vec::new();
    for (v, e) in deg2 {
        if vars.iter().any(|w| token(&e.text(), w)) {
            facts.push(format!("{v} == {}", e.text()));
        } else {
            hoisted.push((v, e));
        }
    }
    for (v, xs) in &var_vals {
        if xs.iter().all(|&x| x != 0) {
            facts.push(format!("{v} != 0"));
        }
        // a small bound (a remainder count)
        let most = xs.iter().copied().max().unwrap_or(0);
        if most < 64 {
            facts.push(format!("{v} <=u {most}"));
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
    for (v, e) in &hoisted {
        let put = |a: &mut Affine| {
            if let Some(i) = a.0.iter().position(|(n, _)| n == v) {
                let (_, k) = a.0.remove(i);
                for (n, c) in &e.0 {
                    let c = k.wrapping_mul(*c);
                    match a.0.iter().position(|(m, _)| m == n) {
                        Some(j) => a.0[j].1 = a.0[j].1.wrapping_add(c),
                        None => a.0.push((n.clone(), c)),
                    }
                }
                a.0.retain(|(_, c)| *c != 0);
                a.1 = a.1.wrapping_add(k.wrapping_mul(e.1));
            }
        };
        regs_l.iter_mut().for_each(|r| put(&mut r.1));
        regs_r.iter_mut().for_each(|r| put(&mut r.1));
        slots_l.iter_mut().for_each(|r| put(&mut r.2));
        slots_r.iter_mut().for_each(|r| put(&mut r.2));
        vars.retain(|w| w != v);
        facts.retain(|f| !token(f, v));
    }
    CutInv {
        pl,
        pr,
        kl,
        kr,
        vars,
        regs_l,
        regs_r,
        slots_l,
        slots_r,
        base_r,
        facts,
    }
}

impl CutInv {
    pub fn text(&self) -> String {
        self.text_for(RV64)
    }

    fn text_for(&self, abi: Registers) -> String {
        let mut s = format!("cut L 0x{:x} R 0x{:x}\n", self.pl, self.pr);
        if (self.kl, self.kr) != (1, 1) {
            s += &format!("  k {} {}\n", self.kl, self.kr);
        }
        if !self.vars.is_empty() {
            s += &format!("  vars {}\n", self.vars.join(" "));
        }
        for (side, regs) in [("L", &self.regs_l), ("R", &self.regs_r)] {
            for (r, a) in regs.iter() {
                let same = a.1 == 0 && a.0.len() == 1 && a.0[0].0 == abi.names[*r] && a.0[0].1 == 1;
                if !same || *r == 0 {
                    s += &format!("  {side} {} = {}\n", abi.names[*r], a.text());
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
        for h in self.hints() {
            s += &format!("  use {h}\n");
        }
        s
    }

    /// Lemma hints (`use` lines) for the nonlinear goals the cut's loop may pose: for two strict
    /// bounds `x <u y`, `z <u w` among the facts (`x`, `z` cut variables), the row-major bound
    /// `x·w + z < y·w`, the factors' bounds 32-bit (the checker proves `y, w ≤ 2^32 − 1` from its
    /// facts, or the hint is not used; it only tries hints on conditions with their products).
    fn hints(&self) -> Vec<String> {
        let strict: Vec<(&str, &str)> = self
            .facts
            .iter()
            .filter_map(|f| f.split_once(" <u "))
            .filter(|(x, y)| self.vars.iter().any(|v| v == x) && !y.contains(' '))
            .collect();
        let mut out = Vec::new();
        for (i, (x, y)) in strict.iter().enumerate() {
            for (j, (z, w)) in strict.iter().enumerate() {
                if i != j && x != z && out.len() < MAX_HINTS {
                    out.push(format!(
                        "rowMajor {x}, {y}, {z}, {w}, 0xffffffff, 0xffffffff"
                    ));
                }
            }
        }
        out
    }
}

/// The most lemma hints proposed at one cut.
const MAX_HINTS: usize = 4;

/// Candidate certificates, best first.
pub fn infer(l: &Code, el: u64, r: &Code, er: u64, o: &Opts) -> (Vec<String>, Option<String>) {
    let ll = loops(l);
    let lr = loops(r);
    let head = format!(
        "outs {}\nzone {}\n",
        o.outs.iter().map(|&q| ABI[q]).collect::<Vec<_>>().join(" "),
        o.zone
    );
    let marks_l: Vec<u64> = ll.iter().flatten().copied().collect();
    let loop_free = ll.is_empty() && lr.is_empty();
    let marks_r: Vec<u64> = lr.iter().flatten().copied().collect();
    let (rs, differ) = runs(l, el, r, er, &marks_l, &marks_r, o);
    // a run where the functions disagree: report it (a counterexample, unless the input breaks
    // a precondition the sampling does not know)
    let note = differ.map(|d| {
        let args: Vec<String> = (10..18)
            .map(|q| format!("{}={:#x}", ABI[q], d.entry[q]))
            .collect();
        if d.what == "results" {
            format!(
                "# differs on {}: left {:x?} right {:x?}\n",
                args.join(" "),
                d.left,
                d.right
            )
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
    let zone_used = if o.zone > 0 { o.zone } else { 0 };
    let mut head = head;
    if o.buffer_facts {
        for f in buffer_facts(&buffers(&rs, zone_used), zone_used) {
            head += &format!("pre {f}\n");
        }
    }
    if loop_free {
        // straight-line code: cut points in the middle, matched by the values both sides hold
        let all_l: Vec<u64> = (l.lo..l.hi).step_by(4).collect();
        let all_r: Vec<u64> = (r.lo..r.hi).step_by(4).collect();
        let (rs2, _) = runs(l, el, r, er, &all_l, &all_r, o);
        let mut text = head.clone();
        for (i, (pl, pr, ss)) in straight_cuts(&rs2, o.zone).into_iter().enumerate() {
            text += "\n";
            let mut inv = invariant(&ss, pl, pr, 1, 1, &format!("c{}_", i + 1));
            inv.facts.clear(); // in straight-line code the comparisons are coincidences of the samples
            text += &inv.text();
        }
        return (
            if text == head {
                vec![head]
            } else {
                vec![text, head]
            },
            note,
        );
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
    (loop_candidates(&rs, &ll, &lr, &head, RV64), note)
}

/// The most visits of a loop head in any run for the loop to be left without a cut: the checker
/// then runs its iterations inside a segment (a remainder loop after an unrolled one).
const BOUNDED: usize = 8;

/// The largest unrolling factor tried (`k k 1` and `k 1 k`).
const MAX_RATIO: usize = 16;

/// The visits of `pc` in each run (left or right side).
fn visits(rs: &[Run], pc: u64, right: bool) -> Vec<usize> {
    rs.iter()
        .map(|r| {
            let ms = if right { &r.right } else { &r.left };
            ms.iter().filter(|m| m.pc == pc).count()
        })
        .collect()
}

/// The loops of one side to cut, `n` of them: all if there are `n`, else the loops left out are
/// ones whose head no run visits more than `BOUNDED` times (the least visited are left out
/// first). None if that is not possible.
fn select_loops(rs: &[Run], ls: &[Vec<u64>], n: usize, right: bool) -> Option<Vec<Vec<u64>>> {
    if ls.len() == n {
        return Some(ls.to_vec());
    }
    if ls.len() < n {
        return None;
    }
    let most: Vec<usize> = ls
        .iter()
        .map(|l| visits(rs, l[0], right).into_iter().max().unwrap_or(0))
        .collect();
    let mut order: Vec<usize> = (0..ls.len()).collect();
    order.sort_by_key(|&i| (most[i], i));
    let drop: Vec<usize> = order[..ls.len() - n].to_vec();
    if drop.iter().any(|&i| most[i] > BOUNDED) {
        return None;
    }
    Some(
        ls.iter()
            .enumerate()
            .filter(|(i, _)| !drop.contains(i))
            .map(|(_, l)| l.clone())
            .collect(),
    )
}

/// The visit ratios at which every run reaches the points (pl, pr) equally often, from the
/// samples: 1:1 first, then k:1 and 1:k by increasing k.
fn ratios(rs: &[Run], pl: u64, pr: u64) -> Vec<(usize, usize)> {
    let vl = visits(rs, pl, false);
    let vr = visits(rs, pr, true);
    let mut out = Vec::new();
    for k in 1..=MAX_RATIO {
        for (kl, kr) in [(k, 1), (1, k)] {
            if out.contains(&(kl, kr)) {
                continue;
            }
            // as `pair`: the same number of segments on both sides, at least 3 samples
            let ok = vl.iter().zip(&vr).all(|(a, b)| a / kl == b / kr);
            let n: usize = vl.iter().map(|a| a / kl).sum();
            if ok && n >= 3 {
                out.push((kl, kr));
            }
        }
    }
    out
}

pub(crate) fn loop_candidates(
    rs: &[Run],
    ll: &[Vec<u64>],
    lr: &[Vec<u64>],
    head: &str,
    abi: Registers,
) -> Vec<String> {
    let mut out = Vec::new();
    // the loops to cut: as many on each side; the others are bounded and run inside a segment
    let n = ll.len().min(lr.len());
    let (Some(ll), Some(lr)) = (
        select_loops(rs, ll, n, false),
        select_loops(rs, lr, n, true),
    ) else {
        if std::env::var("REL_DEBUG").is_ok() {
            eprintln!("loops differ: {ll:x?} {lr:x?}");
        }
        return out;
    };
    if ll.is_empty() {
        return out;
    }
    // one cut per loop pair; choices: the heads first, then other points of the bodies
    let mut choices: Vec<Vec<(u64, u64)>> =
        vec![ll.iter().zip(&lr).map(|(a, b)| (a[0], b[0])).collect()];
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
    // each choice at its ratios: the first ratio of every pair, then (one pair at a time) the
    // pair's further ratios
    let mut tries: Vec<Vec<(u64, u64, usize, usize)>> = Vec::new();
    for choice in &choices {
        let rats: Vec<Vec<(usize, usize)>> =
            choice.iter().map(|&(pl, pr)| ratios(rs, pl, pr)).collect();
        if std::env::var("REL_DEBUG").is_ok() {
            eprintln!("choice {choice:x?} ratios {rats:?}");
        }
        if rats.iter().any(|r| r.is_empty()) {
            continue;
        }
        let first: Vec<(u64, u64, usize, usize)> = choice
            .iter()
            .zip(&rats)
            .map(|(&(pl, pr), r)| (pl, pr, r[0].0, r[0].1))
            .collect();
        tries.push(first.clone());
        for (i, r) in rats.iter().enumerate() {
            for &(kl, kr) in r.iter().skip(1).take(2) {
                let mut t = first.clone();
                t[i].2 = kl;
                t[i].3 = kr;
                tries.push(t);
            }
        }
    }
    for t in tries {
        let mut text = head.to_owned();
        let mut ok = true;
        for (i, &(pl, pr, kl, kr)) in t.iter().enumerate() {
            match pair(rs, pl, pr, kl, kr) {
                Some(ss) => {
                    let prefix = if t.len() > 1 {
                        format!("v{}_", i + 1)
                    } else {
                        "v".into()
                    };
                    text += "\n";
                    text += &fit(&ss, (pl, pr), (kl, kr), &prefix, abi).text_for(abi);
                }
                None => {
                    ok = false;
                    break;
                }
            }
        }
        if ok && !out.contains(&text) {
            out.push(text);
        }
        if out.len() >= 8 {
            return out;
        }
    }
    out
}

#[cfg(test)]
mod hint_tests {
    use super::CutInv;

    #[test]
    fn row_major_hints_from_strict_bounds() {
        let inv = CutInv {
            pl: 0x1000,
            pr: 0x2000,
            kl: 1,
            kr: 1,
            vars: vec!["p".into(), "oc".into()],
            regs_l: vec![],
            regs_r: vec![],
            slots_l: vec![],
            slots_r: vec![],
            base_r: false,
            facts: vec!["p <u a1".into(), "oc <u a3".into(), "p <=u a1".into()],
        };
        let t = inv.text();
        assert!(
            t.contains("  use rowMajor p, a1, oc, a3, 0xffffffff, 0xffffffff\n"),
            "{t}"
        );
        assert!(
            t.contains("  use rowMajor oc, a3, p, a1, 0xffffffff, 0xffffffff\n"),
            "{t}"
        );
        // and the text front end takes it
        assert!(crate::relcert::text_to_cert(&t, None, None, None, None).is_ok());
        // one strict bound: nothing to combine
        let one = CutInv {
            facts: vec!["p <u a1".into()],
            ..inv
        };
        assert!(!one.text().contains("use "));
    }
}

#[cfg(test)]
mod offset32_tests {
    use super::Feats;

    fn feats(col: Vec<u64>) -> Feats {
        Feats {
            names: vec!["1".into(), "r0".into()],
            prefer_equal: true,
            affine: false,
            major: vec![],
            cols: vec![vec![1; col.len()], col],
        }
    }

    #[test]
    fn offset_wraps_at_32_bits() {
        let f = feats(vec![0, 8, 0x1000]);
        let y = vec![0xffff_fffc, 4, 0xffc];
        assert_eq!(f.express(&y).unwrap().text(), "(r0 - 4) & 0xffffffff");
    }

    #[test]
    fn negated_counter() {
        let f = feats(vec![1, 2, 7]);
        let y = vec![0xffff_ffff, 0xffff_fffe, 0xffff_fff9];
        assert_eq!(f.express(&y).unwrap().text(), "(0 - r0) & 0xffffffff");
    }

    #[test]
    fn unrelated_column_is_none() {
        let f = feats(vec![1, 2, 7]);
        assert!(f.express(&[3, 9, 1]).is_none());
    }
}
