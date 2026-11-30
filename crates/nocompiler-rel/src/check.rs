//! A fast relational check of two straight-line functions (untrusted: the Lean checker is the
//! authority; this one gives verdicts in milliseconds while rewriting).
//!
//! Each side is executed symbolically into a shared term graph: a value is a linear form
//! `c + Σ k·atom` modulo 2^64 over atoms (products, loads, bit operations, carries, …), and atoms
//! and linear forms are hash-consed, so equal computations get equal numbers and a value is
//! processed once however often it is used. `sltu p, q` is the carry of `q + (p − q)`, kept as
//! an unordered pair, so the two ways of testing the carry of an addition meet. Memory: the
//! stores of each side, in order; a load reads the latest store at the same address, and goes
//! past a store whose address is on another base (argument registers and the stack are taken
//! to be disjoint, as the certificate's precondition states) or at a constant distance that
//! misses it; a load of the initial memory is an atom both sides share.

use crate::emu::Code;
use nocompiler_rv::isa::{BrOp, IOp, Instr, LdOp, ROp, RWOp, ShOp, ShWOp, StOp, UOp};
use std::collections::HashMap;

pub type V = u32; // a value: an index of a linear form
pub type A = u32; // an atom

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct Lin {
    pub c: u64,
    pub t: Vec<(A, u64)>, // sorted by atom, nonzero coefficients
}

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum Atom {
    Entry(u8),
    /// A load of the initial memory: address, width, signed.
    Init(V, u64, bool),
    /// A load that could not be resolved: the side's store count, address, width, signed.
    Load(u8, usize, V, u64, bool),
    /// ⌊(Σ of the words of a multiset)/2^64⌋: each element is `k·atom mod 2^64` (`atom`
    /// `u32::MAX`: the constant `k`), sorted.
    Ovf(Vec<(A, u64)>),
    /// `x <s y`
    Slt(V, V),
    Op(&'static str, Vec<V>),
    OpK(&'static str, V, u64),
}

#[derive(Default)]
pub struct Graph {
    atoms: Vec<Atom>,
    atom_ix: HashMap<Atom, A>,
    lins: Vec<Lin>,
    lin_ix: HashMap<Lin, V>,
}

impl Graph {
    pub fn atom(&mut self, a: Atom) -> V {
        let id = match self.atom_ix.get(&a) {
            Some(&i) => i,
            None => {
                let i = self.atoms.len() as A;
                self.atoms.push(a.clone());
                self.atom_ix.insert(a, i);
                i
            }
        };
        self.lin(Lin { c: 0, t: vec![(id, 1)] })
    }
    pub fn lin(&mut self, l: Lin) -> V {
        if let Some(&i) = self.lin_ix.get(&l) {
            return i;
        }
        let i = self.lins.len() as V;
        self.lins.push(l.clone());
        self.lin_ix.insert(l, i);
        i
    }
    pub fn get(&self, v: V) -> &Lin {
        &self.lins[v as usize]
    }
    pub fn konst(&mut self, k: u64) -> V {
        self.lin(Lin { c: k, t: vec![] })
    }
    pub fn as_const(&self, v: V) -> Option<u64> {
        let l = self.get(v);
        l.t.is_empty().then_some(l.c)
    }
    fn combine(&mut self, x: V, kx: u64, y: V, ky: u64) -> V {
        let (a, b) = (self.get(x).clone(), self.get(y).clone());
        let mut m: std::collections::BTreeMap<A, u64> = std::collections::BTreeMap::new();
        for (at, k) in a.t {
            *m.entry(at).or_insert(0) = m.get(&at).copied().unwrap_or(0).wrapping_add(k.wrapping_mul(kx));
        }
        for (at, k) in b.t {
            let e = m.entry(at).or_insert(0);
            *e = e.wrapping_add(k.wrapping_mul(ky));
        }
        let t: Vec<(A, u64)> = m.into_iter().filter(|x| x.1 != 0).collect();
        self.lin(Lin { c: a.c.wrapping_mul(kx).wrapping_add(b.c.wrapping_mul(ky)), t })
    }
    pub fn add(&mut self, x: V, y: V) -> V {
        self.combine(x, 1, y, 1)
    }
    pub fn sub(&mut self, x: V, y: V) -> V {
        self.combine(x, 1, y, u64::MAX)
    }
    pub fn scale(&mut self, x: V, k: u64) -> V {
        let z = self.konst(0);
        self.combine(x, k, z, 0)
    }
    fn sorted2(x: V, y: V) -> Vec<V> {
        if x <= y { vec![x, y] } else { vec![y, x] }
    }
    /// A one-operand operation with a constant parameter, folded on a constant.
    pub fn opk(&mut self, name: &'static str, x: V, k: u64) -> V {
        if let Some(c) = self.as_const(x) {
            let r = match name {
                "srl" => Some(c >> k),
                "sra" => Some(((c as i64) >> k) as u64),
                "ror" => Some(c.rotate_right(k as u32)),
                "sext" => Some((((c << (64 - k)) as i64) >> (64 - k)) as u64),
                "slliuw" => Some((c & 0xffff_ffff) << k),
                _ => None,
            };
            if let Some(r) = r {
                return self.konst(r);
            }
        }
        if name == "srl" && k == 0 {
            return x;
        }
        self.atom(Atom::OpK(name, x, k))
    }

    pub fn op2(&mut self, name: &'static str, x: V, y: V, comm: bool) -> V {
        let args = if comm { Self::sorted2(x, y) } else { vec![x, y] };
        self.atom(Atom::Op(name, args))
    }

    /// The words a linear form is the sum of (modulo 2^64): its terms and its constant.
    fn elems(&self, v: V) -> Vec<(A, u64)> {
        let l = self.get(v);
        let mut e: Vec<(A, u64)> = l.t.clone();
        if l.c != 0 {
            e.push((A::MAX, l.c));
        }
        e
    }
    /// ⌊(Σ words)/2^64⌋ of a multiset of words, as a value.
    fn ovf(&mut self, mut e: Vec<(A, u64)>) -> V {
        e.sort();
        if e.len() <= 1 {
            return self.konst(0); // one word: no overflow
        }
        if e.iter().all(|x| x.0 == A::MAX) {
            let s: u128 = e.iter().map(|x| x.1 as u128).sum();
            return self.konst((s >> 64) as u64);
        }
        self.atom(Atom::Ovf(e))
    }
    /// The carry of `q + d`: Ovf(q ⊎ d) − Ovf(q) − Ovf(d), with `q` and `d` as sums of their
    /// words (the identity holds for any such decomposition, and makes chains of carries of a
    /// multi-word sum telescope, whatever the order of the additions).
    pub fn carry(&mut self, q: V, d: V) -> V {
        if let (Some(a), Some(b)) = (self.as_const(q), self.as_const(d)) {
            return self.konst(a.checked_add(b).is_none() as u64);
        }
        if self.as_const(d) == Some(0) || self.as_const(q) == Some(0) {
            return self.konst(0);
        }
        let (eq, ed) = (self.elems(q), self.elems(d));
        let mut all = eq.clone();
        all.extend(ed.iter().copied());
        let a = self.ovf(all);
        let b = self.ovf(eq);
        let c = self.ovf(ed);
        let ab = self.sub(a, b);
        self.sub(ab, c)
    }

    /// The register-register operations.
    pub fn rop(&mut self, op: ROp, x: V, y: V) -> V {
        if let (Some(a), Some(b)) = (self.as_const(x), self.as_const(y)) {
            return self.konst(crate::emu::rop_pub(op, a, b));
        }
        match op {
            ROp::Add => self.add(x, y),
            ROp::Sub => self.sub(x, y),
            ROp::Mul => match (self.as_const(x), self.as_const(y)) {
                (Some(k), _) => self.scale(y, k),
                (_, Some(k)) => self.scale(x, k),
                _ => self.op2("mul", x, y, true),
            },
            ROp::Sh1add => {
                let s = self.scale(x, 2);
                self.add(s, y)
            }
            ROp::Sh2add => {
                let s = self.scale(x, 4);
                self.add(s, y)
            }
            ROp::Sh3add => {
                let s = self.scale(x, 8);
                self.add(s, y)
            }
            ROp::Sltu => {
                // p <u q is the carry of q + (p − q)
                let d = self.sub(x, y);
                self.carry(y, d)
            }
            ROp::Slt => self.atom(Atom::Slt(x, y)),
            ROp::Sll => match self.as_const(y) {
                Some(k) => self.scale(x, 1u64 << (k & 63)),
                None => self.op2("sll", x, y, false),
            },
            ROp::Srl | ROp::Sra | ROp::Rol | ROp::Ror => match self.as_const(y) {
                Some(k) => self.opk(op.mnemonic(), x, k & 63),
                None => self.op2(op.mnemonic(), x, y, false),
            },
            ROp::And | ROp::Or | ROp::Xor | ROp::Mulhu | ROp::Mulh | ROp::Max | ROp::Maxu | ROp::Min
            | ROp::Minu | ROp::Xnor => self.op2(op.mnemonic(), x, y, true),
            _ => self.op2(op.mnemonic(), x, y, false),
        }
    }
}

/// The base and constant offset of an address: `base + k` with `base` an entry register.
fn base_of(g: &Graph, a: V) -> Option<(A, u64)> {
    let l = g.get(a);
    match l.t.as_slice() {
        [(at, 1)] if matches!(g.atoms[*at as usize], Atom::Entry(_)) => Some((*at, l.c)),
        _ => None,
    }
}

/// Could the `wa` bytes at `a` and the `wb` bytes at `b` overlap? `Some(false)`: certainly
/// not; `Some(true)`: they are the same range; `None`: unknown.
fn overlap(g: &Graph, a: V, wa: u64, b: V, wb: u64) -> Option<bool> {
    if a == b && wa == wb {
        return Some(true);
    }
    let d = {
        let (la, lb) = (g.get(a), g.get(b));
        (la.t == lb.t).then(|| la.c.wrapping_sub(lb.c))
    };
    if let Some(d) = d {
        // b = a − d: disjoint when one ends before the other starts
        let d = d as i64;
        return if d >= wb as i64 || -d >= wa as i64 { Some(false) } else { None };
    }
    match (base_of(g, a), base_of(g, b)) {
        (Some((x, _)), Some((y, _))) if x != y => Some(false), // distinct bases: disjoint
        _ => None,
    }
}

pub struct Side {
    pub regs: [V; 32],
    pub stores: Vec<(V, u64, V)>, // address, width, value
    pub tag: u8,
}

pub enum Outcome {
    Returned(Side),
    Stuck(u64, String),
}

fn ldop(op: LdOp) -> (u64, bool) {
    match op {
        LdOp::Lb => (1, true),
        LdOp::Lh => (2, true),
        LdOp::Lw => (4, true),
        LdOp::Ld => (8, false),
        LdOp::Lbu => (1, false),
        LdOp::Lhu => (2, false),
        LdOp::Lwu => (4, false),
    }
}

fn load(g: &mut Graph, s: &Side, a: V, w: u64, signed: bool) -> V {
    for (i, &(sa, sw, sv)) in s.stores.iter().enumerate().rev() {
        match overlap(g, a, w, sa, sw) {
            Some(false) => continue,
            Some(true) if sw == w => {
                return if w == 8 || !signed {
                    if w == 8 { sv } else { let m = g.konst((1u64 << (8 * w)) - 1); g.op2("and", sv, m, true) }
                } else {
                    g.atom(Atom::OpK("sext", sv, 8 * w))
                };
            }
            _ => return g.atom(Atom::Load(s.tag, i + 1, a, w, signed)),
        }
    }
    g.atom(Atom::Init(a, w, signed))
}

/// Run a straight-line function symbolically from its entry to the return.
pub fn run(g: &mut Graph, code: &Code, entry: u64, tag: u8) -> Outcome {
    let mut regs = [0 as V; 32];
    for (r, reg) in regs.iter_mut().enumerate() {
        *reg = if r == 0 { g.konst(0) } else { g.atom(Atom::Entry(r as u8)) };
    }
    let mut s = Side { regs, stores: Vec::new(), tag };
    let ra = s.regs[1];
    let mut pc = entry;
    for _ in 0..100_000 {
        if !code.contains(pc) {
            return Outcome::Stuck(pc, "left the function".into());
        }
        let Some(i) = code.instr(pc) else { return Outcome::Stuck(pc, "no instruction".into()) };
        let get = |s: &Side, r: nocompiler_rv::isa::Reg| s.regs[r.0 as usize];
        let mut next = pc + 4;
        let mut set: Option<(u8, V)> = None;
        match i {
            Instr::Lui(rd, imm) => set = Some((rd.0, g.konst((((imm.value as u64) << 12) as i32) as i64 as u64))),
            Instr::Auipc(rd, imm) => {
                set = Some((rd.0, g.konst(pc.wrapping_add((((imm.value as u64) << 12) as i32) as i64 as u64))))
            }
            Instr::Jal(rd, imm) => {
                set = Some((rd.0, g.konst(pc + 4)));
                next = pc.wrapping_add(imm.signed() as u64);
            }
            Instr::Jalr(_, rs1, imm) => {
                let t = g.konst(imm.signed() as u64);
                let target = g.add(get(&s, rs1), t);
                if target == ra {
                    return Outcome::Returned(s);
                }
                return Outcome::Stuck(pc, "jump through something else than the entry ra".into());
            }
            Instr::Branch(..) => return Outcome::Stuck(pc, "a branch (straight-line code only)".into()),
            Instr::Load(op, rd, rs1, imm) => {
                let k = g.konst(imm.signed() as u64);
                let a = g.add(get(&s, rs1), k);
                let (w, sg) = ldop(op);
                set = Some((rd.0, load(g, &s, a, w, sg)));
            }
            Instr::Store(op, rs1, rs2, imm) => {
                let k = g.konst(imm.signed() as u64);
                let a = g.add(get(&s, rs1), k);
                let w = match op { StOp::Sb => 1, StOp::Sh => 2, StOp::Sw => 4, StOp::Sd => 8 };
                s.stores.push((a, w, get(&s, rs2)));
            }
            Instr::IOp(op, rd, rs1, imm) => {
                let k = g.konst(imm.signed() as u64);
                let x = get(&s, rs1);
                let r = match op {
                    IOp::Addi => ROp::Add,
                    IOp::Slti => ROp::Slt,
                    IOp::Sltiu => ROp::Sltu,
                    IOp::Xori => ROp::Xor,
                    IOp::Ori => ROp::Or,
                    IOp::Andi => ROp::And,
                };
                set = Some((rd.0, g.rop(r, x, k)));
            }
            Instr::Shift(op, rd, rs1, imm) => {
                let x = get(&s, rs1);
                let n = (imm.value & 63) as u64;
                let v = match op {
                    ShOp::Slli => g.scale(x, 1u64 << n),
                    ShOp::Srli => g.opk("srl", x, n),
                    ShOp::Srai => g.opk("sra", x, n),
                    ShOp::Rori => g.opk("ror", x, n),
                    ShOp::Slliuw => g.atom(Atom::OpK("slliuw", x, n)),
                };
                set = Some((rd.0, v));
            }
            Instr::ShiftW(op, rd, rs1, imm) => {
                let n = (imm.value & 31) as u64;
                let name = match op { ShWOp::Slliw => "slliw", ShWOp::Srliw => "srliw", ShWOp::Sraiw => "sraiw", ShWOp::Roriw => "roriw" };
                set = Some((rd.0, g.atom(Atom::OpK(name, get(&s, rs1), n))));
            }
            Instr::Addiw(rd, rs1, imm) => {
                let k = g.konst(imm.signed() as u64);
                let x = g.add(get(&s, rs1), k);
                set = Some((rd.0, g.opk("sext", x, 32)));
            }
            Instr::ROp(op, rd, a, b) => set = Some((rd.0, g.rop(op, get(&s, a), get(&s, b)))),
            Instr::RWOp(op, rd, a, b) => {
                let name: &'static str = match op { RWOp::Addw => "addw", RWOp::Subw => "subw", _ => "rwop" };
                let v = if name == "rwop" { g.op2(op.mnemonic(), get(&s, a), get(&s, b), false) } else {
                    let x = if name == "addw" { g.add(get(&s, a), get(&s, b)) } else { g.sub(get(&s, a), get(&s, b)) };
                    g.opk("sext", x, 32)
                };
                set = Some((rd.0, v));
            }
            Instr::UOp(op, rd, a) => set = Some((rd.0, g.atom(Atom::OpK(op.mnemonic(), get(&s, a), 0)))),
            Instr::Ecall | Instr::Unimp => return Outcome::Stuck(pc, "ecall/unimp".into()),
        }
        if let Some((rd, v)) = set {
            if rd != 0 {
                s.regs[rd as usize] = v;
            }
        }
        pc = next;
    }
    Outcome::Stuck(pc, "out of steps".into())
}

/// The final stores outside the stack: address → (width, value), the last write at an address.
fn outside(g: &Graph, s: &Side, sp: V, zone: u64) -> Vec<(V, u64, V)> {
    let mut last: Vec<(V, u64, V)> = Vec::new();
    for &(a, w, v) in &s.stores {
        let on_stack = {
            let (la, ls) = (g.get(a), g.get(sp));
            la.t == ls.t && { let d = ls.c.wrapping_sub(la.c); d >= 1 && d <= zone }
        };
        if on_stack {
            continue;
        }
        last.retain(|x| x.0 != a);
        last.push((a, w, v));
    }
    last.sort();
    last
}

pub struct Verdict {
    pub equal: bool,
    pub reasons: Vec<String>,
    pub atoms: usize,
    pub lins: usize,
}

pub fn check(l: &Code, el: u64, r: &Code, er: u64, outs: &[usize], zone: u64, input: Option<u64>) -> Verdict {
    let mut g = Graph::default();
    let (sl, sr) = (run(&mut g, l, el, 0), run(&mut g, r, er, 1));
    let mut reasons = Vec::new();
    let (sl, sr) = match (sl, sr) {
        (Outcome::Returned(a), Outcome::Returned(b)) => (a, b),
        (a, b) => {
            for (side, o) in [("left", a), ("right", b)] {
                if let Outcome::Stuck(pc, why) = o {
                    reasons.push(format!("{side}: stuck at {pc:#x}: {why}"));
                }
            }
            return Verdict { equal: false, reasons, atoms: g.atoms.len(), lins: g.lins.len() };
        }
    };
    let (bv, ba) = bounds(&g, input);
    VBOUNDS.with(|bb| *bb.borrow_mut() = bv);
    // sweep only when the hash-consed values do not already agree
    let sp0 = g.atom(Atom::Entry(2));
    let (ol0, or0) = (outside(&g, &sl, sp0, zone), outside(&g, &sr, sp0, zone));
    let syntactic = outs.iter().all(|&q| sl.regs[q] == sr.regs[q]) && ol0 == or0;
    let sw = if syntactic {
        Sweep { rep: (0..g.lins.len() as V).collect(), proved: 0, refuted: 0 }
    } else {
        sweep(&g, input, &ba)
    };
    if std::env::var("REL_DEBUG").is_ok() {
        eprintln!("sweep: {} merged, {} refuted", sw.proved, sw.refuted);
    }
    let same = |x: V, y: V| sw.find(x) == sw.find(y);
    for &q in outs {
        if !same(sl.regs[q], sr.regs[q]) && !smt_equal_frontier(&g, sl.regs[q], sr.regs[q], &ba, &sw) {
            reasons.push(format!("register x{q} differs: left {} right {}", show(&g, sl.regs[q], 3), show(&g, sr.regs[q], 3)));
        }
    }
    let sp = g.atom(Atom::Entry(2));
    let (ol, or) = (outside(&g, &sl, sp, zone), outside(&g, &sr, sp, zone));
    if ol.iter().map(|x| (x.0, x.1)).collect::<Vec<_>>() != or.iter().map(|x| (x.0, x.1)).collect::<Vec<_>>() {
        reasons.push(format!("the stores outside the stack differ in their addresses: left {} right {}", ol.len(), or.len()));
    } else {
        for (a, b) in ol.iter().zip(&or) {
            if !same(a.2, b.2) && !smt_equal_frontier(&g, a.2, b.2, &ba, &sw) {
                reasons.push(format!("the store at {} differs: left {} right {}", show(&g, a.0, 2), show(&g, a.2, 3), show(&g, b.2, 3)));
            }
        }
    }
    Verdict { equal: reasons.is_empty(), reasons, atoms: g.atoms.len(), lins: g.lins.len() }
}

thread_local! {
    static BOUNDS: std::cell::RefCell<HashMap<A, u128>> = std::cell::RefCell::new(HashMap::new());
    static VBOUNDS: std::cell::RefCell<HashMap<V, u128>> = std::cell::RefCell::new(HashMap::new());
}

/// Upper bounds of values (inclusive), from the bound of the input words (`Init` loads off an
/// argument register other than the output pointer is not distinguished: every initial load).
pub fn bounds(g: &Graph, input: Option<u64>) -> (HashMap<V, u128>, HashMap<A, u128>) {
    let mut bv: HashMap<V, u128> = HashMap::new();
    let mut ba: HashMap<A, u128> = HashMap::new();
    const TOP: u128 = u64::MAX as u128;
    // atoms in creation order: operands come first
    for (i, at) in g.atoms.iter().enumerate() {
        let vb = |v: &V, bv: &HashMap<V, u128>| bv.get(v).copied().unwrap_or(TOP);
        let b = match at {
            Atom::Init(_, w, false) => input.map(|k| k as u128).unwrap_or(TOP).min((1u128 << (8 * w)) - 1),
            Atom::Op("mul", xs) => {
                let p = vb(&xs[0], &bv) * vb(&xs[1], &bv);
                if p <= TOP { p } else { TOP }
            }
            Atom::Op("mulhu", xs) => (vb(&xs[0], &bv) * vb(&xs[1], &bv)) >> 64,
            Atom::Op("and", xs) => vb(&xs[0], &bv).min(vb(&xs[1], &bv)),
            Atom::Op("or", xs) => {
                let m = vb(&xs[0], &bv).max(vb(&xs[1], &bv));
                if m == 0 { 0 } else { ((m + 1).next_power_of_two() - 1).min(TOP) }
            }
            Atom::OpK("srl", x, k) => vb(x, &bv) >> k,
            Atom::Ovf(es) => {
                let mut s: u128 = 0;
                for &(x, k) in es {
                    s += if x == A::MAX { k as u128 } else {
                        let xb = ba.get(&x).copied().unwrap_or(TOP);
                        (xb * k as u128).min(TOP)
                    };
                }
                s >> 64
            }
            _ => TOP,
        };
        ba.insert(i as A, b);
        // the values that are this atom alone, or small linear forms over bounded atoms
        let _ = &mut bv;
        for (v, l) in g.lins.iter().enumerate() {
            if bv.contains_key(&(v as V)) {
                continue;
            }
            if l.t.iter().all(|(x, _)| (*x as usize) <= i) {
                let mut s: u128 = l.c as u128;
                let mut ok = true;
                for &(x, k) in &l.t {
                    if k > 1 << 32 {
                        ok = false;
                        break;
                    }
                    s += ba[&x] * k as u128;
                }
                if ok && s <= TOP {
                    bv.insert(v as V, s);
                } else if l.t.iter().any(|(x, _)| *x as usize == i) {
                    bv.insert(v as V, TOP);
                }
            }
        }
    }
    (bv, ba)
}

/// Are two values equal, by an SMT solver over bit-vectors? The atoms that are not bit
/// operations (products, loads, entry values, …) are free variables (shared by both sides, so
/// this only weakens the question); the rest — linear forms, overflows, shifts, and/or/xor,
/// sign extensions — is written out. `z3` (or `REL_Z3`) answers; `unsat` means equal.
pub fn smt_equal(g: &Graph, a: V, b: V, ba: &HashMap<A, u128>) -> bool {
    let mut defs: Vec<String> = Vec::new();
    let mut done_v: HashMap<V, String> = HashMap::new();
    let mut done_a: HashMap<A, String> = HashMap::new();
    fn word(k: u64) -> String {
        format!("#x{k:016x}")
    }
    fn val(g: &Graph, v: V, defs: &mut Vec<String>, dv: &mut HashMap<V, String>, da: &mut HashMap<A, String>) -> String {
        // the merges: a value is its representative's
        let (v, frontier) = FRONTIER.with(|f| {
            let f = f.borrow();
            if f.1.is_empty() {
                return (v, false);
            }
            let mut r = v;
            while f.1[r as usize] != r {
                r = f.1[r as usize];
            }
            (r, f.0.contains(&r))
        });
        if let Some(s) = dv.get(&v) {
            return s.clone();
        }
        if frontier {
            let name = format!("f{v}");
            defs.push(format!("(declare-fun {name} () (_ BitVec 64))"));
            if let Some(b) = VBOUNDS.with(|bb| bb.borrow().get(&v).copied()) {
                if b < u64::MAX as u128 {
                    defs.push(format!("(assert (bvule {name} {}))", word(b as u64)));
                }
            }
            dv.insert(v, name.clone());
            return name;
        }
        let l = g.get(v).clone();
        let mut e = word(l.c);
        for (at, k) in l.t {
            let x = atom(g, at, defs, dv, da);
            let t = if k == 1 { x } else { format!("(bvmul {} {x})", word(k)) };
            e = format!("(bvadd {e} {t})");
        }
        let name = format!("v{v}");
        defs.push(format!("(define-fun {name} () (_ BitVec 64) {e})"));
        dv.insert(v, name.clone());
        name
    }
    fn atom(g: &Graph, at: A, defs: &mut Vec<String>, dv: &mut HashMap<V, String>, da: &mut HashMap<A, String>) -> String {
        if let Some(s) = da.get(&at) {
            return s.clone();
        }
        let name = format!("a{at}");
        let e: Option<String> = match &g.atoms[at as usize] {
            Atom::Ovf(es) => {
                let mut sum = "(_ bv0 72)".to_string();
                for &(x, k) in es {
                    let w = if x == A::MAX {
                        word(k)
                    } else {
                        let y = atom(g, x, defs, dv, da);
                        if k == 1 { y } else { format!("(bvmul {} {y})", word(k)) }
                    };
                    sum = format!("(bvadd {sum} ((_ zero_extend 8) {w}))");
                }
                Some(format!("((_ zero_extend 56) ((_ extract 71 64) {sum}))"))
            }
            Atom::Op(n, xs) if xs.len() == 2 && matches!(*n, "and" | "or" | "xor") => {
                let (x, y) = (val(g, xs[0], defs, dv, da), val(g, xs[1], defs, dv, da));
                Some(format!("(bv{n} {x} {y})"))
            }
            Atom::OpK(n, x, k) if matches!(*n, "srl" | "sra" | "sext" | "ror") => {
                let y = val(g, *x, defs, dv, da);
                Some(match *n {
                    "srl" => format!("(bvlshr {y} {})", word(*k)),
                    "sra" => format!("(bvashr {y} {})", word(*k)),
                    "ror" => format!("((_ rotate_right {k}) {y})"),
                    _ => format!("((_ sign_extend {}) ((_ extract {} 0) {y}))", 64 - k, k - 1),
                })
            }
            Atom::Slt(x, y) => {
                let (x, y) = (val(g, *x, defs, dv, da), val(g, *y, defs, dv, da));
                Some(format!("(ite (bvslt {x} {y}) {} {})", word(1), word(0)))
            }
            _ => None,
        };
        match e {
            Some(e) => defs.push(format!("(define-fun {name} () (_ BitVec 64) {e})")),
            None => defs.push(format!("(declare-fun {name} () (_ BitVec 64))")),
        }
        if let Some(&b) = BOUNDS.with(|bb| bb.borrow().get(&at).copied()).as_ref() {
            if b < u64::MAX as u128 {
                defs.push(format!("(assert (bvule {name} {}))", word(b as u64)));
            }
        }
        da.insert(at, name.clone());
        name
    }
    BOUNDS.with(|bb| *bb.borrow_mut() = ba.clone());
    let x = val(g, a, &mut defs, &mut done_v, &mut done_a);
    let y = val(g, b, &mut defs, &mut done_v, &mut done_a);
    let script = format!("(set-logic QF_BV)\n{}\n(assert (distinct {x} {y}))\n(check-sat)\n", defs.join("\n"));
    if let Ok(dir) = std::env::var("REL_SMT_DUMP") {
        let _ = std::fs::write(format!("{dir}/q_{a}_{b}.smt2"), &script);
    }
    let z3 = std::env::var("REL_Z3").unwrap_or_else(|_| "z3".into());
    let out = std::process::Command::new(z3)
        .args(["-in", "-smt2", "-T:8"])
        .stdin(std::process::Stdio::piped())
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::null())
        .spawn()
        .and_then(|mut c| {
            use std::io::Write;
            c.stdin.take().unwrap().write_all(script.as_bytes())?;
            c.wait_with_output()
        });
    matches!(out, Ok(o) if String::from_utf8_lossy(&o.stdout).trim() == "unsat")
}

/// A value, printed to some depth.
pub fn show(g: &Graph, v: V, depth: usize) -> String {
    let l = g.get(v);
    let mut parts: Vec<String> = l
        .t
        .iter()
        .map(|&(a, k)| {
            let s = show_atom(g, a, depth);
            if k == 1 { s } else { format!("{}*{s}", k as i64) }
        })
        .collect();
    if l.c != 0 || parts.is_empty() {
        parts.push(format!("{}", l.c as i64));
    }
    parts.join(" + ")
}

fn show_atom(g: &Graph, a: A, depth: usize) -> String {
    const REG: [&str; 32] = crate::infer::ABI;
    if depth == 0 {
        return format!("@{a}");
    }
    match &g.atoms[a as usize] {
        Atom::Entry(r) => REG[*r as usize].to_string(),
        Atom::Init(x, w, _) => format!("mem{}[{}]", 8 * w, show(g, *x, depth - 1)),
        Atom::Load(t, n, x, w, _) => format!("load{}@{t}:{n}[{}]", 8 * w, show(g, *x, depth - 1)),
        Atom::Ovf(e) => format!("ovf{{{}}}", e.iter().map(|&(a, k)| if a == A::MAX { format!("{}", k as i64) } else if k == 1 { show_atom(g, a, depth - 1) } else { format!("{}*{}", k as i64, show_atom(g, a, depth - 1)) }).collect::<Vec<_>>().join(", ")),
        Atom::Slt(x, y) => format!("slt({}, {})", show(g, *x, depth - 1), show(g, *y, depth - 1)),
        Atom::Op(n, xs) => format!("{n}({})", xs.iter().map(|x| show(g, *x, depth - 1)).collect::<Vec<_>>().join(", ")),
        Atom::OpK(n, x, k) => format!("{n}({}, {k})", show(g, *x, depth - 1)),
    }
}

// unused variants kept for completeness of the op sets
#[allow(dead_code)]
fn _ops(_: BrOp, _: UOp) {}

// ---------------------------------------------------------------- sweeping

fn mix(mut x: u64) -> u64 {
    x ^= x >> 33;
    x = x.wrapping_mul(0xff51afd7ed558ccd);
    x ^= x >> 33;
    x = x.wrapping_mul(0xc4ceb9fe1a85ec53);
    x ^ (x >> 33)
}

fn rop_of(name: &str) -> Option<ROp> {
    use ROp::*;
    Some(match name {
        "mul" => Mul, "mulhu" => Mulhu, "mulh" => Mulh, "mulhsu" => Mulhsu, "and" => And, "or" => Or,
        "xor" => Xor, "sll" => Sll, "srl" => Srl, "sra" => Sra, "div" => Div, "divu" => Divu,
        "rem" => Rem, "remu" => Remu, "max" => Max, "maxu" => Maxu, "min" => Min, "minu" => Minu,
        "xnor" => Xnor, "andn" => Andn, "orn" => Orn, "rol" => Rol, "ror" => Ror,
        _ => return None,
    })
}

/// The concrete values of every value of the graph under one sample (entry registers and a
/// memory seed; initial words are below `bound` when one is given).
fn simulate(g: &Graph, regs: &[u64; 32], seed: u64, bound: Option<u64>) -> Vec<u64> {
    let mut va: Vec<Option<u64>> = vec![None; g.atoms.len()];
    let mut vv: Vec<Option<u64>> = vec![None; g.lins.len()];
    fn ev(g: &Graph, v: V, regs: &[u64; 32], seed: u64, bound: Option<u64>, va: &mut Vec<Option<u64>>, vv: &mut Vec<Option<u64>>) -> u64 {
        if let Some(x) = vv[v as usize] {
            return x;
        }
        let l = g.get(v).clone();
        let mut s = l.c;
        for (a, k) in l.t {
            s = s.wrapping_add(k.wrapping_mul(ea(g, a, regs, seed, bound, va, vv)));
        }
        vv[v as usize] = Some(s);
        s
    }
    fn ea(g: &Graph, a: A, regs: &[u64; 32], seed: u64, bound: Option<u64>, va: &mut Vec<Option<u64>>, vv: &mut Vec<Option<u64>>) -> u64 {
        if let Some(x) = va[a as usize] {
            return x;
        }
        let at = g.atoms[a as usize].clone();
        let x = match at {
            Atom::Entry(r) => regs[r as usize],
            Atom::Init(addr, w, signed) => {
                let ad = ev(g, addr, regs, seed, bound, va, vv);
                let raw = mix(ad ^ seed);
                let raw = match bound { Some(b) if w == 8 => raw % (b + 1), _ => raw };
                let m = if w == 8 { raw } else { raw & ((1u64 << (8 * w)) - 1) };
                if signed && w < 8 { (((m << (64 - 8 * w)) as i64) >> (64 - 8 * w)) as u64 } else { m }
            }
            Atom::Load(t, n, addr, _, _) => mix(ev(g, addr, regs, seed, bound, va, vv) ^ seed ^ ((t as u64) << 40) ^ (n as u64)),
            Atom::Ovf(es) => {
                let mut s: u128 = 0;
                for (x, k) in es {
                    s += if x == A::MAX { k as u128 } else { k.wrapping_mul(ea(g, x, regs, seed, bound, va, vv)) as u128 };
                }
                (s >> 64) as u64
            }
            Atom::Slt(x, y) => {
                ((ev(g, x, regs, seed, bound, va, vv) as i64) < (ev(g, y, regs, seed, bound, va, vv) as i64)) as u64
            }
            Atom::Op(n, xs) => {
                let a0 = ev(g, xs[0], regs, seed, bound, va, vv);
                let a1 = if xs.len() > 1 { ev(g, xs[1], regs, seed, bound, va, vv) } else { 0 };
                match rop_of(n) {
                    Some(op) => crate::emu::rop_pub(op, a0, a1),
                    None => mix(a0 ^ a1.rotate_left(17) ^ seed ^ n.len() as u64),
                }
            }
            Atom::OpK(n, x, k) => {
                let y = ev(g, x, regs, seed, bound, va, vv);
                match n {
                    "srl" => y >> k,
                    "sra" => ((y as i64) >> k) as u64,
                    "ror" => y.rotate_right(k as u32),
                    "sext" => (((y << (64 - k)) as i64) >> (64 - k)) as u64,
                    "slliuw" => (y & 0xffff_ffff) << k,
                    _ => mix(y ^ k ^ seed ^ n.len() as u64),
                }
            }
        };
        va[a as usize] = Some(x);
        x
    }
    (0..g.lins.len() as V).map(|v| ev(g, v, regs, seed, bound, &mut va, &mut vv)).collect()
}

pub struct Sweep {
    pub rep: Vec<V>,
    pub proved: usize,
    pub refuted: usize,
}

impl Sweep {
    pub fn find(&self, mut v: V) -> V {
        while self.rep[v as usize] != v {
            v = self.rep[v as usize];
        }
        v
    }
}

/// Merge the values that random simulation cannot tell apart and an SMT query over their
/// differing parts shows equal (in creation order, so operands are merged first).
pub fn sweep(g: &Graph, bound: Option<u64>, ba: &HashMap<A, u128>) -> Sweep {
    let n = g.lins.len();
    let samples = 48;
    let mut sig: Vec<Vec<u64>> = vec![Vec::with_capacity(samples); n];
    let mut rng = 0x9e3779b97f4a7c15u64;
    for _ in 0..samples {
        let mut regs = [0u64; 32];
        for (r, x) in regs.iter_mut().enumerate().skip(1) {
            rng = mix(rng.wrapping_add(r as u64));
            *x = rng;
        }
        // distinct buffers for the pointer arguments, a stack far away
        for (i, r) in (10..18).enumerate() {
            regs[r] = 0x1000_0000 + (i as u64) * 0x10_0000;
        }
        regs[2] = 0x7fff_f000_0000;
        rng = mix(rng);
        let vals = simulate(g, &regs, rng, bound);
        for (s, x) in sig.iter_mut().zip(&vals) {
            s.push(*x);
        }
    }
    let mut sw = Sweep { rep: (0..n as V).collect(), proved: 0, refuted: 0 };
    let mut first: HashMap<&Vec<u64>, V> = HashMap::new();
    for v in 0..n {
        match first.get(&sig[v]) {
            None => {
                first.insert(&sig[v], v as V);
            }
            Some(&u) => {
                let (ru, rv) = (sw.find(u), sw.find(v as V));
                if ru != rv {
                    if smt_equal_frontier(g, ru, rv, ba, &sw) {
                        sw.rep[rv as usize] = ru;
                        sw.proved += 1;
                    } else {
                        sw.refuted += 1;
                    }
                }
            }
        }
    }
    sw
}

/// The values a value depends on (through linear forms and atoms), its own included.
fn cone(g: &Graph, v: V, sw: &Sweep, out: &mut std::collections::HashSet<V>) {
    let v = sw.find(v);
    if !out.insert(v) {
        return;
    }
    for &(a, _) in &g.get(v).t.clone() {
        cone_atom(g, a, sw, out);
    }
}

fn cone_atom(g: &Graph, a: A, sw: &Sweep, out: &mut std::collections::HashSet<V>) {
    match &g.atoms[a as usize] {
        Atom::Ovf(es) => {
            for &(x, _) in es {
                if x != A::MAX {
                    cone_atom(g, x, sw, out);
                }
            }
        }
        at => {
            for w in atom_args(at) {
                cone(g, w, sw, out);
            }
        }
    }
}

fn atom_args(a: &Atom) -> Vec<V> {
    match a {
        Atom::Init(x, ..) | Atom::Load(_, _, x, ..) | Atom::OpK(_, x, _) => vec![*x],
        Atom::Slt(x, y) => vec![*x, *y],
        Atom::Op(_, xs) => xs.clone(),
        Atom::Ovf(_) => vec![],
        Atom::Entry(_) => vec![],
    }
}

/// `smt_equal` with every value common to both cones (after the merges) a free variable.
pub fn smt_equal_frontier(g: &Graph, a: V, b: V, ba: &HashMap<A, u128>, sw: &Sweep) -> bool {
    let mut ca = std::collections::HashSet::new();
    let mut cb = std::collections::HashSet::new();
    cone(g, a, sw, &mut ca);
    cone(g, b, sw, &mut cb);
    let common: std::collections::HashSet<V> = ca.intersection(&cb).copied().collect();
    FRONTIER.with(|f| {
        let mut f = f.borrow_mut();
        f.0 = common;
        f.1 = sw.rep.clone();
    });
    let mut r = smt_equal(g, a, b, ba);
    if !r {
        // the whole cones (with the merges): the frontier may have hidden a needed relation
        FRONTIER.with(|f| f.borrow_mut().0.clear());
        r = smt_equal(g, a, b, ba);
    }
    FRONTIER.with(|f| *f.borrow_mut() = Default::default());
    r
}

thread_local! {
    /// While a frontier query runs: the values to keep abstract, and the merges.
    static FRONTIER: std::cell::RefCell<(std::collections::HashSet<V>, Vec<V>)> = Default::default();
}
