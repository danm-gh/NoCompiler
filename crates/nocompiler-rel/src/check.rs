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
    pub(crate) atoms: Vec<Atom>,
    atom_ix: HashMap<Atom, A>,
    pub(crate) lins: Vec<Lin>,
    lin_ix: HashMap<Lin, V>,
    /// Inclusive upper bounds of the atoms (from the input bound and the operations).
    abound: Vec<u128>,
    /// The bound of every initial 8-byte load (`--bound`), if any.
    pub input: Option<u64>,
    /// The precondition a typed signature states (regions, input ranges), if one is given:
    /// it then decides which bases are disjoint, and bounds the input words it covers.
    pub pre: Option<crate::sigpre::SigPre>,
    /// Bounds of chosen atoms (the variables of a lemma being checked).
    pub var_bounds: HashMap<A, u128>,
    /// Rewrite lemmas, and how often each was used.
    pub lemmas: std::rc::Rc<Vec<crate::rules::Lemma>>,
    pub used: HashMap<String, usize>,
    depth: u32,
    /// Normal forms for bit-split sums (srl/and of sums, disjoint or, bounded overflows).
    pub normal: bool,
    /// Bounds of values known from how they were built (a split shift's result).
    vbound: HashMap<V, u128>,
    /// Entry facts from the command line (`--sext`, `--range`).
    pub entry: EntryFacts,
}

impl Graph {
    pub fn atom(&mut self, a: Atom) -> V {
        let id = match self.atom_ix.get(&a) {
            Some(&i) => i,
            None => {
                let i = self.atoms.len() as A;
                let b = self
                    .var_bounds
                    .get(&i)
                    .copied()
                    .unwrap_or_else(|| self.atom_bound(&a));
                self.abound.push(b);
                self.atoms.push(a.clone());
                self.atom_ix.insert(a, i);
                i
            }
        };
        self.lin(Lin {
            c: 0,
            t: vec![(id, 1)],
        })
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
    /// An inclusive upper bound of a value (as an unsigned word).
    pub fn bound_v(&self, v: V) -> u128 {
        const TOP: u128 = u64::MAX as u128;
        if let Some(&b) = self.vbound.get(&v) {
            return b;
        }
        let l = self.get(v);
        let mut s: u128 = l.c as u128;
        for &(a, k) in &l.t {
            if k > 1 << 32 {
                return TOP;
            }
            s += self.abound[a as usize] * k as u128;
            if s > TOP {
                return TOP;
            }
        }
        s
    }
    fn atom_bound(&self, a: &Atom) -> u128 {
        const TOP: u128 = u64::MAX as u128;
        match a {
            Atom::Init(x, w, false) => self.init_bound(*x, *w).min((1u128 << (8 * w)) - 1),
            Atom::Init(x, w, true) if *w == 8 => self.init_bound(*x, *w),
            Atom::Op("mul", xs) => {
                let p = self.bound_v(xs[0]).saturating_mul(self.bound_v(xs[1]));
                p.min(TOP)
            }
            Atom::Op("mulhu", xs) => (self.bound_v(xs[0]) * self.bound_v(xs[1])) >> 64,
            Atom::Op("and", xs) => self.bound_v(xs[0]).min(self.bound_v(xs[1])),
            Atom::Op("or" | "xor", xs) => {
                let m = self.bound_v(xs[0]).max(self.bound_v(xs[1]));
                ((m + 1).next_power_of_two() - 1).min(TOP)
            }
            Atom::OpK("srl", x, k) => self.bound_v(*x) >> k,
            Atom::Slt(..) => 1,
            Atom::Op("eq", _) => 1,
            Atom::Op("ite", xs) => self.bound_v(xs[1]).max(self.bound_v(xs[2])),
            Atom::Ovf(es) => {
                let mut s: u128 = 0;
                for &(x, k) in es {
                    s += if x == A::MAX {
                        k as u128
                    } else {
                        self.abound[x as usize].saturating_mul(k as u128).min(TOP)
                    };
                }
                s >> 64
            }
            _ => TOP,
        }
    }
    /// The bound of an initial load of `w` bytes at `addr`: the signature's range of that
    /// input word, else `--bound` (8-byte words), else none.
    pub fn init_bound(&self, addr: V, w: u64) -> u128 {
        const TOP: u128 = u64::MAX as u128;
        if w != 8 {
            return TOP;
        }
        if let (Some(p), Some((a, off))) = (&self.pre, base_of(self, addr)) {
            if let Atom::Entry(r) = self.atoms[a as usize] {
                if let Some(b) = p.bound(r, off) {
                    return b;
                }
            }
        }
        self.input.map(|k| k as u128).unwrap_or(TOP)
    }
    /// The bound of a value from its linear form alone (ignoring `vbound`).
    fn bound_v_lin(&self, v: V) -> u128 {
        const TOP: u128 = u64::MAX as u128;
        let l = self.get(v);
        let mut s: u128 = l.c as u128;
        for &(a, k) in &l.t {
            if k > 1 << 32 {
                return TOP;
            }
            s += self.abound[a as usize] * k as u128;
            if s > TOP {
                return TOP;
            }
        }
        s
    }
    /// The bound of the sum of a multiset of words (each `k·atom mod 2^64`).
    fn elems_bound(&self, e: &[(A, u64)]) -> u128 {
        let mut s: u128 = 0;
        for &(a, k) in e {
            s += if a == A::MAX {
                k as u128
            } else if k > 1 << 40 {
                u64::MAX as u128
            } else {
                (self.abound[a as usize] * k as u128).min(u64::MAX as u128)
            };
        }
        s
    }
    /// One word of a multiset, as a value.
    fn elem(&mut self, (a, k): (A, u64)) -> V {
        if a == A::MAX {
            self.konst(k)
        } else {
            self.lin(Lin {
                c: 0,
                t: vec![(a, k)],
            })
        }
    }
    /// `x >> k` in normal form: zero when `x < 2^k`; a sum split into its words otherwise:
    /// `(Σ t) >> k = Σ (t >> k) + (Σ (t mod 2^k)) >> k − 2^(64−k)·ovf{t}` (exact).
    fn srl_normal(&mut self, x: V, k: u64) -> Option<V> {
        if k >= 64 || self.bound_v(x) < (1u128 << k) {
            return Some(self.konst(0));
        }
        // a low part of a sum inside the sum: `(c·(S mod 2^k) + R) >> k = (c·S + R) >> k − c·(S >> k)`
        // (exact while `c·S + R` does not wrap)
        if let Some((x2, folded)) = self.unfold_low(x, k) {
            if self.bound_v(x2) <= u64::MAX as u128 {
                let mut r = self.opk("srl", x2, k);
                for (s, c) in folded {
                    let q = self.opk("srl", s, k);
                    let q = self.scale(q, c);
                    r = self.sub(r, q);
                }
                let b = ((1u128 << (64 - k)) - 1).min(self.bound_v(x) >> k);
                let old = self.vbound.get(&r).copied().unwrap_or(u128::MAX);
                self.vbound.insert(r, old.min(b).min(self.bound_v_lin(r)));
                return Some(r);
            }
        }
        let e = self.elems(x);
        if e.len() < 2 || e.iter().all(|&t| self.elems_bound(&[t]) < (1u128 << k)) {
            return None;
        }
        let m = self.konst((1u64 << k) - 1);
        let mut acc = self.konst(0);
        let mut low = self.konst(0);
        for &t in &e {
            let tv = self.elem(t);
            let hi = self.opk("srl", tv, k);
            acc = self.add(acc, hi);
            let lo = self.op2("and", tv, m, true);
            low = self.add(low, lo);
        }
        let lh = self.opk("srl", low, k);
        acc = self.add(acc, lh);
        let o = self.ovf(e);
        let o = self.scale(o, 1u64 << (64 - k));
        let r = self.sub(acc, o);
        // the value is `x >> k`, below 2^(64−k), whatever its linear form suggests
        let b = ((1u128 << (64 - k)) - 1).min(self.bound_v(x) >> k);
        let old = self.vbound.get(&r).copied().unwrap_or(u128::MAX);
        self.vbound.insert(r, old.min(b).min(self.bound_v_lin(r)));
        Some(r)
    }
    /// The terms `c·and(S, 2^k − 1)` of `x` with `S` a sum of several words: `x` with each
    /// replaced by `c·S`, and the `(S, c)` replaced. `None` when there is none.
    fn unfold_low(&mut self, x: V, k: u64) -> Option<(V, Vec<(V, u64)>)> {
        if k == 0 || k >= 64 {
            return None;
        }
        let m = (1u64 << k) - 1;
        let l = self.get(x).clone();
        let mut folded = Vec::new();
        for &(a, c) in &l.t {
            if c > 1 << 32 {
                continue;
            }
            if let Atom::Op("and", xs) = &self.atoms[a as usize] {
                let (s, mk) = if self.as_const(xs[0]).is_some() {
                    (xs[1], xs[0])
                } else {
                    (xs[0], xs[1])
                };
                if self.as_const(mk) == Some(m) && self.elems(s).len() >= 2 {
                    folded.push((a, s, c));
                }
            }
        }
        if folded.is_empty() {
            return None;
        }
        let mut x2 = x;
        let mut out = Vec::new();
        for (a, s, c) in folded {
            let t = self.lin(Lin {
                c: 0,
                t: vec![(a, c)],
            });
            x2 = self.sub(x2, t);
            let cs = self.scale(s, c);
            x2 = self.add(x2, cs);
            out.push((s, c));
        }
        Some((x2, out))
    }
    /// `and` with a low mask, and `or` of disjoint bits, in normal form.
    fn op2_normal(&mut self, name: &str, x: V, y: V) -> Option<V> {
        match name {
            "and" => {
                let (v, m) = match (self.as_const(x), self.as_const(y)) {
                    (_, Some(m)) => (x, m),
                    (Some(m), _) => (y, m),
                    _ => return None,
                };
                if m == u64::MAX || m & m.wrapping_add(1) != 0 {
                    return None; // not a low mask
                }
                if self.bound_v(v) <= m as u128 {
                    return Some(v);
                }
                // `(c·(S mod 2^k) + R) mod 2^k = (c·S + R) mod 2^k`
                if let Some((v2, _)) = self.unfold_low(v, 64 - m.leading_zeros() as u64) {
                    let mk = self.konst(m);
                    return Some(self.op2("and", v2, mk, true));
                }
                let e = self.elems(v);
                if e.len() < 2 || e.iter().all(|&t| self.elems_bound(&[t]) <= m as u128) {
                    return None;
                }
                let mk = self.konst(m);
                let mut low = self.konst(0);
                for &t in &e {
                    let tv = self.elem(t);
                    let lo = self.op2("and", tv, mk, true);
                    low = self.add(low, lo);
                }
                Some(self.op2("and", low, mk, true))
            }
            "or" => {
                // disjoint bits: one side below 2^b, the other a multiple of 2^b
                for (a, b) in [(x, y), (y, x)] {
                    let ba = self.bound_v(a);
                    let bits = 128 - ba.leading_zeros();
                    if bits >= 64 {
                        continue;
                    }
                    let low = (1u64 << bits) - 1;
                    let l = self.get(b);
                    if l.c & low == 0 && l.t.iter().all(|&(_, c)| c & low == 0) {
                        return Some(self.add(a, b));
                    }
                }
                None
            }
            _ => None,
        }
    }
    /// `if c != 0 then a else b`, simplified when it can be.
    pub fn ite(&mut self, c: V, a: V, b: V) -> V {
        if a == b {
            return a;
        }
        if let Some(k) = self.as_const(c) {
            return if k != 0 { a } else { b };
        }
        self.atom(Atom::Op("ite", vec![c, a, b]))
    }
    /// A variable (for checking a lemma).
    pub fn var(&mut self, i: u8) -> V {
        self.atom(Atom::Entry(i))
    }
    /// The atom a value is, when it is exactly one atom.
    pub fn single_atom(&self, v: V) -> Option<Atom> {
        let l = self.get(v);
        (l.c == 0 && l.t.len() == 1 && l.t[0].1 == 1).then(|| self.atoms[l.t[0].0 as usize].clone())
    }
    /// A lemma's rewrite of an operation about to be built, if one applies.
    fn try_lemmas(&mut self, name: &str, args: &[V], k: Option<u64>) -> Option<V> {
        if self.lemmas.is_empty() || self.depth > 8 {
            return None;
        }
        self.depth += 1;
        let r = crate::rules::rewrite(self, name, args, k);
        self.depth -= 1;
        r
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
            *m.entry(at).or_insert(0) = m
                .get(&at)
                .copied()
                .unwrap_or(0)
                .wrapping_add(k.wrapping_mul(kx));
        }
        for (at, k) in b.t {
            let e = m.entry(at).or_insert(0);
            *e = e.wrapping_add(k.wrapping_mul(ky));
        }
        let t: Vec<(A, u64)> = m.into_iter().filter(|x| x.1 != 0).collect();
        self.lin(Lin {
            c: a.c.wrapping_mul(kx).wrapping_add(b.c.wrapping_mul(ky)),
            t,
        })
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
        if name == "srl" && self.normal {
            if let Some(r) = self.srl_normal(x, k) {
                return r;
            }
        }
        if let Some(r) = self.try_lemmas(name, &[x], Some(k)) {
            return r;
        }
        self.atom(Atom::OpK(name, x, k))
    }

    pub fn op2(&mut self, name: &'static str, x: V, y: V, comm: bool) -> V {
        if self.normal {
            if let Some(r) = self.op2_normal(name, x, y) {
                return r;
            }
        }
        if let Some(r) = self.try_lemmas(name, &[x, y], None) {
            return r;
        }
        let args = if comm {
            Self::sorted2(x, y)
        } else {
            vec![x, y]
        };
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
        if self.normal && self.elems_bound(&e) <= u64::MAX as u128 {
            return self.konst(0); // the words cannot carry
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
            ROp::And
            | ROp::Or
            | ROp::Xor
            | ROp::Mulhu
            | ROp::Mulh
            | ROp::Max
            | ROp::Maxu
            | ROp::Min
            | ROp::Minu
            | ROp::Xnor => self.op2(op.mnemonic(), x, y, true),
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
        return if d >= wb as i64 || -d >= wa as i64 {
            Some(false)
        } else {
            None
        };
    }
    match (base_of(g, a), base_of(g, b)) {
        // distinct bases: disjoint as the signature says, or (without one) always
        (Some((x, ox)), Some((y, oy))) if x != y => {
            match (&g.pre, &g.atoms[x as usize], &g.atoms[y as usize]) {
                (Some(p), Atom::Entry(rx), Atom::Entry(ry)) => {
                    p.disjoint(*rx, ox, wa, *ry, oy, wb).then_some(false)
                }
                _ => Some(false),
            }
        }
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
                    if w == 8 {
                        sv
                    } else {
                        let m = g.konst((1u64 << (8 * w)) - 1);
                        g.op2("and", sv, m, true)
                    }
                } else {
                    g.atom(Atom::OpK("sext", sv, 8 * w))
                };
            }
            _ => return g.atom(Atom::Load(s.tag, i + 1, a, w, signed)),
        }
    }
    g.atom(Atom::Init(a, w, signed))
}

/// Run a function symbolically from its entry to the return. Forward branches split the run;
/// the two continuations are merged at the return, value by value, into `ite(cond, then, else)`
/// (their stores must have the same addresses and widths). Backward branches (loops) are not
/// handled.
pub fn run(g: &mut Graph, code: &Code, entry: u64, tag: u8) -> Outcome {
    let mut regs = [0 as V; 32];
    for (r, reg) in regs.iter_mut().enumerate() {
        *reg = if r == 0 {
            g.konst(0)
        } else {
            g.atom(Atom::Entry(r as u8))
        };
        if g.entry.sext.contains(&(r as u8)) {
            *reg = g.opk("sext", *reg, 32);
        }
    }
    let s = Side {
        regs,
        stores: Vec::new(),
        tag,
    };
    let ra = s.regs[1];
    let mut budget: usize = 200_000;
    run_from(g, code, s, entry, ra, &mut budget, Vec::new())
}

/// A branch condition as a 0/1 value (constant when it folds).
fn branch_cond(g: &mut Graph, op: BrOp, x: V, y: V) -> V {
    let one = g.konst(1);
    match op {
        BrOp::Beq | BrOp::Bne => {
            let e = if x == y {
                g.konst(1)
            } else if let (Some(a), Some(b)) = (g.as_const(x), g.as_const(y)) {
                g.konst((a == b) as u64)
            } else {
                g.op2("eq", x, y, true)
            };
            if op == BrOp::Beq { e } else { g.sub(one, e) }
        }
        BrOp::Blt | BrOp::Bge => {
            let c = g.rop(ROp::Slt, x, y);
            if op == BrOp::Blt { c } else { g.sub(one, c) }
        }
        BrOp::Bltu | BrOp::Bgeu => {
            let c = g.rop(ROp::Sltu, x, y);
            if op == BrOp::Bltu { c } else { g.sub(one, c) }
        }
    }
}

fn merge(g: &mut Graph, c: V, t: Side, f: Side, pc: u64) -> Outcome {
    if t.stores.len() != f.stores.len()
        || t.stores
            .iter()
            .zip(&f.stores)
            .any(|(a, b)| a.0 != b.0 || a.1 != b.1)
    {
        return Outcome::Stuck(
            pc,
            "the two sides of a branch store to different places".into(),
        );
    }
    let mut regs = t.regs;
    for r in 0..32 {
        regs[r] = g.ite(c, t.regs[r], f.regs[r]);
    }
    let stores = t
        .stores
        .iter()
        .zip(&f.stores)
        .map(|(a, b)| (a.0, a.1, g.ite(c, a.2, b.2)))
        .collect();
    Outcome::Returned(Side {
        regs,
        stores,
        tag: t.tag,
    })
}

/// Runs one side from `start` until it returns, forking at each undecided branch (the two
/// sides merged into `ite`). Branches and jumps may go backward (e.g. to a shared return block);
/// only a cycle, a pc revisited on the current path, is refused. `path` holds the pcs already
/// executed on this path.
fn run_from(
    g: &mut Graph,
    code: &Code,
    mut s: Side,
    start: u64,
    ra: V,
    budget: &mut usize,
    mut path: Vec<u64>,
) -> Outcome {
    let tag = s.tag;
    let mut pc = start;
    loop {
        if path.contains(&pc) {
            return Outcome::Stuck(pc, "a loop (this pc is revisited on the same path)".into());
        }
        path.push(pc);
        if *budget == 0 {
            return Outcome::Stuck(pc, "out of steps (too many paths)".into());
        }
        *budget -= 1;
        if !code.contains(pc) {
            return Outcome::Stuck(pc, "left the function".into());
        }
        let Some(i) = code.instr(pc) else {
            return Outcome::Stuck(pc, "no instruction".into());
        };
        let get = |s: &Side, r: nocompiler_rv::isa::Reg| s.regs[r.0 as usize];
        let mut next = pc + 4;
        let mut set: Option<(u8, V)> = None;
        match i {
            Instr::Lui(rd, imm) => {
                set = Some((
                    rd.0,
                    g.konst((((imm.value as u64) << 12) as i32) as i64 as u64),
                ))
            }
            Instr::Auipc(rd, imm) => {
                set = Some((
                    rd.0,
                    g.konst(pc.wrapping_add((((imm.value as u64) << 12) as i32) as i64 as u64)),
                ))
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
            Instr::Branch(op, a, b, imm) => {
                let target = pc.wrapping_add(imm.signed() as u64);
                let c = branch_cond(g, op, get(&s, a), get(&s, b));
                match g.as_const(c) {
                    Some(k) => next = if k != 0 { target } else { pc + 4 },
                    None => {
                        let fs = Side {
                            regs: s.regs,
                            stores: s.stores.clone(),
                            tag,
                        };
                        let t = match run_from(g, code, s, target, ra, budget, path.clone()) {
                            Outcome::Returned(t) => t,
                            o => return o,
                        };
                        let f = match run_from(g, code, fs, pc + 4, ra, budget, path) {
                            Outcome::Returned(f) => f,
                            o => return o,
                        };
                        return merge(g, c, t, f, pc);
                    }
                }
            }
            Instr::Load(op, rd, rs1, imm) => {
                let k = g.konst(imm.signed() as u64);
                let a = g.add(get(&s, rs1), k);
                let (w, sg) = ldop(op);
                set = Some((rd.0, load(g, &s, a, w, sg)));
            }
            Instr::Store(op, rs1, rs2, imm) => {
                let k = g.konst(imm.signed() as u64);
                let a = g.add(get(&s, rs1), k);
                let w = match op {
                    StOp::Sb => 1,
                    StOp::Sh => 2,
                    StOp::Sw => 4,
                    StOp::Sd => 8,
                };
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
                let name = match op {
                    ShWOp::Slliw => "slliw",
                    ShWOp::Srliw => "srliw",
                    ShWOp::Sraiw => "sraiw",
                    ShWOp::Roriw => "roriw",
                };
                set = Some((rd.0, g.atom(Atom::OpK(name, get(&s, rs1), n))));
            }
            Instr::Addiw(rd, rs1, imm) => {
                let k = g.konst(imm.signed() as u64);
                let x = g.add(get(&s, rs1), k);
                set = Some((rd.0, g.opk("sext", x, 32)));
            }
            Instr::ROp(op, rd, a, b) => set = Some((rd.0, g.rop(op, get(&s, a), get(&s, b)))),
            Instr::RWOp(op, rd, a, b) => {
                let name: &'static str = match op {
                    RWOp::Addw => "addw",
                    RWOp::Subw => "subw",
                    _ => "rwop",
                };
                let v = if name == "rwop" {
                    g.op2(op.mnemonic(), get(&s, a), get(&s, b), false)
                } else {
                    let x = if name == "addw" {
                        g.add(get(&s, a), get(&s, b))
                    } else {
                        g.sub(get(&s, a), get(&s, b))
                    };
                    g.opk("sext", x, 32)
                };
                set = Some((rd.0, v));
            }
            Instr::UOp(op, rd, a) => {
                set = Some((rd.0, g.atom(Atom::OpK(op.mnemonic(), get(&s, a), 0))))
            }
            Instr::Ecall | Instr::Unimp => return Outcome::Stuck(pc, "ecall/unimp".into()),
        }
        if let Some((rd, v)) = set {
            if rd != 0 {
                s.regs[rd as usize] = v;
            }
        }
        pc = next;
    }
}

/// The final stores outside the stack: address → (width, value), the last write at an address.
fn outside(g: &Graph, s: &Side, sp: V, zone: u64) -> Vec<(V, u64, V)> {
    let mut last: Vec<(V, u64, V)> = Vec::new();
    for &(a, w, v) in &s.stores {
        let on_stack = {
            let (la, ls) = (g.get(a), g.get(sp));
            la.t == ls.t && {
                let d = ls.c.wrapping_sub(la.c);
                d >= 1 && d <= zone
            }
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

/// Entry facts given on the command line: registers holding sign-extended 32-bit values (the
/// int32 ABI), and signed ranges of entry registers. Both sides get them (a precondition).
#[derive(Default, Clone)]
pub struct EntryFacts {
    pub sext: Vec<u8>,
    pub range: HashMap<u8, (i64, i64)>,
    /// Further facts, SMT-LIB boolean terms over `reg_a0`, `reg_a1`, … (the raw 64-bit entry
    /// values): used by the solver only (the sweep's samples need not meet them).
    pub assume: Vec<String>,
}

pub struct Verdict {
    pub equal: bool,
    /// The lemmas the verdict used, with how often.
    pub used: Vec<(String, usize)>,
    pub reasons: Vec<String>,
    pub atoms: usize,
    pub lins: usize,
}

#[allow(clippy::too_many_arguments)]
pub fn check(
    l: &Code,
    el: u64,
    r: &Code,
    er: u64,
    outs: &[usize],
    zone: u64,
    input: Option<u64>,
    pre: Option<crate::sigpre::SigPre>,
    lemmas: std::rc::Rc<Vec<crate::rules::Lemma>>,
    entry: EntryFacts,
) -> Verdict {
    let normal = std::env::var("REL_NO_NORMAL").is_err();
    let mut g = Graph {
        input,
        pre,
        lemmas,
        normal,
        entry,
        ..Default::default()
    };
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
            return Verdict {
                equal: false,
                used: vec![],
                reasons,
                atoms: g.atoms.len(),
                lins: g.lins.len(),
            };
        }
    };
    let (bv, ba) = bounds(&g, input);
    VBOUNDS.with(|bb| *bb.borrow_mut() = bv);
    // sweep only when the hash-consed values do not already agree
    let sp0 = g.atom(Atom::Entry(2));
    let (ol0, or0) = (outside(&g, &sl, sp0, zone), outside(&g, &sr, sp0, zone));
    let syntactic = outs.iter().all(|&q| sl.regs[q] == sr.regs[q]) && ol0 == or0;
    let sw = if syntactic {
        Sweep {
            rep: (0..g.lins.len() as V).collect(),
            proved: 0,
            refuted: 0,
        }
    } else {
        let sig = signatures(&g, input);
        // a sample on which the outputs differ: no proof will be found, so stop here (the
        // sample is a counterexample up to the atoms simulation does not interpret)
        let mut cex = Vec::new();
        for &q in outs {
            let (a, b) = (sl.regs[q], sr.regs[q]);
            if let Some(i) =
                (0..sig[a as usize].len()).find(|&i| sig[a as usize][i] != sig[b as usize][i])
            {
                cex.push(format!(
                    "register x{q} differs on random sample {i}: left {:#x} right {:#x}",
                    sig[a as usize][i], sig[b as usize][i]
                ));
            }
        }
        if ol0
            .iter()
            .map(|x| (x.0, x.1))
            .eq(or0.iter().map(|x| (x.0, x.1)))
        {
            for (a, b) in ol0.iter().zip(&or0) {
                let (x, y) = (a.2 as usize, b.2 as usize);
                if let Some(i) = (0..sig[x].len()).find(|&i| sig[x][i] != sig[y][i]) {
                    cex.push(format!(
                        "the store at {} differs on random sample {i}: left {:#x} right {:#x}",
                        show(&g, a.0, 2),
                        sig[x][i],
                        sig[y][i]
                    ));
                }
            }
        }
        if !cex.is_empty() {
            return Verdict {
                equal: false,
                used: vec![],
                reasons: cex,
                atoms: g.atoms.len(),
                lins: g.lins.len(),
            };
        }
        sweep(&g, &sig, &ba)
    };
    if std::env::var("REL_DEBUG").is_ok() {
        eprintln!("sweep: {} merged, {} refuted", sw.proved, sw.refuted);
    }
    let same = |x: V, y: V| sw.find(x) == sw.find(y);
    for &q in outs {
        if !same(sl.regs[q], sr.regs[q])
            && !smt_equal_frontier(&g, sl.regs[q], sr.regs[q], &ba, &sw)
        {
            reasons.push(format!(
                "register x{q} differs: left {} right {}",
                show(&g, sl.regs[q], 3),
                show(&g, sr.regs[q], 3)
            ));
        }
    }
    let sp = g.atom(Atom::Entry(2));
    let (ol, or) = (outside(&g, &sl, sp, zone), outside(&g, &sr, sp, zone));
    if ol.iter().map(|x| (x.0, x.1)).collect::<Vec<_>>()
        != or.iter().map(|x| (x.0, x.1)).collect::<Vec<_>>()
    {
        reasons.push(format!(
            "the stores outside the stack differ in their addresses: left {} right {}",
            ol.len(),
            or.len()
        ));
    } else {
        for (a, b) in ol.iter().zip(&or) {
            if !same(a.2, b.2) && std::env::var("REL_DEBUG_DIFF").is_ok() {
                diff(&g, a.2, b.2, 0);
            }
            if !same(a.2, b.2) && !smt_equal_frontier(&g, a.2, b.2, &ba, &sw) {
                reasons.push(format!(
                    "the store at {} differs: left {} right {}",
                    show(&g, a.0, 2),
                    show(&g, a.2, 3),
                    show(&g, b.2, 3)
                ));
            }
        }
    }
    let mut used: Vec<(String, usize)> = g.used.iter().map(|(k, v)| (k.clone(), *v)).collect();
    used.sort();
    Verdict {
        equal: reasons.is_empty(),
        used,
        reasons,
        atoms: g.atoms.len(),
        lins: g.lins.len(),
    }
}

thread_local! {
    static BOUNDS: std::cell::RefCell<HashMap<A, u128>> = std::cell::RefCell::new(HashMap::new());
    static VBOUNDS: std::cell::RefCell<HashMap<V, u128>> = std::cell::RefCell::new(HashMap::new());
}

/// Upper bounds of values (inclusive), from the bound of the input words (`Init` loads off an
/// argument register other than the output pointer is not distinguished: every initial load).
pub fn bounds(g: &Graph, _input: Option<u64>) -> (HashMap<V, u128>, HashMap<A, u128>) {
    let mut bv: HashMap<V, u128> = HashMap::new();
    let mut ba: HashMap<A, u128> = HashMap::new();
    const TOP: u128 = u64::MAX as u128;
    // atoms in creation order: operands come first
    for (i, at) in g.atoms.iter().enumerate() {
        let vb = |v: &V, bv: &HashMap<V, u128>| bv.get(v).copied().unwrap_or(TOP);
        let b = match at {
            Atom::Init(x, w, false) => g.init_bound(*x, *w).min((1u128 << (8 * w)) - 1),
            Atom::Op("mul", xs) => {
                let p = vb(&xs[0], &bv) * vb(&xs[1], &bv);
                if p <= TOP { p } else { TOP }
            }
            Atom::Op("mulhu", xs) => (vb(&xs[0], &bv) * vb(&xs[1], &bv)) >> 64,
            Atom::Op("and", xs) => vb(&xs[0], &bv).min(vb(&xs[1], &bv)),
            Atom::Op("or", xs) => {
                let m = vb(&xs[0], &bv).max(vb(&xs[1], &bv));
                if m == 0 {
                    0
                } else {
                    ((m + 1).next_power_of_two() - 1).min(TOP)
                }
            }
            Atom::OpK("srl", x, k) => vb(x, &bv) >> k,
            Atom::Ovf(es) => {
                let mut s: u128 = 0;
                for &(x, k) in es {
                    s += if x == A::MAX {
                        k as u128
                    } else {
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
    fn val(
        g: &Graph,
        v: V,
        defs: &mut Vec<String>,
        dv: &mut HashMap<V, String>,
        da: &mut HashMap<A, String>,
    ) -> String {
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
            if let Some(Atom::Entry(r)) = g.single_atom(v) {
                if let Some(&(lo, hi)) = g.entry.range.get(&r) {
                    defs.push(format!(
                        "(assert (and (bvsle {} {name}) (bvsle {name} {})))",
                        word(lo as u64),
                        word(hi as u64)
                    ));
                }
            }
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
            let t = if k == 1 {
                x
            } else {
                format!("(bvmul {} {x})", word(k))
            };
            e = format!("(bvadd {e} {t})");
        }
        let name = format!("v{v}");
        defs.push(format!("(define-fun {name} () (_ BitVec 64) {e})"));
        dv.insert(v, name.clone());
        name
    }
    fn atom(
        g: &Graph,
        at: A,
        defs: &mut Vec<String>,
        dv: &mut HashMap<V, String>,
        da: &mut HashMap<A, String>,
    ) -> String {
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
                        if k == 1 {
                            y
                        } else {
                            format!("(bvmul {} {y})", word(k))
                        }
                    };
                    sum = format!("(bvadd {sum} ((_ zero_extend 8) {w}))");
                }
                Some(format!("((_ zero_extend 56) ((_ extract 71 64) {sum}))"))
            }
            // products: one exact 128-bit product per pair of operands up to constant factors
            // (`mul (k1 u) (k2 w)` = low half of `k1 k2 (u w)` when `k1 u`, `k2 w` do not wrap)
            Atom::Op(n, xs) if xs.len() == 2 && matches!(*n, "mul" | "mulhu") => 'mularm: {
                let split = |x: V| -> (String, u128, u128) {
                    let l = g.get(x);
                    let bound_of = |a: A| {
                        BOUNDS
                            .with(|bb| bb.borrow().get(&a).copied())
                            .unwrap_or(u64::MAX as u128)
                    };
                    if l.c == 0 && l.t.len() == 1 {
                        let (u, k) = l.t[0];
                        let bu = bound_of(u);
                        if (k as u128).saturating_mul(bu) <= u64::MAX as u128 {
                            return (format!("a{u}"), k as u128, bu);
                        }
                    }
                    let bx = VBOUNDS
                        .with(|bb| bb.borrow().get(&x).copied())
                        .unwrap_or(u64::MAX as u128);
                    (format!("v{x}"), 1, bx)
                };
                let ((nu, k1, bu), (nw, k2, bw)) = (split(xs[0]), split(xs[1]));
                // the bases as SMT terms (their definitions emitted once)
                let tu = if nu.starts_with('a') {
                    atom(g, g.get(xs[0]).t[0].0, defs, dv, da)
                } else {
                    val(g, xs[0], defs, dv, da)
                };
                let tw = if nw.starts_with('a') {
                    atom(g, g.get(xs[1]).t[0].0, defs, dv, da)
                } else {
                    val(g, xs[1], defs, dv, da)
                };
                let _ = (nu, nw);
                let (ku, kw) = if tu <= tw { (tu, tw) } else { (tw, tu) };
                // k1 k2 = c 2^s, c odd: the exact value R = c u w, and the product is R << s (exact:
                // both operands fit, so their product is below 2^128) — slices, no multiplication
                let k = k1.checked_mul(k2).expect("factors below 2^64");
                let sh = k.trailing_zeros();
                let c = k >> sh;
                // R = prod_c(u, w), an uninterpreted function of the two operands (in a fixed
                // order, so it is commutative): equal operands give equal products, whatever terms
                // the two sides wrote them as, and no multiplication is bit-blasted
                let decl =
                    format!("(declare-fun prod_{c} ((_ BitVec 64) (_ BitVec 64)) (_ BitVec 128))");
                if !defs.contains(&decl) {
                    defs.push(decl);
                }
                let pname = format!(
                    "(prod_{c} (ite (bvult {ku} {kw}) {ku} {kw}) (ite (bvult {ku} {kw}) {kw} {ku}))"
                );
                let b = bu.saturating_mul(bw).saturating_mul(c);
                let fact = format!("(assert (bvule {pname} (_ bv{b} 128)))");
                if b < u128::MAX && !defs.contains(&fact) {
                    defs.push(fact);
                }
                // both operands sign-extended 32-bit values: the low word is their signed product,
                // within ±2^62 (exact; the high word is not used for them)
                let is_sext32 = |x: V| {
                    matches!(
                        g.single_atom(x),
                        Some(
                            Atom::OpK("sext" | "slliw" | "srliw" | "sraiw", _, _)
                                | Atom::Op("sllw" | "srlw" | "sraw" | "mulw", _)
                        )
                    ) && !matches!(g.single_atom(x), Some(Atom::OpK("sext", _, k)) if k != 32)
                };
                if c == 1
                    && sh == 0
                    && *n == "mul"
                    && is_sext32(xs[0])
                    && is_sext32(xs[1])
                    && std::env::var("REL_NO_EXACT_MUL32").is_err()
                {
                    // exact: the product of two sign-extended 32-bit values, a 32×32 multiplier
                    let (x0, x1) = (val(g, xs[0], defs, dv, da), val(g, xs[1], defs, dv, da));
                    break 'mularm Some(format!("(bvmul {x0} {x1})"));
                } else if c == 1 && sh == 0 && is_sext32(xs[0]) && is_sext32(xs[1]) {
                    let lo = format!("((_ extract 63 0) {pname})");
                    let (x0, x1) = (val(g, xs[0], defs, dv, da), val(g, xs[1], defs, dv, da));
                    // the sign: negative only when the operands have opposite signs, zero with a zero operand
                    let f = format!(
                        "(assert (and (bvsle #xc000000000000000 {lo}) (bvsle {lo} #x4000000000000000) \
                         (= (= {lo} {z}) (or (= {x0} {z}) (= {x1} {z}))) \
                         (= (bvslt {lo} {z}) (and (not (= {x0} {z})) (not (= {x1} {z})) (distinct (bvslt {x0} {z}) (bvslt {x1} {z}))))))",
                        z = word(0)
                    );
                    if !defs.contains(&f) {
                        defs.push(f);
                    }
                }
                let scaled = if sh == 0 {
                    pname
                } else {
                    format!("(bvshl {pname} (_ bv{sh} 128))")
                };
                Some(if *n == "mul" {
                    format!("((_ extract 63 0) {scaled})")
                } else {
                    format!("((_ extract 127 64) {scaled})")
                })
            }
            Atom::Op("ite", xs) => {
                let (c, a, b) = (
                    val(g, xs[0], defs, dv, da),
                    val(g, xs[1], defs, dv, da),
                    val(g, xs[2], defs, dv, da),
                );
                Some(format!("(ite (distinct {c} {}) {a} {b})", word(0)))
            }
            Atom::Op(n, xs)
                if xs.len() == 2
                    && matches!(
                        *n,
                        "eq" | "sll"
                            | "srl"
                            | "sra"
                            | "rol"
                            | "ror"
                            | "min"
                            | "max"
                            | "minu"
                            | "maxu"
                            | "sllw"
                            | "srlw"
                            | "sraw"
                            | "mulw"
                            | "andn"
                            | "orn"
                            | "xnor"
                    ) =>
            {
                let (a, b) = (val(g, xs[0], defs, dv, da), val(g, xs[1], defs, dv, da));
                let sx = |e: String| format!("((_ sign_extend 32) {e})");
                let lo = |e: &str| format!("((_ extract 31 0) {e})");
                Some(match *n {
                    "eq" => format!("(ite (= {a} {b}) {} {})", word(1), word(0)),
                    "sll" => format!("(bvshl {a} (bvand {b} {}))", word(63)),
                    "srl" => format!("(bvlshr {a} (bvand {b} {}))", word(63)),
                    "sra" => format!("(bvashr {a} (bvand {b} {}))", word(63)),
                    // rotations by shifts (a shift by 64 is 0 in SMT-LIB, so a rotation by 0 is a)
                    "rol" => format!(
                        "(let ((k (bvand {b} {m}))) (bvor (bvshl {a} k) (bvlshr {a} (bvsub {w} k))))",
                        m = word(63),
                        w = word(64)
                    ),
                    "ror" => format!(
                        "(let ((k (bvand {b} {m}))) (bvor (bvlshr {a} k) (bvshl {a} (bvsub {w} k))))",
                        m = word(63),
                        w = word(64)
                    ),
                    "min" => format!("(ite (bvslt {a} {b}) {a} {b})"),
                    "max" => format!("(ite (bvslt {a} {b}) {b} {a})"),
                    "minu" => format!("(ite (bvult {a} {b}) {a} {b})"),
                    "maxu" => format!("(ite (bvult {a} {b}) {b} {a})"),
                    "andn" => format!("(bvand {a} (bvnot {b}))"),
                    "orn" => format!("(bvor {a} (bvnot {b}))"),
                    "xnor" => format!("(bvnot (bvxor {a} {b}))"),
                    "sllw" => sx(format!("(bvshl {} (bvand {} #x0000001f))", lo(&a), lo(&b))),
                    "srlw" => sx(format!("(bvlshr {} (bvand {} #x0000001f))", lo(&a), lo(&b))),
                    "sraw" => sx(format!("(bvashr {} (bvand {} #x0000001f))", lo(&a), lo(&b))),
                    _ => sx(format!("(bvmul {} {})", lo(&a), lo(&b))), // mulw
                })
            }
            Atom::OpK(n, x, k) if matches!(*n, "slliw" | "srliw" | "sraiw") => {
                let y = val(g, *x, defs, dv, da);
                let op = match *n {
                    "slliw" => "bvshl",
                    "srliw" => "bvlshr",
                    _ => "bvashr",
                };
                Some(format!(
                    "((_ sign_extend 32) ({op} ((_ extract 31 0) {y}) (_ bv{k} 32)))"
                ))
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
        if let Atom::Entry(r) = &g.atoms[at as usize] {
            if let Some(&(lo, hi)) = g.entry.range.get(r) {
                defs.push(format!(
                    "(assert (and (bvsle {} {name}) (bvsle {name} {})))",
                    word(lo as u64),
                    word(hi as u64)
                ));
            }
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
    // the merges made so far, as assumptions, when they share atoms with the query: a merged
    // value may occur only flattened into a larger linear form, where its representative is
    // not seen
    // the entry facts given as SMT terms
    for fact in &g.entry.assume {
        for (r, name) in crate::infer::ABI.iter().enumerate() {
            let tok = format!("reg_{name}");
            if !fact.contains(&tok) || defs.iter().any(|d| d.contains(&format!("({tok} "))) {
                continue;
            }
            let t = match g.atom_ix.get(&Atom::Entry(r as u8)) {
                Some(&at) => atom(g, at, &mut defs, &mut done_v, &mut done_a),
                None => {
                    defs.push(format!("(declare-fun {tok}_free () (_ BitVec 64))"));
                    format!("{tok}_free")
                }
            };
            defs.push(format!("(define-fun {tok} () (_ BitVec 64) {t})"));
        }
        defs.push(format!("(assert {fact})"));
    }
    let rep: Vec<V> = FRONTIER.with(|f| f.borrow().1.clone());
    if !rep.is_empty() {
        let mut assumed = Vec::new();
        for v in 0..rep.len() {
            if rep[v] == v as V {
                continue;
            }
            let mut r = v as V;
            while rep[r as usize] != r {
                r = rep[r as usize];
            }
            let relevant = |w: V, da: &HashMap<A, String>| {
                g.get(w).t.iter().any(|(at, _)| da.contains_key(at))
            };
            if !(relevant(v as V, &done_a) || relevant(r, &done_a)) {
                continue;
            }
            // the value written out from its own terms (not mapped to its representative)
            let raw = |w: V,
                       defs: &mut Vec<String>,
                       dv: &mut HashMap<V, String>,
                       da: &mut HashMap<A, String>| {
                let l = g.get(w).clone();
                let mut e = word(l.c);
                for (at, k) in l.t {
                    let t = atom(g, at, defs, dv, da);
                    e = format!("(bvadd {e} (bvmul {} {t}))", word(k));
                }
                e
            };
            let ev = raw(v as V, &mut defs, &mut done_v, &mut done_a);
            let er = raw(r, &mut defs, &mut done_v, &mut done_a);
            assumed.push(format!("(assert (= {ev} {er}))"));
        }
        defs.extend(assumed);
    }
    let script = format!(
        "(set-logic QF_UFBV)\n{}\n(assert (distinct {x} {y}))\n(check-sat)\n",
        defs.join("\n")
    );
    if let Ok(dir) = std::env::var("REL_SMT_DUMP") {
        let _ = std::fs::write(format!("{dir}/q_{a}_{b}.smt2"), &script);
    }
    let z3 = std::env::var("REL_Z3").unwrap_or_else(|_| "z3".into());
    let out = std::process::Command::new(z3)
        .args([
            "-in",
            "-smt2",
            &format!("-T:{}", SMT_TIMEOUT.with(|c| c.get())),
        ])
        .stdin(std::process::Stdio::piped())
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::null())
        .spawn()
        .and_then(|mut c| {
            use std::io::Write;
            c.stdin.take().unwrap().write_all(script.as_bytes())?;
            c.wait_with_output()
        });
    let ans = match &out {
        Ok(o) => String::from_utf8_lossy(&o.stdout).trim().to_string(),
        Err(_) => String::new(),
    };
    SMT_LAST.with(|c| {
        c.set(match ans.as_str() {
            "unsat" => Smt::Unsat,
            "sat" => Smt::Sat,
            _ => Smt::Unknown,
        })
    });
    ans == "unsat"
}

/// Debugging: the parts in which two values differ (descending through a lone differing atom
/// of the same operation on both sides).
fn diff(g: &Graph, a: V, b: V, ind: usize) {
    let (la, lb) = (g.get(a), g.get(b));
    let only = |x: &Lin, y: &Lin| -> Vec<(A, u64)> {
        x.t.iter().filter(|t| !y.t.contains(t)).copied().collect()
    };
    let (oa, ob) = (only(la, lb), only(lb, la));
    let pad = " ".repeat(ind);
    eprintln!("{pad}diff: const {} vs {}", la.c as i64, lb.c as i64);
    for &(x, k) in &oa {
        eprintln!("{pad}  L {}*{}", k as i64, show_atom(g, x, 2));
    }
    for &(x, k) in &ob {
        eprintln!("{pad}  R {}*{}", k as i64, show_atom(g, x, 2));
    }
    if let ([(x, kx)], [(y, ky)]) = (oa.as_slice(), ob.as_slice()) {
        if kx == ky {
            match (&g.atoms[*x as usize], &g.atoms[*y as usize]) {
                (Atom::Op(n, xs), Atom::Op(m, ys)) if n == m && xs.len() == ys.len() => {
                    for (p, q) in xs.iter().zip(ys) {
                        if p != q {
                            diff(g, *p, *q, ind + 2);
                        }
                    }
                }
                (Atom::OpK(n, p, k1), Atom::OpK(m, q, k2)) if n == m && k1 == k2 => {
                    diff(g, *p, *q, ind + 2)
                }
                _ => {}
            }
        }
    }
}

/// A value, printed to some depth.
pub fn show(g: &Graph, v: V, depth: usize) -> String {
    let l = g.get(v);
    let mut parts: Vec<String> =
        l.t.iter()
            .map(|&(a, k)| {
                let s = show_atom(g, a, depth);
                if k == 1 {
                    s
                } else {
                    format!("{}*{s}", k as i64)
                }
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
        Atom::Ovf(e) => format!(
            "ovf{{{}}}",
            e.iter()
                .map(|&(a, k)| if a == A::MAX {
                    format!("{}", k as i64)
                } else if k == 1 {
                    show_atom(g, a, depth - 1)
                } else {
                    format!("{}*{}", k as i64, show_atom(g, a, depth - 1))
                })
                .collect::<Vec<_>>()
                .join(", ")
        ),
        Atom::Slt(x, y) => format!(
            "slt({}, {})",
            show(g, *x, depth - 1),
            show(g, *y, depth - 1)
        ),
        Atom::Op(n, xs) => format!(
            "{n}({})",
            xs.iter()
                .map(|x| show(g, *x, depth - 1))
                .collect::<Vec<_>>()
                .join(", ")
        ),
        Atom::OpK(n, x, k) => format!("{n}({}, {k})", show(g, *x, depth - 1)),
    }
}

// unused variants kept for completeness of the op sets
#[allow(dead_code)]
fn _ops(_: BrOp, _: UOp) {}

// ---------------------------------------------------------------- sweeping

fn return_val(x: u64) -> Option<u64> {
    Some(x)
}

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
        "mul" => Mul,
        "mulhu" => Mulhu,
        "mulh" => Mulh,
        "mulhsu" => Mulhsu,
        "and" => And,
        "or" => Or,
        "xor" => Xor,
        "sll" => Sll,
        "srl" => Srl,
        "sra" => Sra,
        "div" => Div,
        "divu" => Divu,
        "rem" => Rem,
        "remu" => Remu,
        "max" => Max,
        "maxu" => Maxu,
        "min" => Min,
        "minu" => Minu,
        "xnor" => Xnor,
        "andn" => Andn,
        "orn" => Orn,
        "rol" => Rol,
        "ror" => Ror,
        _ => return None,
    })
}

/// The concrete values of every value of the graph under one sample (entry registers and a
/// memory seed; initial words are below `bound` when one is given).
fn simulate(g: &Graph, regs: &[u64; 32], seed: u64, bound: Option<u64>) -> Vec<u64> {
    let mut va: Vec<Option<u64>> = vec![None; g.atoms.len()];
    let mut vv: Vec<Option<u64>> = vec![None; g.lins.len()];
    fn ev(
        g: &Graph,
        v: V,
        regs: &[u64; 32],
        seed: u64,
        bound: Option<u64>,
        va: &mut Vec<Option<u64>>,
        vv: &mut Vec<Option<u64>>,
    ) -> u64 {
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
    fn ea(
        g: &Graph,
        a: A,
        regs: &[u64; 32],
        seed: u64,
        bound: Option<u64>,
        va: &mut Vec<Option<u64>>,
        vv: &mut Vec<Option<u64>>,
    ) -> u64 {
        if let Some(x) = va[a as usize] {
            return x;
        }
        let at = g.atoms[a as usize].clone();
        let x = match at {
            Atom::Entry(r) => regs[r as usize],
            Atom::Init(addr, w, signed) => {
                let ad = ev(g, addr, regs, seed, bound, va, vv);
                let raw = mix(ad ^ seed);
                let _ = bound;
                let b = g.init_bound(addr, w);
                let raw = if b < u64::MAX as u128 {
                    raw % (b as u64 + 1)
                } else {
                    raw
                };
                let m = if w == 8 {
                    raw
                } else {
                    raw & ((1u64 << (8 * w)) - 1)
                };
                if signed && w < 8 {
                    (((m << (64 - 8 * w)) as i64) >> (64 - 8 * w)) as u64
                } else {
                    m
                }
            }
            Atom::Load(t, n, addr, _, _) => {
                mix(ev(g, addr, regs, seed, bound, va, vv) ^ seed ^ ((t as u64) << 40) ^ (n as u64))
            }
            Atom::Ovf(es) => {
                let mut s: u128 = 0;
                for (x, k) in es {
                    s += if x == A::MAX {
                        k as u128
                    } else {
                        k.wrapping_mul(ea(g, x, regs, seed, bound, va, vv)) as u128
                    };
                }
                (s >> 64) as u64
            }
            Atom::Slt(x, y) => {
                ((ev(g, x, regs, seed, bound, va, vv) as i64)
                    < (ev(g, y, regs, seed, bound, va, vv) as i64)) as u64
            }
            Atom::Op(n, xs) => {
                let a0 = ev(g, xs[0], regs, seed, bound, va, vv);
                let a1 = if xs.len() > 1 {
                    ev(g, xs[1], regs, seed, bound, va, vv)
                } else {
                    0
                };
                let sx = |v: u32| v as i32 as i64 as u64;
                match n {
                    "ite" => {
                        let a2 = ev(g, xs[2], regs, seed, bound, va, vv);
                        return_val(if a0 != 0 { a1 } else { a2 })
                    }
                    "eq" => return_val((a0 == a1) as u64),
                    "mulw" => return_val(sx((a0 as u32).wrapping_mul(a1 as u32))),
                    "sllw" => return_val(sx((a0 as u32) << (a1 & 31))),
                    "srlw" => return_val(sx((a0 as u32) >> (a1 & 31))),
                    "sraw" => return_val(sx(((a0 as i32) >> (a1 & 31)) as u32)),
                    _ => None,
                }
                .unwrap_or_else(|| match rop_of(n) {
                    Some(op) => crate::emu::rop_pub(op, a0, a1),
                    None => mix(a0 ^ a1.rotate_left(17) ^ seed ^ n.len() as u64),
                })
            }
            Atom::OpK(n, x, k) => {
                let y = ev(g, x, regs, seed, bound, va, vv);
                match n {
                    "srl" => y >> k,
                    "sra" => ((y as i64) >> k) as u64,
                    "ror" => y.rotate_right(k as u32),
                    "sext" => (((y << (64 - k)) as i64) >> (64 - k)) as u64,
                    "slliuw" => (y & 0xffff_ffff) << k,
                    "slliw" => ((y as u32) << k) as i32 as i64 as u64,
                    "srliw" => ((y as u32) >> k) as i32 as i64 as u64,
                    "sraiw" => ((y as i32) >> k) as i64 as u64,
                    _ => mix(y ^ k ^ seed ^ n.len() as u64),
                }
            }
        };
        va[a as usize] = Some(x);
        x
    }
    (0..g.lins.len() as V)
        .map(|v| ev(g, v, regs, seed, bound, &mut va, &mut vv))
        .collect()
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

/// The values of every value of the graph on 48 random samples (inputs within the bound).
pub fn signatures(g: &Graph, bound: Option<u64>) -> Vec<Vec<u64>> {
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
        for (&r, &(lo, hi)) in &g.entry.range {
            rng = mix(rng);
            let span = (hi as i128 - lo as i128 + 1) as u128;
            regs[r as usize] = (lo as i128 + (rng as u128 % span) as i128) as i64 as u64;
        }
        rng = mix(rng);
        let vals = simulate(g, &regs, rng, bound);
        for (s, x) in sig.iter_mut().zip(&vals) {
            s.push(*x);
        }
    }
    sig
}

/// Merge the values that random simulation cannot tell apart and an SMT query over their
/// differing parts shows equal (in creation order, so operands are merged first).
pub fn sweep(g: &Graph, sig: &[Vec<u64>], ba: &HashMap<A, u128>) -> Sweep {
    let n = g.lins.len();
    let mut sw = Sweep {
        rep: (0..n as V).collect(),
        proved: 0,
        refuted: 0,
    };
    let mut first: HashMap<&Vec<u64>, V> = HashMap::new();
    if std::env::var("REL_DEBUG_OR").is_ok() {
        for v in 0..n {
            if matches!(g.single_atom(v as V), Some(Atom::Op("or", _))) {
                let same: Vec<usize> = (0..n).filter(|&w| w != v && sig[w] == sig[v]).collect();
                eprintln!(
                    "or-value {v}: same signature as {same:?}; first samples {:x?}",
                    &sig[v][..3]
                );
            }
        }
    }
    let mut pending: Vec<(V, V)> = Vec::new();
    for (v, sv) in sig.iter().enumerate().take(n) {
        match first.get(sv) {
            None => {
                first.insert(sv, v as V);
            }
            Some(&u) => pending.push((u, v as V)),
        }
    }
    // rounds: a pair the solver could not decide is asked again once more values are merged
    // (its frontier then cuts closer); a counterexample drops it
    let mut timeout = 2;
    loop {
        SMT_TIMEOUT.with(|c| c.set(timeout));
        let mut progress = false;
        let mut left = Vec::new();
        for &(u, v) in &pending {
            let (ru, rv) = (sw.find(u), sw.find(v));
            if ru == rv {
                continue;
            }
            match smt_frontier(g, ru, rv, ba, &sw) {
                Smt::Unsat => {
                    if std::env::var("REL_DEBUG").is_ok() {
                        eprintln!(
                            "merged {ru} ~ {rv}:\n    {}\n    {}",
                            show(g, ru, 2),
                            show(g, rv, 2)
                        );
                    }
                    sw.rep[rv as usize] = ru;
                    sw.proved += 1;
                    progress = true;
                }
                Smt::Sat => {
                    sw.refuted += 1;
                    if std::env::var("REL_DEBUG").is_ok() {
                        eprintln!(
                            "refuted {ru} ~ {rv}:\n    {}\n    {}",
                            show(g, ru, 2),
                            show(g, rv, 2)
                        );
                    }
                }
                Smt::Unknown => left.push((u, v)),
            }
        }
        if std::env::var("REL_DEBUG").is_ok() {
            eprintln!(
                "sweep round (timeout {timeout}s): {} merged, {} undecided",
                sw.proved,
                left.len()
            );
        }
        pending = left;
        if pending.is_empty() {
            break;
        }
        let max: u32 = std::env::var("REL_SMT_MAX")
            .ok()
            .and_then(|x| x.parse().ok())
            .unwrap_or(16);
        if !progress {
            if timeout >= max {
                if std::env::var("REL_DEBUG").is_ok() {
                    for &(u, v) in &pending {
                        let (ru, rv) = (sw.find(u), sw.find(v));
                        let (mut ca, mut cb) = (Default::default(), Default::default());
                        cone(g, ru, &sw, &mut ca);
                        cone(g, rv, &sw, &mut cb);
                        eprintln!(
                            "undecided {ru} ~ {rv} (cones {} / {}):\n    {}\n    {}",
                            ca.len(),
                            cb.len(),
                            show(g, ru, 2),
                            show(g, rv, 2)
                        );
                    }
                }
                break;
            }
            timeout *= 2;
        }
    }
    SMT_TIMEOUT.with(|c| c.set(8));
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
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Smt {
    Unsat,
    Sat,
    Unknown,
}

thread_local! {
    static SMT_LAST: std::cell::Cell<Smt> = const { std::cell::Cell::new(Smt::Unknown) };
    static SMT_TIMEOUT: std::cell::Cell<u32> = const { std::cell::Cell::new(8) };
}

pub fn smt_equal_frontier(g: &Graph, a: V, b: V, ba: &HashMap<A, u128>, sw: &Sweep) -> bool {
    smt_frontier(g, a, b, ba, sw) == Smt::Unsat
}

/// The frontier query, then (on a counterexample, which the abstraction may have caused) the
/// query over the whole cones.
pub fn smt_frontier(g: &Graph, a: V, b: V, ba: &HashMap<A, u128>, sw: &Sweep) -> Smt {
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
    smt_equal(g, a, b, ba);
    let mut r = SMT_LAST.with(|c| c.get());
    if r == Smt::Sat {
        // the whole cones (with the merges): the frontier may have hidden a needed relation
        FRONTIER.with(|f| f.borrow_mut().0.clear());
        smt_equal(g, a, b, ba);
        r = SMT_LAST.with(|c| c.get());
    }
    FRONTIER.with(|f| *f.borrow_mut() = Default::default());
    r
}

thread_local! {
    /// While a frontier query runs: the values to keep abstract, and the merges.
    static FRONTIER: std::cell::RefCell<(std::collections::HashSet<V>, Vec<V>)> = Default::default();
}
