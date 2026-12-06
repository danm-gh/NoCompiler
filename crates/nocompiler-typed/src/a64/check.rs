//! The AArch64 checker: types every point of a function by the rules of the Lean checker
//! (lean/NoCompiler/A64/Check.lean), one for one, and records them for the export.
//!
//! The rules are the Lean ones so that the record this writes is the one `A64.Fn.check`
//! re-checks; this side adds the error messages and the joins. A type is the registers'
//! values modulo 2^64 (a register not listed is any word), facts, and the flags as the
//! operands of the last `adds`/`subs`. Fresh variables are numbered as the Lean rules number
//! them (`freshAt`), so the record's types and the Lean rules' agree variable for variable.

use super::parse::{AddSubOp, Addr, Cond, Ext, Func, Ins, Label, Program, SymOff, ValOp, XReg};
use crate::check::{CheckError, Rule};
use crate::formula::Formula;
use crate::isa::Reg;
use crate::lin::{Lin, Names, TWO64, Var};
use crate::point::Point;
use crate::presburger::{Verdict, prove};
use crate::sig::{self, CapKind, Scope, Sig, SigCap};
use crate::syntax::{FnKind, SInv};
use crate::target::Target;
use std::collections::{BTreeMap, BTreeSet};

/// The flags as the rules know them: those of `a − b` (`sub`) or `a + b`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Flags {
    pub sub: bool,
    pub a: Lin,
    pub b: Lin,
    /// The flags of a 32-bit operation: of the operands' low words.
    pub w32: bool,
}

impl Flags {
    /// The modulus of the flags' arithmetic (the Lean `Flags.modulus`).
    pub fn modulus(&self) -> i128 {
        if self.w32 { 1i128 << 32 } else { TWO64 }
    }
}

/// AArch64 uses sparse bindings and entry-SP-relative slots.
pub type Ty = Point<BTreeMap<u8, Lin>, Formula, A64Slots, HCap, A64Point>;

#[derive(Clone, Debug, PartialEq, Eq, Default)]
pub struct A64Slots {
    /// 8-byte words at `sp₀ + offset`.
    pub wide: BTreeMap<i64, Lin>,
    /// 4-byte words at `sp₀ + offset`, typed modulo 2^32.
    pub narrow: BTreeMap<i64, Lin>,
}

#[derive(Clone, Debug, PartialEq, Eq, Default)]
pub struct A64Point {
    pub flags: Option<Flags>,
    /// Low halves of v8–v15 that may differ from their entry values.
    pub vdirty: BTreeSet<u8>,
}

/// An own capability (the Lean `HCap`): its identity, the capability, the entry clause it came
/// from (`None` for one a callee gave).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HCap {
    pub id: usize,
    pub cap: SigCap,
    pub origin: Option<usize>,
}

/// A capability whose meaning depends on no token footprint: a byte range that is not a heap
/// unit (the Lean `isStatic`).
pub fn is_static(c: &SigCap) -> bool {
    matches!(&c.kind, CapKind::Bytes { heap, .. } if !heap)
}

/// The variables a capability mentions (the Lean `capVars`).
fn cap_vars(c: &SigCap) -> BTreeSet<Var> {
    let mut s = BTreeSet::new();
    c.guard.vars(&mut s);
    if let CapKind::Bytes {
        base,
        len,
        fields,
        u8s,
        ..
    } = &c.kind
    {
        s.extend(base.vars().chain(len.vars()));
        for e in fields.values().chain(u8s.values()) {
            s.extend(e.vars());
        }
    }
    s
}

/// The registers whose entry values are kept: x30, then x19 to x29 and sp (the Lean
/// `keptRegs` order).
pub const KEPT: [u8; 13] = [30, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31];

/// The registers a callee gives back unchanged: x19 to x29 and sp (the Lean `preservedRegs`).
pub const PRESERVED: [u8; 12] = [19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31];

/// The constant the entry constraint fixes `y` to (the Lean `Typed.Fn.pinned` on the exported
/// conjunction): the first conjunct `±y + c = 0`.
fn pinned(y: Var, p: &Formula) -> Option<i128> {
    match p {
        Formula::Eq(e) => {
            let one = |c: i128| e.terms.len() == 1 && e.terms.get(&y) == Some(&c);
            if one(1) {
                Some(-e.konst)
            } else if one(-1) {
                Some(e.konst)
            } else {
                None
            }
        }
        Formula::And(fs) => fs.iter().find_map(|q| pinned(y, q)),
        _ => None,
    }
}

/// A callee the call rule takes (the Lean `calleeOk`).
fn callee_ok(g: &Sig) -> Result<(), String> {
    // what the callee gives is not used: without tokens a given range lies in a taken one
    for b in g.borrow.iter().chain(&g.take) {
        let ok = b.guard == Formula::True
            && matches!(&b.kind, CapKind::Bytes { fields, u8s, heap, .. }
                if fields.is_empty() && u8s.is_empty() && !heap);
        if !ok {
            return Err("the callee borrows a token, a heap unit, a guarded range or fields (not in the AArch64 profile yet)".into());
        }
    }
    callee_rest(g)
}

/// What every callee needs of its registers and variables (the rest of `calleeOk` and
/// `tokCalleeOk`).
fn callee_rest(g: &Sig) -> Result<(), String> {
    if g.ins.iter().any(|(r, _)| r.0 == 30) {
        return Err("x30 is an argument".into());
    }
    let scoped = |e: &Lin| {
        e.vars()
            .all(|v| g.params.contains(&v) || g.out_vars.contains(&v))
    };
    for (r, e) in &g.outs {
        if KEPT.contains(&r.0) {
            return Err(format!(
                "{} is a result but a callee keeps it",
                Target::Aarch64.reg_name(*r)
            ));
        }
        if !scoped(e) {
            return Err(
                "an 'out' type mentions a variable that is not a parameter or an 'out' one".into(),
            );
        }
    }
    let mut pv = std::collections::BTreeSet::new();
    Formula::and(g.post.clone()).vars(&mut pv);
    if pv
        .iter()
        .any(|v| !g.params.contains(v) && !g.out_vars.contains(v))
    {
        return Err(
            "the exit constraint mentions a variable that is not a parameter or an 'out' one"
                .into(),
        );
    }
    let mut seen = std::collections::BTreeSet::new();
    if g.out_vars
        .iter()
        .any(|v| !seen.insert(*v) || g.params.contains(v))
    {
        return Err("the 'out' variables repeat or are parameters".into());
    }
    Ok(())
}

/// A callee whose clauses are tokens or heap units: one the call on own capabilities takes.
fn tok_callee(g: &Sig) -> bool {
    let heap = |c: &SigCap| matches!(&c.kind, CapKind::Bytes { heap: true, .. });
    g.borrow
        .iter()
        .any(|b| matches!(b.kind, CapKind::Token(_)) || heap(b))
        || g.take
            .iter()
            .chain(&g.give)
            .any(|c| heap(c) || matches!(c.kind, CapKind::Token(_)))
}

/// A callee on own capabilities (the Lean `tokCalleeOk`): at most one borrowed token
/// (unguarded), whole heap units taken (unguarded, `rw`, without fields), `rw` byte ranges
/// given without fields (heap units only with the allocator's token borrowed).
fn tok_callee_ok(g: &Sig) -> Result<(), String> {
    if g.borrow.len() > 1 {
        return Err("a callee on own capabilities borrows at most one token".into());
    }
    for b in &g.borrow {
        if b.guard != Formula::True || !matches!(b.kind, CapKind::Token(_)) {
            return Err("a callee on own capabilities borrows only unguarded tokens".into());
        }
    }
    let bare = |c: &SigCap| {
        matches!(&c.kind, CapKind::Bytes { fields, u8s, mode, .. }
            if fields.is_empty() && u8s.is_empty() && *mode == crate::syntax::Mode::Rw)
    };
    for t in &g.take {
        let ok = t.guard == Formula::True
            && bare(t)
            && matches!(&t.kind, CapKind::Bytes { heap: true, .. });
        if !ok {
            return Err("a callee on own capabilities takes only whole heap units (unguarded, rw, without fields)".into());
        }
    }
    let heap_tok = g
        .borrow
        .iter()
        .any(|b| matches!(&b.kind, CapKind::Token(t) if t == "Heap"));
    for c in &g.give {
        let scoped = cap_vars(c)
            .iter()
            .all(|v| g.params.contains(v) || g.out_vars.contains(v));
        let heap = matches!(&c.kind, CapKind::Bytes { heap: true, .. });
        if !scoped || !bare(c) || (heap && !heap_tok) {
            return Err("a callee on own capabilities gives rw byte ranges without fields, heap units only with Heap borrowed".into());
        }
    }
    callee_rest(g)
}

/// The callee's parameters (the Lean `callInst`): the register its `in` clause types by the
/// parameter alone, the constant its entry constraint fixes, or the length of the own heap unit a
/// `take` clause names by its base (`unitArg`). `Err`: the first one with none.
fn call_inst(s: &Ty, g: &Sig) -> Result<BTreeMap<Var, Lin>, Var> {
    let pre = Formula::and(g.pre.clone());
    let arg0 = |y: Var| -> Option<Lin> {
        match g.ins.iter().find(|(_, e)| e.as_var() == Some(y)) {
            Some((r, _)) => s.regs.get(&r.0).cloned(),
            None => pinned(y, &pre).map(Lin::konst),
        }
    };
    let th0: BTreeMap<Var, Lin> = g
        .params
        .iter()
        .filter_map(|y| arg0(*y).map(|v| (*y, v)))
        .collect();
    let unit = |y: Var| -> Option<Lin> {
        g.take.iter().find_map(|c| match &c.kind {
            CapKind::Bytes {
                base,
                len,
                heap: true,
                ..
            } if len.as_var() == Some(y) => {
                let b = base.subst_all(&th0)?;
                s.caps.iter().find_map(|d| match &d.cap.kind {
                    CapKind::Bytes {
                        base: ub,
                        len: ul,
                        heap: true,
                        ..
                    } if *ub == b => Some(ul.clone()),
                    _ => None,
                })
            }
            _ => None,
        })
    };
    let mut th = BTreeMap::new();
    for y in &g.params {
        let Some(v) = arg0(*y).or_else(|| unit(*y)) else {
            return Err(*y);
        };
        th.entry(*y).or_insert(v);
    }
    Ok(th)
}

/// The first identity above every held one's (the Lean `nextId`).
fn next_id(n_entry: usize, s: &Ty) -> usize {
    (s.caps.iter().map(|d| d.id).max().unwrap_or(0) + 1).max(n_entry)
}

/// A callee's capability renamed by `rho` (the Lean `Cap.subst`).
fn subst_cap(c: &SigCap, rho: &BTreeMap<Var, Lin>) -> Option<SigCap> {
    let guard = c.guard.map_lin(&mut |e| e.subst_all(rho))?;
    let kind = match &c.kind {
        CapKind::Token(t) => CapKind::Token(t.clone()),
        CapKind::Bytes {
            base,
            len,
            mode,
            heap,
            fields,
            u8s,
        } => CapKind::Bytes {
            base: base.subst_all(rho)?,
            len: len.subst_all(rho)?,
            mode: *mode,
            heap: *heap,
            fields: fields
                .iter()
                .map(|(o, e)| Some((*o, e.subst_all(rho)?)))
                .collect::<Option<_>>()?,
            u8s: u8s
                .iter()
                .map(|(o, e)| Some((*o, e.subst_all(rho)?)))
                .collect::<Option<_>>()?,
        },
    };
    Some(SigCap {
        guard,
        kind,
        out_fields: None,
    })
}

#[derive(Clone, Debug)]
pub struct Loop {
    pub head: usize,
    pub last: usize,
    pub vars: Vec<Var>,
    pub meas: Lin,
}

/// A checked function: what the export needs.
#[derive(Clone, Debug)]
pub struct FnResult {
    pub name: String,
    pub kind: FnKind,
    pub sig: Option<Sig>,
    pub error: Option<CheckError>,
    pub types: Vec<Option<Ty>>,
    pub reg_var: Vec<(u8, Var)>,
    pub loops: Vec<Loop>,
    pub fresh: u32,
    pub nqueries: usize,
    pub micros: u128,
    /// The functions its `bl`s call, in the order of their first call.
    pub callees: Vec<String>,
    /// The callees of each `blr`, by its index.
    pub blrs: Vec<(usize, Vec<String>)>,
    /// The order τ of the points (natural loops); empty when it is the address order.
    pub tau: Vec<usize>,
    /// The variable of the entry low half of each of v8 to v15 (when the function writes one).
    pub v_var: Vec<(u8, Var)>,
}

pub struct Report {
    pub global: Vec<CheckError>,
    pub funcs: Vec<FnResult>,
    pub names: Names,
    /// The signature of every function a call may go to (a safe one's with its static data).
    pub callees: BTreeMap<String, Sig>,
}

impl Report {
    pub fn ok(&self) -> bool {
        self.global.is_empty() && self.funcs.iter().all(|f| f.error.is_none())
    }
}

type F<T> = Result<T, CheckError>;

fn lin_max(e: &Lin) -> u32 {
    e.vars().map(|v| v.0).max().unwrap_or(0)
}

fn formula_max(f: &Formula) -> u32 {
    let mut s = std::collections::BTreeSet::new();
    f.vars(&mut s);
    s.into_iter().map(|v| v.0).max().unwrap_or(0)
}

impl Ty {
    /// As the Lean `Ty.maxVar`.
    fn max_var(&self) -> u32 {
        let r = self.regs.values().map(lin_max).max().unwrap_or(0);
        let f = self.facts.iter().map(formula_max).max().unwrap_or(0);
        let g = self
            .extra
            .flags
            .as_ref()
            .map(|fl| lin_max(&fl.a).max(lin_max(&fl.b)))
            .unwrap_or(0);
        let sl = self.slots.wide.values().map(lin_max).max().unwrap_or(0);
        let sl4 = self.slots.narrow.values().map(lin_max).max().unwrap_or(0);
        let o = self
            .caps
            .iter()
            .flat_map(|c| cap_vars(&c.cap))
            .map(|v| v.0)
            .max()
            .unwrap_or(0);
        r.max(f).max(g).max(sl).max(sl4).max(o)
    }
}

struct Ck<'a> {
    names: &'a mut Names,
    sig: &'a Sig,
    f: &'a Func,
    caps: Vec<SigCap>,
    fresh: u32,
    nqueries: usize,
    st: &'a Statics,
    /// The variable of the entry sp.
    sp0: Var,
    /// The signature of each function a `bl` may call.
    callees: &'a BTreeMap<String, Sig>,
    /// The entry values of the kept registers.
    reg_var: Vec<(u8, Var)>,
    /// The callee of each `blr`, by its index.
    blr_targets: BTreeMap<usize, String>,
    /// The entry low halves of v8 to v15 (the Lean `Fn.vVar`).
    v_var: BTreeMap<u8, Var>,
}

/// The data symbols a function uses (as RISC-V's I30/I32): the variable for each symbol's
/// address, the low 12 bits of each `sym+off` the code takes (`:lo12:`; a literal with the
/// linked image, else a variable), and the facts on them, true at every point.
#[derive(Clone, Debug, Default)]
pub struct Statics {
    pub sym_var: BTreeMap<String, Var>,
    pub lo: BTreeMap<SymOff, Lin>,
    /// On the symbols' addresses (also in the signature's `pre`).
    pub sym_facts: Vec<Formula>,
    /// On the `:lo12:` variables (without the image).
    pub lo_facts: Vec<Formula>,
    /// The address of each function the code takes (`adrp`/`add :lo12:` of a function with a
    /// signature, for `blr`): the image's, else a symbol of its own.
    pub fn_addr: BTreeMap<String, Lin>,
}

fn eqmod0(e: &Lin) -> Formula {
    Formula::Dvd(TWO64, e.clone())
}

impl Ck<'_> {
    fn err<T>(&self, rule: Rule, line: usize, msg: impl Into<String>) -> F<T> {
        Err(CheckError {
            rule,
            line,
            msg: msg.into(),
            callee: None,
        })
    }

    fn show(&self, e: &Lin) -> String {
        e.display(self.names).to_string()
    }

    /// The capabilities held at a type: the static ones, then the own ones (the Lean
    /// `f.caps ++ S.own`).
    fn held(&self, s: &Ty) -> Vec<SigCap> {
        self.caps
            .iter()
            .filter(|c| is_static(c))
            .cloned()
            .chain(s.caps.iter().map(|c| c.cap.clone()))
            .collect()
    }

    /// The hypotheses of a query: the facts, and what each capability gives (as `STy.hyps`).
    fn hyps(&self, s: &Ty) -> Vec<Formula> {
        let mut h = s.facts.clone();
        for c in self.held(s) {
            if let CapKind::Bytes { base, len, .. } = &c.kind {
                let body = Formula::and(vec![
                    Formula::Ge(base.clone()),
                    Formula::Ge(len.clone()),
                    Formula::le(&base.add(len).unwrap_or_default(), &Lin::konst(TWO64))
                        .unwrap_or(Formula::False),
                ]);
                h.push(Formula::or(vec![Formula::negate(c.guard.clone()), body]));
            }
        }
        h
    }

    fn ent(&mut self, s: &Ty, goal: &Formula) -> bool {
        self.nqueries += 1;
        if s.facts.contains(goal) || *goal == Formula::True {
            return true;
        }
        prove(&self.hyps(s), goal) == Verdict::Proved
    }

    fn ent_eqmod(&mut self, s: &Ty, a: &Lin, b: &Lin) -> bool {
        a == b || a.sub(b).is_some_and(|d| self.ent(s, &eqmod0(&d)))
    }

    /// As the Lean `freshAt`.
    fn fresh_at(&mut self, s: &Ty) -> Var {
        let v = self.fresh.max(s.max_var() + 1);
        while self.names.len() as u32 <= v {
            self.names.fresh("x");
        }
        Var(v)
    }

    fn read(&self, s: &Ty, r: XReg) -> Option<Lin> {
        match r {
            XReg::Zr => Some(Lin::konst(0)),
            _ => r.num().and_then(|n| s.regs.get(&n).cloned()),
        }
    }

    /// Write `e` to `rd`; xzr drops it; sp is not written by these rules.
    fn write(&self, s: &Ty, rd: XReg, e: Lin, line: usize) -> F<Ty> {
        match rd {
            XReg::Zr => Ok(s.clone()),
            XReg::X(n) => {
                let mut t = s.clone();
                t.regs.insert(n, e);
                Ok(t)
            }
            XReg::Sp => {
                let _ = line;
                let mut t = s.clone();
                t.regs.insert(31, e);
                Ok(t)
            }
        }
    }

    fn write_any(&mut self, s: &Ty, rd: XReg, x: Var, line: usize) -> F<Ty> {
        let mut t = self.write(s, rd, Lin::var(x), line)?;
        if rd != XReg::Zr {
            t.facts
                .insert(0, Formula::lt(&Lin::var(x), &Lin::konst(TWO64)).unwrap());
            t.facts.insert(0, Formula::Ge(Lin::var(x)));
        }
        Ok(t)
    }

    /// The type after writing to `rd` a value below 2^32 congruent to `e` modulo 2^32 (the Lean
    /// `write32`).
    fn write32(&self, s: &Ty, rd: XReg, x: Var, e: &Lin, line: usize) -> F<Ty> {
        // as the Lean `write32`: the facts even when `rd` is the zero register (`cmp w…`)
        let mut t = self.write(s, rd, Lin::var(x), line)?;
        let w = 1i128 << 32;
        t.facts
            .insert(0, Formula::Dvd(w, e.sub(&Lin::var(x)).unwrap_or_default()));
        t.facts
            .insert(0, Formula::lt(&Lin::var(x), &Lin::konst(w)).unwrap());
        t.facts.insert(0, Formula::Ge(Lin::var(x)));
        Ok(t)
    }

    #[allow(clippy::too_many_arguments)]
    fn add_sub(
        &mut self,
        s: &Ty,
        op: AddSubOp,
        rd: XReg,
        a: Option<Lin>,
        b: Option<Lin>,
        w32: bool,
        line: usize,
    ) -> F<Ty> {
        match (a, b) {
            (Some(a), Some(b)) => {
                let ovf = || CheckError {
                    rule: Rule::Syntax,
                    line,
                    msg: "overflow in an index expression".into(),
                    callee: None,
                };
                let res = if op.is_sub() { a.sub(&b) } else { a.add(&b) }.ok_or_else(ovf)?;
                let mut t = if w32 {
                    let x = self.fresh_at(s);
                    self.write32(s, rd, x, &res, line)?
                } else {
                    self.write(s, rd, res, line)?
                };
                if op.sets_flags() {
                    t.extra.flags = Some(Flags {
                        sub: op.is_sub(),
                        a,
                        b,
                        w32,
                    });
                }
                Ok(t)
            }
            _ => {
                let x = self.fresh_at(s);
                let mut t = self.write_any(s, rd, x, line)?;
                if op.sets_flags() {
                    t.extra.flags = None;
                }
                Ok(t)
            }
        }
    }

    fn target(&self, l: &Label) -> usize {
        match l {
            Label::Local(i) => *i,
            Label::Name(_) => unreachable!("labels are resolved by the parser"),
        }
    }

    /// The successors of point `k` and the types there (the Lean `succs`), or the return.
    fn step(&mut self, k: usize, s: &Ty) -> F<Option<Vec<(usize, Ty)>>> {
        let p = &self.f.instrs[k];
        let line = p.line;
        let next = k + 1;
        Ok(Some(match &p.ins {
            Ins::Mov { rd, rm, w32 } => match self.read(s, *rm) {
                Some(e) if *w32 => {
                    let x = self.fresh_at(s);
                    vec![(next, self.write32(s, *rd, x, &e, line)?)]
                }
                Some(e) => vec![(next, self.write(s, *rd, e, line)?)],
                None => {
                    let x = self.fresh_at(s);
                    vec![(next, self.write_any(s, *rd, x, line)?)]
                }
            },
            Ins::AddSubReg {
                op,
                rd,
                rn,
                rm,
                lsl,
                w32,
            } => {
                let a = self.read(s, *rn);
                let b = self.read(s, *rm).and_then(|b| b.scale(1i128 << lsl));
                vec![(next, self.add_sub(s, *op, *rd, a, b, *w32, line)?)]
            }
            Ins::AddSubImm {
                op,
                rd,
                rn,
                imm,
                sh,
                w32,
            } => {
                if *rd == XReg::Sp && (*w32 || op.sets_flags()) {
                    return self.err(
                        Rule::StackShape,
                        line,
                        "sp is written only by add/sub of an immediate",
                    );
                }
                let a = self.read(s, *rn);
                let b = Some(Lin::konst(if *sh {
                    *imm as i128 * 4096
                } else {
                    *imm as i128
                }));
                vec![(next, self.add_sub(s, *op, *rd, a, b, *w32, line)?)]
            }
            Ins::Cbz {
                nz,
                rt,
                target,
                w32,
            } => {
                let j = self.target(target);
                match self.read(s, *rt) {
                    Some(e) => {
                        // the register at the instruction's width is zero
                        let z = Formula::Dvd(if *w32 { 1i128 << 32 } else { TWO64 }, e);
                        let (taken, fall) = if *nz {
                            (Formula::negate(z.clone()), z)
                        } else {
                            (z.clone(), Formula::negate(z))
                        };
                        let mut st = s.clone();
                        st.facts.insert(0, taken);
                        let mut sf = s.clone();
                        sf.facts.insert(0, fall);
                        vec![(j, st), (next, sf)]
                    }
                    None => vec![(j, s.clone()), (next, s.clone())],
                }
            }
            Ins::BCond { cond, target } => {
                let j = self.target(target);
                let info = match &s.extra.flags {
                    Some(fl) => self.cond_info(s, fl, *cond),
                    None => None,
                };
                match info {
                    Some((ds, p)) => {
                        let mut st = s.clone();
                        let mut sf = s.clone();
                        let mut taken = ds.clone();
                        taken.push(p.clone());
                        let mut fall = ds;
                        fall.push(Formula::negate(p));
                        st.facts.splice(0..0, taken);
                        sf.facts.splice(0..0, fall);
                        vec![(j, st), (next, sf)]
                    }
                    None => vec![(j, s.clone()), (next, s.clone())],
                }
            }
            Ins::Tbz {
                nz,
                rt,
                bit,
                target,
            } => {
                let j = self.target(target);
                match self.read(s, *rt) {
                    Some(e) => {
                        // bit `bit` is 0 exactly when `e` modulo 2^(bit+1), a fresh `x`, is
                        // below 2^bit (Lean `succs`, `.tbz`)
                        let x = self.fresh_at(s);
                        let vx = Lin::var(x);
                        let m = 1i128 << (bit + 1);
                        let ds = vec![
                            Formula::Ge(vx.clone()),
                            Formula::lt(&vx, &Lin::konst(m)).unwrap(),
                            Formula::Dvd(m, e.sub(&vx).unwrap_or_default()),
                        ];
                        let z = Formula::lt(&vx, &Lin::konst(1i128 << bit)).unwrap();
                        let (pt, pf) = if *nz {
                            (Formula::negate(z.clone()), z)
                        } else {
                            (z.clone(), Formula::negate(z))
                        };
                        let mut st = s.clone();
                        let mut sf = s.clone();
                        let mut taken = ds.clone();
                        taken.push(pt);
                        let mut fall = ds;
                        fall.push(pf);
                        st.facts.splice(0..0, taken);
                        sf.facts.splice(0..0, fall);
                        vec![(j, st), (next, sf)]
                    }
                    None => vec![(j, s.clone()), (next, s.clone())],
                }
            }
            Ins::B { target } => vec![(self.target(target), s.clone())],
            Ins::Ldr { .. } | Ins::Str { .. } => {
                let (rt, addr, bytes, signed, store) = match &p.ins {
                    Ins::Ldr {
                        rt,
                        addr,
                        bytes,
                        signed,
                    } => (rt, addr, bytes, signed, false),
                    Ins::Str { rt, addr, bytes } => (rt, addr, bytes, &false, true),
                    _ => unreachable!(),
                };
                let unfollowed = || {
                    self.err(
                        Rule::MemBounds,
                        line,
                        "a load address with an extended 32-bit index is not followed yet",
                    )
                };
                let base = match addr {
                    Addr::Offset(b, _)
                    | Addr::Pre(b, _)
                    | Addr::Post(b, _)
                    | Addr::Reg(b, _, _)
                    | Addr::RegW(b, _, _, _)
                    | Addr::Lo12(b, _) => *b,
                    Addr::RegExt => return unfollowed(),
                };
                if base == XReg::Zr {
                    return self.err(Rule::MemBounds, line, "an access through the zero register");
                }
                let Some(b) = self.read(s, base) else {
                    return self.err(
                        Rule::MemBounds,
                        line,
                        format!("the base register {} has no known value", base.name()),
                    );
                };
                // (address, written-back base)
                let mut idx_facts = Vec::new();
                let (ea, wb) = match addr.clone() {
                    Addr::Offset(_, o) => (b.add_const(o as i128).unwrap_or_default(), None),
                    Addr::Pre(_, o) => {
                        let m = b.add_const(o as i128).unwrap_or_default();
                        (m.clone(), Some(m))
                    }
                    Addr::Post(_, o) => {
                        (b.clone(), Some(b.add_const(o as i128).unwrap_or_default()))
                    }
                    Addr::Reg(_, ix, k) => match self.read(s, ix) {
                        Some(i) => (
                            b.add(&i.scale(1i128 << k).unwrap_or_default())
                                .unwrap_or_default(),
                            None,
                        ),
                        None => {
                            return self.err(
                                Rule::MemBounds,
                                line,
                                format!("the index register {} has no known value", ix.name()),
                            );
                        }
                    },
                    Addr::RegW(_, ix, ext, k) => {
                        let Some(i) = self.read(s, ix) else {
                            return self.err(
                                Rule::MemBounds,
                                line,
                                format!("the index register {} has no known value", ix.name()),
                            );
                        };
                        // the index's low word, extended: a fresh `y` (Lean's `ldrAddr`)
                        let y = self.fresh_at(s);
                        let w = 1i128 << 32;
                        let lo = match ext {
                            Ext::Uxtw => 0,
                            Ext::Sxtw => -(1i128 << 31),
                        };
                        let yv = Lin::var(y);
                        idx_facts = vec![
                            Formula::Ge(yv.add_const(-lo).unwrap_or_default()),
                            Formula::lt(&yv, &Lin::konst(lo + w)).unwrap(),
                            Formula::Dvd(w, i.sub(&yv).unwrap_or_default()),
                        ];
                        (
                            b.add(&yv.scale(1i128 << k).unwrap_or_default())
                                .unwrap_or_default(),
                            None,
                        )
                    }
                    Addr::Lo12(_, at) => match self.st.lo.get(&at) {
                        Some(lo) => (b.add(lo).unwrap_or_default(), None),
                        None => {
                            return self.err(
                                Rule::StaticData,
                                line,
                                format!(":lo12:{} names no data symbol of this file", at.sym),
                            );
                        }
                    },
                    Addr::RegExt => return unfollowed(),
                };
                // the index's facts first (Lean: `S.addFacts ds`)
                let s_orig = s.clone();
                let mut s_idx = s.clone();
                for (n, p) in idx_facts.into_iter().enumerate() {
                    s_idx.facts.insert(n, p);
                }
                let s = &s_idx;
                let in_stack = self.stack_for(s, &ea, *bytes as i128);
                if base == XReg::Sp {
                    let spe = s.regs.get(&31).cloned().unwrap_or_default();
                    if !self.ent(s, &Formula::Dvd(16, spe)) {
                        return self.err(
                            Rule::StackShape,
                            line,
                            "an access through sp needs sp 16-byte aligned",
                        );
                    }
                }
                if store {
                    if !self.fieldless() {
                        return self.err(
                            Rule::Profile,
                            line,
                            "a store with a capability whose validity reads memory (fields, tokens) is not in the AArch64 profile yet",
                        );
                    }
                    if !in_stack && !self.cap_for_w(s, &ea, *bytes as i128) {
                        return self.err(
                            Rule::MemBounds,
                            line,
                            format!(
                                "the {bytes} bytes at {} are not inside a held writable capability",
                                self.show(&ea)
                            ),
                        );
                    }
                } else if !in_stack && !self.cap_for(s, &ea, *bytes as i128) {
                    return self.err(
                        Rule::MemBounds,
                        line,
                        format!(
                            "the {bytes} bytes at {} are not inside a held capability",
                            self.show(&ea)
                        ),
                    );
                }
                if wb.is_some() && *rt == base {
                    // pre- or post-index: the write-back and the load would both write it
                    return self.err(
                        Rule::Profile,
                        line,
                        "an access with write-back of its own base register is unpredictable",
                    );
                }
                let s1 = match wb {
                    Some(m) => self.write(s, base, m, line)?,
                    None => s.clone(),
                };
                if store {
                    let mut s2 = s1;
                    if in_stack {
                        let v = self.read(&s_orig, *rt);
                        s2.slots.wide = self.slots_after(s, &ea, *bytes as i64, v.clone());
                        s2.slots.narrow = self.slots4_after(s, &ea, *bytes as i64, v);
                    }
                    return Ok(Some(vec![(next, s2)]));
                }
                // a whole 8-byte slot: its value
                if in_stack
                    && *bytes == 8
                    && !*signed
                    && let Some(c) = self.off_of(&ea)
                    && let Some(v) = s.slots.wide.get(&c).cloned()
                {
                    return Ok(Some(vec![(next, self.write(&s1, *rt, v, line)?)]));
                }
                // a 4-byte slot: zero-extended (`ldr w`) or sign-extended (`ldrsw`)
                if in_stack
                    && *bytes == 4
                    && let Some(c) = self.off_of(&ea)
                    && let Some(v) = s.slots.narrow.get(&c).cloned()
                {
                    let x = self.fresh_at(s);
                    if *signed {
                        let vx = Lin::var(x);
                        let mut t = self.write(&s1, *rt, vx.clone(), line)?;
                        let m = 1i128 << 32;
                        t.facts.splice(
                            0..0,
                            [
                                Formula::Ge(vx.add_const(m / 2).unwrap()),
                                Formula::lt(&vx, &Lin::konst(m / 2)).unwrap(),
                                Formula::Dvd(m, v.sub(&vx).unwrap_or_default()),
                            ],
                        );
                        return Ok(Some(vec![(next, t)]));
                    }
                    return Ok(Some(vec![(next, self.write32(&s1, *rt, x, &v, line)?)]));
                }
                let x = self.fresh_at(s);
                let bound = if *signed {
                    TWO64
                } else {
                    1i128 << (8 * *bytes as u32)
                };
                let mut t = self.write(&s1, *rt, Lin::var(x), line)?;
                t.facts
                    .insert(0, Formula::lt(&Lin::var(x), &Lin::konst(bound)).unwrap());
                t.facts.insert(0, Formula::Ge(Lin::var(x)));
                vec![(next, t)]
            }
            Ins::Ret { rn } => {
                if *rn != XReg::X(30) {
                    return self.err(
                        Rule::RetPreserved,
                        line,
                        format!("ret through {}: a return goes through x30", rn.name()),
                    );
                }
                return Ok(None);
            }
            Ins::Dp { rd, flags } => {
                if *rd == XReg::Sp {
                    return self.err(
                        Rule::StackShape,
                        line,
                        "sp is written only by frame rules, which the AArch64 profile does not have yet",
                    );
                }
                let x = self.fresh_at(s);
                let mut t = self.write_any(s, *rd, x, line)?;
                if *flags {
                    t.extra.flags = None;
                }
                vec![(next, t)]
            }
            Ins::Val { rd, op } => {
                if *rd == XReg::Sp {
                    return self.err(
                        Rule::StackShape,
                        line,
                        "sp is written only by frame rules, which the AArch64 profile does not have yet",
                    );
                }
                match self.val_info(s, *rd, op) {
                    Some((ds, e)) => {
                        let mut t = self.write(s, *rd, e, line)?;
                        for (n, p) in ds.into_iter().enumerate() {
                            t.facts.insert(n, p);
                        }
                        vec![(next, t)]
                    }
                    None => {
                        let x = self.fresh_at(s);
                        vec![(next, self.write_any(s, *rd, x, line)?)]
                    }
                }
            }
            Ins::Pair {
                load,
                rt1,
                rt2,
                addr,
                w32,
            } => {
                // the Lean `pairMemSuccs` (through a held capability), else `pairSuccs` (a pair
                // of x registers through the stack, each word a slot)
                let (base, off, pre, post) = match *addr {
                    Addr::Offset(b, o) => (b, o, false, false),
                    Addr::Pre(b, o) => (b, o, true, false),
                    Addr::Post(b, o) => (b, o, false, true),
                    _ => unreachable!("the parser makes only these"),
                };
                if base == XReg::Zr {
                    return self.err(Rule::MemBounds, line, "an access through the zero register");
                }
                let Some(b) = self.read(s, base) else {
                    return self.err(
                        Rule::MemBounds,
                        line,
                        format!("the base register {} has no known value", base.name()),
                    );
                };
                let m = b.add_const(off as i128).unwrap_or_default();
                let (ea, wb) = if pre {
                    (m.clone(), Some(m))
                } else if post {
                    (b.clone(), Some(m))
                } else {
                    (m, None)
                };
                if base == XReg::Sp {
                    let spe = s.regs.get(&31).cloned().unwrap_or_default();
                    if !self.ent(s, &Formula::Dvd(16, spe)) {
                        return self.err(
                            Rule::StackShape,
                            line,
                            "an access through sp needs sp 16-byte aligned",
                        );
                    }
                }
                if wb.is_some() && (*rt1 == base || *rt2 == base) {
                    return self.err(
                        Rule::Profile,
                        line,
                        "an access with write-back of its own base register is unpredictable",
                    );
                }
                // through a held capability: two accesses of the width inside one capability
                let nb: i128 = if *w32 { 4 } else { 8 };
                let held = if *load {
                    self.cap_for(s, &ea, 2 * nb)
                } else {
                    self.cap_for_w(s, &ea, 2 * nb)
                };
                if held {
                    let t0 = match &wb {
                        Some(w) => self.write(s, base, w.clone(), line)?,
                        None => s.clone(),
                    };
                    if !*load {
                        if !self.fieldless() {
                            return self.err(
                                Rule::Profile,
                                line,
                                "a store with a capability whose validity reads memory (fields, tokens) is not in the AArch64 profile yet",
                            );
                        }
                        return Ok(Some(vec![(next, t0)]));
                    }
                    if rt1 == rt2 {
                        return self.err(Rule::Profile, line, "ldp into one register twice");
                    }
                    if *rt1 == XReg::Zr || *rt2 == XReg::Zr {
                        return self.err(Rule::Profile, line, "ldp into the zero register");
                    }
                    // each word a fresh value below 2^(8·bytes) (Lean `writeBelow`)
                    let bound = 1i128 << (8 * nb);
                    let x1 = self.fresh_at(s);
                    let mut t1 = self.write(&t0, *rt1, Lin::var(x1), line)?;
                    t1.facts
                        .insert(0, Formula::lt(&Lin::var(x1), &Lin::konst(bound)).unwrap());
                    t1.facts.insert(0, Formula::Ge(Lin::var(x1)));
                    let x2 = self.fresh_at(&t1);
                    let mut t2 = self.write(&t1, *rt2, Lin::var(x2), line)?;
                    t2.facts
                        .insert(0, Formula::lt(&Lin::var(x2), &Lin::konst(bound)).unwrap());
                    t2.facts.insert(0, Formula::Ge(Lin::var(x2)));
                    return Ok(Some(vec![(next, t2)]));
                }
                if *w32 && self.stack_for(s, &ea, 8) {
                    return self.err(
                        Rule::StackShape,
                        line,
                        "a pair of w registers through the stack is not followed (4-byte slots by str/ldr only)",
                    );
                }
                if *w32 || !self.stack_for(s, &ea, 16) {
                    let what = if *load { "held" } else { "held writable" };
                    return self.err(
                        Rule::MemBounds,
                        line,
                        format!(
                            "the pair's {} bytes at {} are not inside a {what} capability or the stack",
                            2 * nb,
                            self.show(&ea),
                        ),
                    );
                }
                let ea8 = ea.add_const(8).unwrap_or_default();
                if !*load {
                    if !self.fieldless() {
                        return self.err(
                            Rule::Profile,
                            line,
                            "a store with a capability whose validity reads memory (fields, tokens) is not in the AArch64 profile yet",
                        );
                    }
                    let sl1 = self.slots_after(s, &ea, 8, self.read(s, *rt1));
                    let mut s1 = s.clone();
                    s1.slots.wide = sl1;
                    let sl2 = self.slots_after(&s1, &ea8, 8, self.read(s, *rt2));
                    let mut t = match wb {
                        Some(w) => self.write(s, base, w, line)?,
                        None => s.clone(),
                    };
                    t.slots.wide = sl2;
                    t.slots.narrow = self.slots4_after(s, &ea, 16, None);
                    vec![(next, t)]
                } else {
                    if rt1 == rt2 {
                        return self.err(Rule::Profile, line, "ldp into one register twice");
                    }
                    let a = self.off_of(&ea).and_then(|c| s.slots.wide.get(&c).cloned());
                    let b2 = self
                        .off_of(&ea8)
                        .and_then(|c| s.slots.wide.get(&c).cloned());
                    let (Some(a), Some(b2)) = (a, b2) else {
                        return self.err(
                            Rule::StackShape,
                            line,
                            format!(
                                "ldp from {}: the stack words there are not known (only saved registers are reloaded by pairs)",
                                self.show(&ea)
                            ),
                        );
                    };
                    let t0 = match wb {
                        Some(w) => self.write(s, base, w, line)?,
                        None => s.clone(),
                    };
                    let t1 = self.write(&t0, *rt1, a, line)?;
                    vec![(next, self.write(&t1, *rt2, b2, line)?)]
                }
            }
            Ins::Nop => vec![(next, s.clone())],
            Ins::Svc { imm } => return self.svc(k, s, *imm, line),
            Ins::Sel {
                rd,
                rn,
                rm,
                cond,
                inc,
                w32,
            } => {
                // the Lean `selSuccs`: a fresh `y` after the condition's two representatives
                let (a, b) = (self.read(s, *rn), self.read(s, *rm));
                let info = match &s.extra.flags {
                    Some(fl) => {
                        let fl = fl.clone();
                        self.cond_info(s, &fl, *cond)
                    }
                    None => None,
                };
                match (info, a, b) {
                    (Some((ds, p)), Some(a), Some(b)) => {
                        let x = self.fresh_at(s);
                        let y = Var(x.0 + 2);
                        while self.names.len() as u32 <= y.0 {
                            self.names.fresh("x");
                        }
                        let vy = Lin::var(y);
                        let m = if *w32 { 1i128 << 32 } else { TWO64 };
                        let b2 = if *inc { b.add_const(1) } else { Some(b) };
                        let (Some(da), Some(db)) = (vy.sub(&a), b2.and_then(|b| vy.sub(&b))) else {
                            return self.err(Rule::Syntax, line, "overflow in an index expression");
                        };
                        let sel = Formula::or(vec![
                            Formula::and(vec![p.clone(), Formula::Dvd(m, da)]),
                            Formula::and(vec![Formula::negate(p), Formula::Dvd(m, db)]),
                        ]);
                        let mut t = self.write(s, *rd, vy.clone(), line)?;
                        let mut fs = ds;
                        fs.push(Formula::Ge(vy.clone()));
                        fs.push(Formula::lt(&vy, &Lin::konst(m)).unwrap());
                        fs.push(sel);
                        t.facts.splice(0..0, fs);
                        vec![(next, t)]
                    }
                    _ => {
                        let x = self.fresh_at(s);
                        vec![(next, self.write_any(s, *rd, x, line)?)]
                    }
                }
            }
            Ins::Bl { callee } => vec![(next, self.call(k, s, callee, line, false)?)],
            Ins::Blr { rn } => {
                // the register holds a function's address the code took (the Lean `blrOk`)
                let e = self.read(s, *rn);
                let callee = e.as_ref().and_then(|e| {
                    self.st
                        .fn_addr
                        .iter()
                        .find(|(_, a)| *a == e)
                        .map(|(n, _)| n.clone())
                });
                let Some(callee) = callee else {
                    return self.err(
                        Rule::CallSig,
                        line,
                        format!(
                            "blr {}: the register does not hold the address of a function with a signature",
                            Target::Aarch64.reg_name(Reg(rn.num().unwrap_or(31)))
                        ),
                    );
                };
                self.blr_targets.insert(k, callee.clone());
                vec![(next, self.call(k, s, &callee, line, false)?)]
            }
            Ins::TailCall { callee } => {
                // the frame given back, then the callee's exit is ours (the Lean `tailOk`)
                let rv = self.reg_var.clone();
                ret_kept(self, s, &rv, line)?;
                let t = self.call(k, s, callee, line, true)?;
                ret_out(self, &t, line)?;
                vec![]
            }
            Ins::Adr { rd, at, page } => {
                // a data symbol's address (`adr`) or its 4 KiB page (`adrp`): ℓ + off − lo
                let base = match self.st.sym_var.get(&at.sym) {
                    Some(v) => Some(Lin::var(*v)),
                    None => self.st.fn_addr.get(&at.sym).cloned(),
                };
                let v = match base {
                    Some(b) => {
                        let a = b.add_const(at.off as i128);
                        match (page, self.st.lo.get(at)) {
                            (false, _) => a,
                            (true, Some(lo)) => a.and_then(|a| a.sub(lo)),
                            (true, None) => None,
                        }
                    }
                    None => None,
                };
                match v {
                    Some(v) => vec![(next, self.write(s, *rd, v, line)?)],
                    None => {
                        let x = self.fresh_at(s);
                        vec![(next, self.write_any(s, *rd, x, line)?)]
                    }
                }
            }
            Ins::AddLo12 { rd, rn, at } => {
                let Some(lo) = self.st.lo.get(at).cloned() else {
                    return self.err(
                        Rule::StaticData,
                        line,
                        format!(":lo12:{} names no data symbol of this file", at.sym),
                    );
                };
                match self.read(s, *rn).and_then(|e| e.add(&lo)) {
                    Some(v) => vec![(next, self.write(s, *rd, v, line)?)],
                    None => {
                        let x = self.fresh_at(s);
                        vec![(next, self.write_any(s, *rd, x, line)?)]
                    }
                }
            }
            Ins::CondCmp => {
                let mut t = s.clone();
                t.extra.flags = None;
                vec![(next, t)]
            }
            // the Lean `simdSuccs`: the general register an unknown word, the flags forgotten
            // after a compare, a written one of v8 to v15 marked
            Ins::Simd { gpr, vd, flags } => {
                let mut s0 = s.clone();
                if let Some(n) = vd
                    && (8..16).contains(n)
                {
                    s0.extra.vdirty.insert(*n);
                }
                let mut t = match gpr {
                    Some(r) => {
                        let x = self.fresh_at(&s0);
                        self.write_any(&s0, *r, x, line)?
                    }
                    None => s0,
                };
                if *flags {
                    t.extra.flags = None;
                }
                vec![(next, t)]
            }
            // the Lean `simdMemSuccs`
            Ins::SimdMem {
                load,
                vts,
                bytes,
                addr,
                multi,
            } => {
                let n = *bytes as i128 * vts.len() as i128;
                let (base, ea, wb) = match addr {
                    Addr::Offset(b, o) | Addr::Pre(b, o) | Addr::Post(b, o) => {
                        let Some(bv) = self.read(s, *b) else {
                            return self.err(
                                Rule::MemBounds,
                                line,
                                format!("the base register {} has no known value", b.name()),
                            );
                        };
                        let m = bv.add_const(*o as i128).unwrap_or_default();
                        match addr {
                            Addr::Offset(..) => (*b, m, None),
                            Addr::Pre(..) => (*b, m.clone(), Some(m)),
                            _ => (*b, bv, Some(m)),
                        }
                    }
                    Addr::Reg(b, ix, k) => match (self.read(s, *b), self.read(s, *ix)) {
                        (Some(bv), Some(iv)) => (
                            *b,
                            bv.add(&iv.scale(1i128 << *k).unwrap_or_default())
                                .unwrap_or_default(),
                            None,
                        ),
                        _ => {
                            return self.err(
                                Rule::MemBounds,
                                line,
                                "a vector access whose base or index has no known value",
                            );
                        }
                    },
                    _ => {
                        return self.err(
                            Rule::Profile,
                            line,
                            "this addressing form of a vector load or store is not followed yet",
                        );
                    }
                };
                if base == XReg::Zr {
                    return self.err(Rule::MemBounds, line, "an access through the zero register");
                }
                if base == XReg::Sp {
                    let spe = s.regs.get(&31).cloned().unwrap_or_default();
                    if !self.ent(s, &Formula::Dvd(16, spe)) {
                        return self.err(
                            Rule::StackShape,
                            line,
                            "an access through sp needs sp 16-byte aligned",
                        );
                    }
                }
                let mut t = s.clone();
                if *load {
                    if !self.cap_for(s, &ea, n) && !self.stack_for(s, &ea, n) {
                        return self.err(
                            Rule::MemBounds,
                            line,
                            format!(
                                "the {n} bytes at {} are not inside a held capability or the stack",
                                self.show(&ea)
                            ),
                        );
                    }
                    // each register as the Lean `vLoad` (`ld1`: `markVs`)
                    for (i, vt) in vts.iter().enumerate() {
                        let ei = ea.add_const(i as i128 * *bytes as i128).unwrap_or_default();
                        if !*multi && self.v_back(&t, *bytes, *vt, &ei) {
                            t.extra.vdirty.remove(vt);
                        } else if (8..16).contains(vt) {
                            t.extra.vdirty.insert(*vt);
                        }
                    }
                } else if self.cap_for_w(s, &ea, n) && self.fieldless() {
                } else if *bytes == 8 && !*multi && self.stack_for(s, &ea, n) && self.fieldless() {
                    // d registers in the stack (the Lean `dStore`): 8-byte slots, one of v8 to
                    // v15 still holding its entry low half saved as its variable
                    let saved: Vec<Option<Lin>> = vts.iter().map(|v| self.v_saved(s, *v)).collect();
                    for (i, v) in saved.into_iter().enumerate() {
                        let ei = ea.add_const(8 * i as i128).unwrap_or_default();
                        let sl = self.slots_after(&t, &ei, 8, v);
                        let sl4 = self.slots4_after(&t, &ei, 8, None);
                        t.slots.wide = sl;
                        t.slots.narrow = sl4;
                    }
                } else if !self.fieldless() {
                    return self.err(
                        Rule::Profile,
                        line,
                        "a store with a capability whose validity reads memory (fields, tokens) is not in the AArch64 profile yet",
                    );
                } else {
                    return self.err(
                        Rule::MemBounds,
                        line,
                        format!(
                            "the {n} bytes at {} are not inside a held writable capability (of vector stores to the stack only d registers, by str/stp, are followed)",
                            self.show(&ea)
                        ),
                    );
                }
                let t = match wb {
                    Some(w) => self.write(&t, base, w, line)?,
                    None => t,
                };
                vec![(next, t)]
            }
            Ins::Other { mnemonic } => {
                return self.err(
                    Rule::Profile,
                    line,
                    format!("'{mnemonic}' is not in the AArch64 profile yet"),
                );
            }
        }))
    }

    /// The facts on fresh `x` (and `x + 1`) and the written expression of a value instruction
    /// (the Lean `valInfo`); `None`: an unknown word.
    fn val_info(&mut self, s: &Ty, rd: XReg, op: &ValOp) -> Option<(Vec<Formula>, Lin)> {
        let x = self.fresh_at(s);
        let y = Var(x.0 + 1);
        let vx = Lin::var(x);
        let vy = Lin::var(y);
        // `v` is `e` modulo 2^len, in [0, 2^len) (Lean `lowFacts`, `urepT`)
        let low = |v: &Lin, len: u32, e: &Lin| -> Option<Vec<Formula>> {
            let m = 1i128 << len;
            Some(vec![
                Formula::Ge(v.clone()),
                Formula::lt(v, &Lin::konst(m))?,
                Formula::Dvd(m, e.sub(v)?),
            ])
        };
        // `y` is `u` shifted right by `r` (Lean `shrFacts`)
        let shr = |u: &Lin, y: &Lin, r: u32| -> Option<Vec<Formula>> {
            let p = 1i128 << r;
            let yp = y.scale(p)?;
            Some(vec![
                Formula::le(&yp, u)?,
                Formula::lt(u, &yp.add_const(p)?)?,
            ])
        };
        let two = |v: &mut Self| {
            while v.names.len() as u32 <= y.0 {
                v.names.fresh("x");
            }
        };
        match *op {
            ValOp::Const(v) => Some((vec![], Lin::konst(v as i128))),
            ValOp::Movk { imm, hw, w32 } => {
                let c = self.read(s, rd)?.as_const()?;
                let old = c.rem_euclid(1i128 << 64) as u64;
                let old = if w32 { old & 0xffff_ffff } else { old };
                let sh = (imm as u64).checked_shl(hw).unwrap_or(0);
                let clear = !(0xffffu64.checked_shl(hw).unwrap_or(0));
                let r = (old & clear) | sh;
                let r = if w32 { r & 0xffff_ffff } else { r };
                Some((vec![], Lin::konst(r as i128)))
            }
            ValOp::Bitfield {
                rn,
                signed,
                w32,
                immr,
                imms,
            } => {
                let e = self.read(s, rn)?;
                let n: u32 = if w32 { 32 } else { 64 };
                if immr >= n || imms >= n {
                    return None;
                }
                if signed {
                    // `asr` at 64 bits only
                    if w32 || imms != 63 {
                        return None;
                    }
                    if immr == 0 {
                        return Some((vec![], e));
                    }
                    two(self);
                    let m = 1i128 << 64;
                    let mut ds = vec![
                        Formula::le(&Lin::konst(-(m / 2)), &vx)?,
                        Formula::lt(&vx, &Lin::konst(m / 2))?,
                        Formula::Dvd(m, e.sub(&vx)?),
                    ];
                    ds.extend(shr(&vx, &vy, immr)?);
                    return Some((ds, vy));
                }
                if imms + 1 == n {
                    // `lsr #immr`
                    if immr == 0 {
                        return if w32 {
                            Some((low(&vx, 32, &e)?, vx))
                        } else {
                            Some((vec![], e))
                        };
                    }
                    two(self);
                    let mut ds = low(&vx, n, &e)?;
                    ds.extend(shr(&vx, &vy, immr)?);
                    Some((ds, vy))
                } else if imms + 1 == immr {
                    // `lsl #(n − immr)`
                    let sh = e.scale(1i128 << (n - immr))?;
                    if w32 {
                        Some((low(&vx, 32, &sh)?, vx))
                    } else {
                        Some((vec![], sh))
                    }
                } else if immr <= imms {
                    // `ubfx`
                    if immr == 0 {
                        Some((low(&vx, imms + 1, &e)?, vx))
                    } else {
                        let ds = vec![
                            Formula::Ge(vx.clone()),
                            Formula::lt(&vx, &Lin::konst(1i128 << (imms + 1 - immr)))?,
                        ];
                        Some((ds, vx))
                    }
                } else {
                    // `ubfiz`
                    Some((low(&vx, imms + 1, &e)?, vx.scale(1i128 << (n - immr))?))
                }
            }
            ValOp::AndImm { rn, mask, w32 } => {
                let e = self.read(s, rn)?;
                let n: u32 = if w32 { 32 } else { 64 };
                let m = if w32 { mask & 0xffff_ffff } else { mask } as u128;
                if (m + 1).is_power_of_two() {
                    let len = (m + 1).trailing_zeros();
                    return Some((low(&vx, len, &e)?, vx));
                }
                // a run of ones 2^j − 2^k: `e` modulo 2^j rounded down to a multiple of 2^k
                // (Lean `runMask`, `alignFacts`)
                if m == 0 {
                    return None;
                }
                let lowbit = m & m.wrapping_neg();
                let k = lowbit.trailing_zeros();
                if !(m + lowbit).is_power_of_two() {
                    return None;
                }
                let j = (m + lowbit).trailing_zeros();
                if j > n {
                    return None;
                }
                two(self);
                let p = 1i128 << k;
                let mut ds = low(&vx, j, &e)?;
                ds.extend([
                    Formula::Dvd(p, vy.clone()),
                    Formula::le(&vy, &vx)?,
                    Formula::lt(&vx, &vy.add_const(p)?)?,
                ]);
                Some((ds, vy))
            }
            // the Lean `valInfo` `orn rd, xzr, rm`: −1 − e
            ValOp::Not { rm } => {
                let e = self.read(s, rm)?;
                Some((vec![], Lin::konst(-1).sub(&e)?))
            }
            ValOp::Madd {
                rn,
                rm,
                ra,
                sub,
                w32,
            } => {
                let (a, b, c) = (self.read(s, rn)?, self.read(s, rm)?, self.read(s, ra)?);
                let p = match (a.as_const(), b.as_const()) {
                    (Some(k), _) => b.scale(k)?,
                    (None, Some(k)) => a.scale(k)?,
                    _ => return None,
                };
                let r = if sub { c.sub(&p)? } else { c.add(&p)? };
                if w32 {
                    Some((low(&vx, 32, &r)?, vx))
                } else {
                    Some((vec![], r))
                }
            }
        }
    }

    /// What a condition says about the flags (the Lean `condInfo`): representatives of the
    /// operands as fresh variables `x` and `x + 1` (unsigned or signed), and the comparison.
    fn cond_info(&mut self, s: &Ty, fl: &Flags, cond: Cond) -> Option<(Vec<Formula>, Formula)> {
        let m = fl.modulus();
        let z = if fl.sub {
            Formula::Dvd(m, fl.a.sub(&fl.b)?)
        } else {
            Formula::Dvd(m, fl.a.add(&fl.b)?)
        };
        match cond {
            Cond::Eq => return Some((vec![], z)),
            Cond::Ne => return Some((vec![], Formula::negate(z))),
            _ => {}
        }
        let x = self.fresh_at(s);
        let y = Var(x.0 + 1);
        while self.names.len() as u32 <= y.0 {
            self.names.fresh("x");
        }
        let (vx, vy) = (Lin::var(x), Lin::var(y));
        let rep = |v: &Lin, e: &Lin, signed: bool| -> Vec<Formula> {
            let (lo, hi) = if signed { (-(m / 2), m / 2) } else { (0, m) };
            vec![
                Formula::le(&Lin::konst(lo), v).unwrap(),
                Formula::lt(v, &Lin::konst(hi)).unwrap(),
                Formula::Dvd(m, e.sub(v).unwrap_or_default()),
            ]
        };
        let signed = matches!(cond, Cond::Ge | Cond::Lt | Cond::Gt | Cond::Le);
        let unsigned = matches!(cond, Cond::Cs | Cond::Cc | Cond::Hi | Cond::Ls);
        if !signed && !unsigned {
            return None;
        }
        let mut ds = rep(&vx, &fl.a, signed);
        ds.extend(rep(&vy, &fl.b, signed));
        let p = if fl.sub {
            match cond {
                Cond::Cs | Cond::Ge => Formula::le(&vy, &vx),
                Cond::Cc | Cond::Lt => Formula::lt(&vx, &vy),
                Cond::Hi | Cond::Gt => Formula::lt(&vy, &vx),
                _ => Formula::le(&vx, &vy),
            }?
        } else {
            // after `a + b`: the carry out of the unsigned sum, the sign of the signed sum
            let sum = vx.add(&vy)?;
            let mk = Lin::konst(m);
            let zero = Lin::konst(0);
            match cond {
                Cond::Cs => Formula::le(&mk, &sum),
                Cond::Cc => Formula::lt(&sum, &mk),
                Cond::Hi => Formula::lt(&mk, &sum),
                Cond::Ls => Formula::le(&sum, &mk),
                Cond::Ge => Formula::le(&zero, &sum),
                Cond::Lt => Formula::lt(&sum, &zero),
                Cond::Gt => Formula::lt(&zero, &sum),
                _ => Formula::le(&sum, &zero),
            }?
        };
        Some((ds, p))
    }
    /// A d register loaded from a stack slot holding its entry low half (the Lean `vBack`).
    fn v_back(&mut self, s: &Ty, bytes: u8, vt: u8, e: &Lin) -> bool {
        let (Some(x), Some(c)) = (self.v_var.get(&vt).copied(), self.off_of(e)) else {
            return false;
        };
        let Some(v) = s.slots.wide.get(&c).cloned() else {
            return false;
        };
        bytes == 8 && self.stack_for(s, e, 8) && self.ent_eqmod(s, &v, &Lin::var(x))
    }

    /// What a store of d register `vt` leaves in its slot: its entry variable while it holds
    /// its entry low half (the Lean `vSaved`).
    fn v_saved(&self, s: &Ty, vt: u8) -> Option<Lin> {
        if !(8..16).contains(&vt) || s.extra.vdirty.contains(&vt) {
            return None;
        }
        self.v_var.get(&vt).map(|x| Lin::var(*x))
    }

    /// The `n` bytes at `e` lie in the stack `[sp₀ − stack, sp₀)` (the Lean `stackFor`).
    fn stack_for(&mut self, s: &Ty, e: &Lin, n: i128) -> bool {
        let sp0 = Lin::var(self.sp0);
        let lo = sp0.add_const(-self.sig.stack).unwrap_or_default();
        let hi = e.add_const(n).unwrap_or_default();
        self.ent(s, &Formula::le(&lo, e).unwrap_or(Formula::False))
            && self.ent(s, &Formula::le(&hi, &sp0).unwrap_or(Formula::False))
    }

    /// `e` is `sp₀ + c` (the Lean `offOf`).
    fn off_of(&self, e: &Lin) -> Option<i64> {
        e.sub(&Lin::var(self.sp0))?
            .as_const()
            .and_then(|c| i64::try_from(c).ok())
    }

    /// The 4-byte slots after a store of `n` bytes of `v` at `e` (the Lean `slots4After`).
    fn slots4_after(&self, s: &Ty, e: &Lin, n: i64, v: Option<Lin>) -> BTreeMap<i64, Lin> {
        let Some(c) = self.off_of(e) else {
            return BTreeMap::new();
        };
        let mut kept: BTreeMap<i64, Lin> = s
            .slots
            .narrow
            .iter()
            .filter(|(p, _)| **p + 4 <= c || c + n <= **p)
            .map(|(p, e)| (*p, e.clone()))
            .collect();
        if let Some(v) = v
            && n == 4
        {
            kept.insert(c, v);
        }
        kept
    }

    /// The slots after a store of `n` bytes of `v` at `e` (the Lean `slotsAfter`).
    fn slots_after(&self, s: &Ty, e: &Lin, n: i64, v: Option<Lin>) -> BTreeMap<i64, Lin> {
        let Some(c) = self.off_of(e) else {
            return BTreeMap::new();
        };
        let mut kept: BTreeMap<i64, Lin> = s
            .slots
            .wide
            .iter()
            .filter(|(p, _)| **p + 8 <= c || c + n <= **p)
            .map(|(p, e)| (*p, e.clone()))
            .collect();
        if let Some(v) = v
            && n == 8
        {
            kept.insert(c, v);
        }
        kept
    }

    /// The capabilities' validity reads no memory (bytes without fields, no tokens): stores
    /// keep them valid (the Lean `fieldless`).
    fn fieldless(&self) -> bool {
        self.caps
            .iter()
            .filter(|c| is_static(c))
            .all(|c| match &c.kind {
                CapKind::Bytes { fields, u8s, .. } => fields.is_empty() && u8s.is_empty(),
                CapKind::Token(_) => false,
            })
    }

    /// `svc #0` at point `k` (the Lean `svcOk` under the Linux AArch64 model, Env.lean): x8 a
    /// known call number; exit (93) and exit_group (94) end the run; read (63) and write (64)
    /// need their buffer (x1, x2 bytes) in a held capability, writable for read, and give x0 a
    /// fresh value: an error −e (1 ≤ e ≤ 4095) or a count 0 ≤ r ≤ min(n, 0x7ffff000), at least 1
    /// for a write of n ≥ 1 bytes.
    fn svc(&mut self, k: usize, s: &Ty, imm: u16, line: usize) -> F<Option<Vec<(usize, Ty)>>> {
        if imm != 0 {
            return self.err(
                Rule::Profile,
                line,
                format!("svc #{imm}: only svc #0 is a system call"),
            );
        }
        let Some(num) = s.regs.get(&8).and_then(|e| e.as_const()) else {
            return self.err(
                Rule::Syscall,
                line,
                "svc: the system call number in x8 is not a known constant",
            );
        };
        let write = match num {
            93 | 94 => return Ok(Some(vec![])),
            63 => false,
            64 => true,
            _ => {
                return self.err(
                    Rule::Syscall,
                    line,
                    format!("svc: system call {num} is not in the Linux model (read 63, write 64, exit 93, exit_group 94)"),
                );
            }
        };
        let what = if write { "write" } else { "read" };
        if k + 1 >= self.f.instrs.len() {
            return self.err(
                Rule::Cfg,
                line,
                "a returning system call as the last instruction",
            );
        }
        let (Some(b), Some(n)) = (s.regs.get(&1).cloned(), s.regs.get(&2).cloned()) else {
            return self.err(
                Rule::Syscall,
                line,
                format!("{what}: the buffer (x1) and its length (x2) must be known"),
            );
        };
        let ovf = || CheckError {
            rule: Rule::Syntax,
            line,
            msg: "overflow in an index expression".into(),
            callee: None,
        };
        let inrange = Formula::and(vec![
            Formula::Ge(n.clone()),
            Formula::lt(&n, &Lin::konst(TWO64)).ok_or_else(ovf)?,
        ]);
        if !self.ent(s, &inrange) {
            return self.err(
                Rule::Syscall,
                line,
                format!("{what}: 0 ≤ x2 < 2^64 does not follow"),
            );
        }
        // read writes its buffer: no capability whose validity reads memory may be held
        if !write && !self.fieldless() {
            return self.err(
                Rule::Profile,
                line,
                "read with a capability whose validity reads memory (fields, tokens) is not in the AArch64 profile yet",
            );
        }
        let end = b.add(&n).ok_or_else(ovf)?;
        let held = self.held(s);
        let mut ok = false;
        for c in &held {
            let CapKind::Bytes {
                base, len, mode, ..
            } = &c.kind
            else {
                continue;
            };
            if !write && *mode != crate::syntax::Mode::Rw {
                continue;
            }
            let hi = base.add(len).ok_or_else(ovf)?;
            if self.ent(s, &c.guard)
                && self.ent(s, &Formula::le(base, &b).ok_or_else(ovf)?)
                && self.ent(s, &Formula::le(&end, &hi).ok_or_else(ovf)?)
            {
                ok = true;
                break;
            }
        }
        if !ok {
            return self.err(
                Rule::MemBounds,
                line,
                format!(
                    "{what}: the buffer [{}, {} + {}) is not inside a held{} capability",
                    self.show(&b),
                    self.show(&b),
                    self.show(&n),
                    if write { "" } else { " rw" }
                ),
            );
        }
        // the type after it (the Lean `svcAfter`): x0 a fresh value with the result constraint
        let x = Lin::var(self.fresh_at(s));
        let err = Formula::and(vec![
            Formula::le(&Lin::konst(-4095), &x).ok_or_else(ovf)?,
            Formula::le(&x, &Lin::konst(-1)).ok_or_else(ovf)?,
        ]);
        let mut count = vec![
            Formula::Ge(x.clone()),
            Formula::le(&x, &n).ok_or_else(ovf)?,
            Formula::le(&x, &Lin::konst(0x7ffff000)).ok_or_else(ovf)?,
        ];
        if write {
            count.push(Formula::or(vec![
                Formula::negate(Formula::le(&Lin::konst(1), &n).ok_or_else(ovf)?),
                Formula::le(&Lin::konst(1), &x).ok_or_else(ovf)?,
            ]));
        }
        let mut t = s.clone();
        t.regs.insert(0, x);
        t.facts
            .insert(0, Formula::or(vec![err, Formula::and(count)]));
        Ok(Some(vec![(k + 1, t)]))
    }

    /// `bl` from point `k` (the Lean `callOk`): the type after the callee returns.
    fn call(&mut self, k: usize, s: &Ty, callee: &str, line: usize, tail: bool) -> F<Ty> {
        let Some(g) = self.callees.get(callee).cloned() else {
            return self.err(Rule::CallSig, line, format!("no signature for '{callee}'"));
        };
        let what = format!("call of '{callee}'");
        // on static capabilities (the Lean `callAtS`), or on own ones (`tokCallAt`)
        let tok = !tail && tok_callee(&g);
        let ok = if tok {
            tok_callee_ok(&g)
        } else {
            callee_ok(&g)
        };
        if let Err(m) = ok {
            return self.err(Rule::CallSig, line, format!("{what}: {m}"));
        }
        if g.partial && !self.sig.partial {
            return self.err(
                Rule::CallPartial,
                line,
                format!("{what}: a function that is not 'partial' cannot call a 'partial' one"),
            );
        }
        if !self.fieldless() {
            return self.err(
                Rule::CallCap,
                line,
                format!("{what}: a capability with fields or a token is held (the callee could change them)"),
            );
        }
        if !tail && k + 1 >= self.f.instrs.len() {
            return self.err(Rule::Cfg, line, "a call as the last instruction");
        }
        // the parameters (the Lean `callInst`)
        let pre = Formula::and(g.pre.clone());
        let th = match call_inst(s, &g) {
            Ok(th) => th,
            Err(y) => {
                let n = g.src_names.get(&y).cloned().unwrap_or_default();
                let unit = g.take.iter().any(|c| {
                    matches!(&c.kind, CapKind::Bytes { len, heap: true, .. } if len.as_var() == Some(y))
                });
                if tok && unit {
                    return self.err(
                        Rule::CallCap,
                        line,
                        format!("{what}: no held heap unit has the base the call passes (freed, or never allocated?), so '{n}' has no value"),
                    );
                }
                return self.err(
                    Rule::CallInst,
                    line,
                    format!("{what}: cannot instantiate '{n}' (no register holds it)"),
                );
            }
        };
        let ovf = || CheckError {
            rule: Rule::Syntax,
            line,
            msg: "overflow in an index expression".into(),
            callee: None,
        };
        // the stack (the Lean `callStack`)
        let c = s.regs.get(&31).and_then(|e| self.off_of(e));
        let Some(c) =
            c.filter(|c| *c <= 0 && g.stack <= self.sig.stack + *c as i128 && c % 16 == 0)
        else {
            return self.err(
                Rule::CallStack,
                line,
                format!(
                    "{what}: sp must be 16-byte aligned, at a known offset from the entry sp, with the callee's stack {} inside ours ({})",
                    g.stack, self.sig.stack
                ),
            );
        };
        // the arguments and the entry constraint
        for (r, e) in &g.ins {
            let want = e.subst_all(&th).ok_or_else(ovf)?;
            let ok = match s.regs.get(&r.0) {
                Some(v) => self.ent_eqmod(s, v, &want),
                None => false,
            };
            if !ok {
                let have = s
                    .regs
                    .get(&r.0)
                    .map(|v| self.show(v))
                    .unwrap_or("unknown".into());
                return self.err(
                    Rule::CallArg,
                    line,
                    format!(
                        "{what}: {} is {have} but the signature needs {}",
                        Target::Aarch64.reg_name(*r),
                        self.show(&want)
                    ),
                );
            }
        }
        let pre_th = pre.map_lin(&mut |e| e.subst_all(&th)).ok_or_else(ovf)?;
        if !self.ent(s, &pre_th) {
            return self.err(
                Rule::CallPre,
                line,
                format!(
                    "{what}: the precondition {} does not follow",
                    pre_th.display(self.names)
                ),
            );
        }
        // on own capabilities: each clause lent from one (the Lean `tokLend`)
        let srcs = if tok {
            Some(self.tok_lends(s, &g, &th, &what, line)?)
        } else {
            None
        };
        if !tok {
            // the borrowed ranges: each inside a held capability (the Lean `lends`), apart where
            // one is written (`lendsApart`)
            let caps = self.caps.clone();
            let mut lent: Vec<(Lin, Lin, crate::syntax::Mode, usize)> = Vec::new();
            for b in g.borrow.iter().chain(&g.take) {
                let CapKind::Bytes {
                    base, len, mode, ..
                } = &b.kind
                else {
                    unreachable!("callee_ok");
                };
                let xb = base.subst_all(&th).ok_or_else(ovf)?;
                let xl = len.subst_all(&th).ok_or_else(ovf)?;
                let xe = xb.add(&xl).ok_or_else(ovf)?;
                let mut from = None;
                for (i, h) in caps.iter().enumerate() {
                    if !is_static(h) {
                        continue;
                    }
                    let CapKind::Bytes {
                        base: hb,
                        len: hl,
                        mode: hm,
                        ..
                    } = &h.kind
                    else {
                        continue;
                    };
                    if !self.ent(s, &h.guard) {
                        continue;
                    }
                    if *mode == crate::syntax::Mode::Rw && *hm != crate::syntax::Mode::Rw {
                        continue;
                    }
                    let he = hb.add(hl).ok_or_else(ovf)?;
                    let inside = Formula::and(vec![
                        Formula::le(hb, &xb).ok_or_else(ovf)?,
                        Formula::le(&xe, &he).ok_or_else(ovf)?,
                        Formula::Ge(xl.clone()),
                    ]);
                    if self.ent(s, &inside) {
                        from = Some(i);
                        break;
                    }
                }
                let Some(i) = from else {
                    return self.err(
                        Rule::CallCap,
                        line,
                        format!(
                            "{what}: no held capability holds [{}, {} + {})",
                            self.show(&xb),
                            self.show(&xb),
                            self.show(&xl)
                        ),
                    );
                };
                lent.push((xb, xl, *mode, i));
            }
            // what the callee takes it keeps: from a writable capability we took, not one we
            // borrowed (the Lean `takesOk`)
            for (_, _, _, i) in lent.iter().skip(g.borrow.len()) {
                let rw = matches!(&caps[*i].kind, CapKind::Bytes { mode, .. } if *mode == crate::syntax::Mode::Rw);
                if !rw || *i < self.sig.borrow.len() {
                    return self.err(
                    Rule::CallCap,
                    line,
                    format!("{what}: a taken range must come from a writable capability this function took (a borrowed one must be given back)"),
                );
                }
            }
            for (i, p) in lent.iter().enumerate() {
                for (j, q) in lent.iter().enumerate() {
                    if i == j
                        || p.3 != q.3
                        || (p.2 == crate::syntax::Mode::Ro && q.2 == crate::syntax::Mode::Ro)
                    {
                        continue;
                    }
                    let pe = p.0.add(&p.1).ok_or_else(ovf)?;
                    let qe = q.0.add(&q.1).ok_or_else(ovf)?;
                    let apart = Formula::or(vec![
                        Formula::le(&pe, &q.0).ok_or_else(ovf)?,
                        Formula::le(&qe, &p.0).ok_or_else(ovf)?,
                    ]);
                    if !self.ent(s, &apart) {
                        return self.err(
                            Rule::CallCap,
                            line,
                            format!("{what}: two borrowed ranges, one written, may overlap"),
                        );
                    }
                }
            }
        }
        // the type after the call (the Lean `afterCallAt`)
        let x = self.fresh_at(s);
        let mut rho = th.clone();
        for (i, y) in g.out_vars.iter().enumerate() {
            let v = Var(x.0 + i as u32);
            while self.names.len() as u32 <= v.0 {
                self.names.fresh("x");
            }
            rho.insert(*y, Lin::var(v));
        }
        let mut t = Ty::default();
        for (r, e) in &s.regs {
            if PRESERVED.contains(r) {
                t.regs.insert(*r, e.clone());
            }
        }
        for (r, e) in &g.outs {
            let v = e.subst_all(&rho).ok_or_else(ovf)?;
            t.regs.entry(r.0).or_insert(v);
        }
        let post = Formula::and(g.post.clone())
            .map_lin(&mut |e| e.subst_all(&rho))
            .ok_or_else(ovf)?;
        t.facts = post.conjuncts();
        t.facts.extend(s.facts.iter().cloned());
        t.slots.wide = s
            .slots
            .wide
            .iter()
            .filter(|(p, _)| c <= **p)
            .map(|(p, e)| (*p, e.clone()))
            .collect();
        t.slots.narrow = s
            .slots
            .narrow
            .iter()
            .filter(|(p, _)| c <= **p)
            .map(|(p, e)| (*p, e.clone()))
            .collect();
        t.extra.vdirty = s.extra.vdirty.clone();
        // the own capabilities: as they were, or without the taken units and with the given
        // ranges, renamed, under new identities (the Lean `afterTokCall`)
        t.caps = match &srcs {
            None => s.caps.clone(),
            Some(srcs) => {
                let taken: Vec<usize> = srcs[g.borrow.len()..]
                    .iter()
                    .map(|i| s.caps[*i].id)
                    .collect();
                let next = next_id(self.caps.len(), s);
                let mut own: Vec<HCap> = s
                    .caps
                    .iter()
                    .filter(|d| !taken.contains(&d.id))
                    .cloned()
                    .collect();
                for (i, c) in g.give.iter().enumerate() {
                    own.push(HCap {
                        id: next + i,
                        cap: subst_cap(c, &rho).ok_or_else(ovf)?,
                        origin: None,
                    });
                }
                own
            }
        };
        Ok(t)
    }

    /// The own capability each clause of a callee on own capabilities is lent from (the Lean
    /// `tokLend`): a held unguarded token of the name, or a held writable heap unit whose range
    /// is the clause's; all distinct, a borrowed token the only own one of its name.
    fn tok_lends(
        &mut self,
        s: &Ty,
        g: &Sig,
        th: &BTreeMap<Var, Lin>,
        what: &str,
        line: usize,
    ) -> F<Vec<usize>> {
        let ovf = || CheckError {
            rule: Rule::Syntax,
            line,
            msg: "overflow in an index expression".into(),
            callee: None,
        };
        let mut srcs: Vec<usize> = Vec::new();
        for c in g.borrow.iter().chain(&g.take) {
            let found = match &c.kind {
                CapKind::Token(t) => s.caps.iter().position(|d| {
                    d.cap.guard == Formula::True
                        && matches!(&d.cap.kind, CapKind::Token(u) if u == t)
                }),
                CapKind::Bytes { base, len, .. } => {
                    let xb = base.subst_all(th).ok_or_else(ovf)?;
                    let xl = len.subst_all(th).ok_or_else(ovf)?;
                    let mut r = None;
                    for (i, d) in s.caps.iter().enumerate() {
                        let CapKind::Bytes {
                            base: yb,
                            len: yl,
                            mode,
                            heap: true,
                            ..
                        } = &d.cap.kind
                        else {
                            continue;
                        };
                        if *mode == crate::syntax::Mode::Rw
                            && self.ent(s, &d.cap.guard)
                            && self.ent(s, &Formula::Eq(yb.sub(&xb).ok_or_else(ovf)?))
                            && self.ent(s, &Formula::Eq(yl.sub(&xl).ok_or_else(ovf)?))
                        {
                            r = Some(i);
                            break;
                        }
                    }
                    r
                }
            };
            let Some(i) = found else {
                let m = match &c.kind {
                    CapKind::Token(t) => format!("{what}: the token {t} is not held"),
                    CapKind::Bytes { base, len, .. } => format!(
                        "{what}: no held heap unit is [{}, {} + {}) (freed, or never allocated?)",
                        self.show(&base.subst_all(th).unwrap_or_default()),
                        self.show(&base.subst_all(th).unwrap_or_default()),
                        self.show(&len.subst_all(th).unwrap_or_default())
                    ),
                };
                return self.err(Rule::CallCap, line, m);
            };
            if srcs.iter().any(|j| s.caps[*j].id == s.caps[i].id) {
                return self.err(
                    Rule::CallCap,
                    line,
                    format!("{what}: two clauses are lent one own capability"),
                );
            }
            srcs.push(i);
        }
        for &i in &srcs[..g.borrow.len()] {
            let d = &s.caps[i];
            if s.caps
                .iter()
                .any(|e| e.id != d.id && e.cap.kind == d.cap.kind)
            {
                return self.err(
                    Rule::CallCap,
                    line,
                    format!("{what}: two own capabilities are the borrowed token"),
                );
            }
        }
        Ok(srcs)
    }

    /// A writable (exclusive) capability holds the `n` bytes at `e` (the Lean `capForW`).
    fn cap_for_w(&mut self, s: &Ty, e: &Lin, n: i128) -> bool {
        let caps = self.held(s);
        caps.iter().any(|c| match &c.kind {
            CapKind::Bytes {
                base, len, mode, ..
            } if *mode == crate::syntax::Mode::Rw => {
                let end = base.add(len).unwrap_or_default();
                let hi = e.add_const(n).unwrap_or_default();
                self.ent(s, &c.guard)
                    && self.ent(s, &Formula::le(base, e).unwrap_or(Formula::False))
                    && self.ent(s, &Formula::le(&hi, &end).unwrap_or(Formula::False))
            }
            _ => false,
        })
    }

    fn cap_for(&mut self, s: &Ty, e: &Lin, n: i128) -> bool {
        let caps = self.held(s);
        caps.iter().any(|c| match &c.kind {
            CapKind::Bytes { base, len, .. } => {
                let end = base.add(len).unwrap_or_default();
                let hi = e.add_const(n).unwrap_or_default();
                self.ent(s, &c.guard)
                    && self.ent(s, &Formula::le(base, e).unwrap_or(Formula::False))
                    && self.ent(s, &Formula::le(&hi, &end).unwrap_or(Formula::False))
            }
            CapKind::Token(_) => false,
        })
    }

    /// θ for the variables `ys` of the target type `t`, from the source `s` (as the Lean
    /// heuristic: a register whose target expression mentions one of them once with
    /// coefficient ±1, its other variables known).
    fn instantiate(&self, s: &Ty, t: &Ty, ys: &[Var]) -> BTreeMap<Var, Lin> {
        let mut th: BTreeMap<Var, Lin> = BTreeMap::new();
        // a variable a target slot holds alone: the source slot's value (the Lean `edge`)
        for y in ys {
            if let Some(e) = t
                .slots
                .wide
                .iter()
                .find_map(|(c, e2)| {
                    (e2.as_var() == Some(*y))
                        .then(|| s.slots.wide.get(c))
                        .flatten()
                })
                .or_else(|| {
                    t.slots.narrow.iter().find_map(|(c, e2)| {
                        (e2.as_var() == Some(*y))
                            .then(|| s.slots.narrow.get(c))
                            .flatten()
                    })
                })
            {
                th.insert(*y, e.clone());
            }
        }
        for _ in 0..3 {
            for y in ys {
                if th.contains_key(y) {
                    continue;
                }
                for (r, e2) in &t.regs {
                    let Some(e1) = s.regs.get(r) else { continue };
                    let a = e2.coef(*y);
                    if a != 1 && a != -1 {
                        continue;
                    }
                    let mut rest = e2.clone();
                    rest.terms.remove(y);
                    if rest.vars().any(|v| ys.contains(&v) && !th.contains_key(&v)) {
                        continue;
                    }
                    let Some(rest) = rest.subst_all(&th) else {
                        continue;
                    };
                    if let Some(v) = e1.sub(&rest).and_then(|d| d.scale(a)) {
                        th.insert(*y, v);
                        break;
                    }
                }
            }
        }
        th
    }

    /// The own capability `c2` (renamed by `th`) is inside `c` held at `s` (the Lean `capSub`,
    /// for capabilities without fields).
    fn cap_sub(&mut self, s: &Ty, th: &BTreeMap<Var, Lin>, c: &HCap, c2: &HCap) -> bool {
        if c.id != c2.id || c.origin != c2.origin {
            return false;
        }
        let guards = (c2.cap.guard == Formula::True && c.cap.guard == Formula::True)
            || c2
                .cap
                .guard
                .map_lin(&mut |e| e.subst_all(th))
                .is_some_and(|g2| {
                    let imp = Formula::or(vec![Formula::negate(g2), c.cap.guard.clone()]);
                    self.ent(s, &imp)
                });
        if !guards {
            return false;
        }
        match (&c.cap.kind, &c2.cap.kind) {
            (
                CapKind::Bytes {
                    base,
                    len,
                    mode,
                    heap,
                    ..
                },
                CapKind::Bytes {
                    base: b2,
                    len: l2,
                    mode: m2,
                    heap: h2,
                    fields,
                    u8s,
                },
            ) => {
                if mode != m2 || heap != h2 || !fields.is_empty() || !u8s.is_empty() {
                    return false;
                }
                let eq =
                    |a: &Lin, b: &Lin| b.subst_all(th).and_then(|bt| a.sub(&bt)).map(Formula::Eq);
                match (eq(base, b2), eq(len, l2)) {
                    (Some(p), Some(q)) => self.ent(s, &p) && self.ent(s, &q),
                    _ => false,
                }
            }
            (CapKind::Token(t), CapKind::Token(t2)) => t == t2,
            _ => false,
        }
    }

    /// `s ≤ θ t`: every fact and register of `t` follows from `s` (the Lean `sub`).
    fn sub(&mut self, s: &Ty, th: &BTreeMap<Var, Lin>, t: &Ty) -> Result<(), String> {
        if let Some(v) = s.extra.vdirty.iter().find(|v| !t.extra.vdirty.contains(v)) {
            return Err(format!(
                "the low half of v{v} may not be its entry value here"
            ));
        }
        // the own capabilities: each inside one held here (the Lean `capSub`), ids distinct
        let mut ids = BTreeSet::new();
        for c2 in &t.caps {
            if !ids.insert(c2.id) {
                return Err("an own capability is held twice".into());
            }
            let ok = s.caps.iter().any(|c| self.cap_sub(s, th, c, c2));
            if !ok {
                return Err(match &c2.cap.kind {
                    CapKind::Token(t) => format!("the token {t} is not held here"),
                    CapKind::Bytes { base, len, .. } => format!(
                        "the heap unit [{}, {} + {}) is not held here",
                        self.show(base),
                        self.show(base),
                        self.show(len)
                    ),
                });
            }
        }
        for p in &t.facts {
            let q = p.map_lin(&mut |e| e.subst_all(th)).ok_or("overflow")?;
            if !self.ent(s, &q) {
                return Err(format!(
                    "the fact {} does not hold here",
                    q.display(self.names)
                ));
            }
        }
        for (r, e2) in &t.regs {
            let e2t = e2.subst_all(th).ok_or("overflow")?;
            match s.regs.get(r) {
                Some(e1) if self.ent_eqmod(s, e1, &e2t) => {}
                Some(e1) => {
                    return Err(format!(
                        "{} is {}, not {}",
                        Target::Aarch64.reg_name(Reg(*r)),
                        self.show(e1),
                        self.show(&e2t)
                    ));
                }
                None => {
                    return Err(format!(
                        "{} has no known value, the type says {}",
                        Target::Aarch64.reg_name(Reg(*r)),
                        self.show(&e2t)
                    ));
                }
            }
        }
        for (c, e2) in &t.slots.wide {
            let e2t = e2.subst_all(th).ok_or("overflow")?;
            match s.slots.wide.get(c) {
                Some(e1) if self.ent_eqmod(s, e1, &e2t) => {}
                _ => {
                    return Err(format!(
                        "the stack word at sp₀{c:+} is not {}",
                        self.show(&e2t)
                    ));
                }
            }
        }
        for (c, e2) in &t.slots.narrow {
            let e2t = e2.subst_all(th).ok_or("overflow")?;
            let ok = match s.slots.narrow.get(c) {
                Some(e1) => {
                    e1 == &e2t
                        || e1
                            .sub(&e2t)
                            .is_some_and(|d| self.ent(s, &Formula::Dvd(1i128 << 32, d)))
                }
                None => false,
            };
            if !ok {
                return Err(format!(
                    "the 4-byte stack word at sp₀{c:+} is not {}",
                    self.show(&e2t)
                ));
            }
        }
        if let Some(fl2) = &t.extra.flags {
            let ok = match &s.extra.flags {
                Some(fl) => {
                    let a2 = fl2.a.subst_all(th).ok_or("overflow")?;
                    let b2 = fl2.b.subst_all(th).ok_or("overflow")?;
                    fl.sub == fl2.sub
                        && fl.w32 == fl2.w32
                        && self.ent_eqmod(s, &fl.a, &a2)
                        && self.ent_eqmod(s, &fl.b, &b2)
                }
                None => false,
            };
            if !ok {
                return Err("the flags are not the ones the type says".into());
            }
        }
        Ok(())
    }
}

/// Facts that every incoming type has, registers they agree on, flags if equal; a register
/// every incoming type has but with different values gets a fresh variable (any word: the
/// edges instantiate it).
fn join(tys: &[Ty], names: &mut Names) -> Ty {
    let first = &tys[0];
    let mut regs = BTreeMap::new();
    for (r, e) in &first.regs {
        if tys[1..].iter().all(|t| t.regs.get(r) == Some(e)) {
            regs.insert(*r, e.clone());
        } else if tys[1..].iter().all(|t| t.regs.contains_key(r)) {
            regs.insert(*r, Lin::var(names.fresh(Target::Aarch64.reg_name(Reg(*r)))));
        }
    }
    let facts = first
        .facts
        .iter()
        .filter(|p| tys[1..].iter().all(|t| t.facts.contains(p)))
        .cloned()
        .collect();
    let flags = if tys[1..].iter().all(|t| t.extra.flags == first.extra.flags) {
        first.extra.flags.clone()
    } else {
        None
    };
    let slots = first
        .slots
        .wide
        .iter()
        .filter(|(c, e)| tys[1..].iter().all(|t| t.slots.wide.get(c) == Some(e)))
        .map(|(c, e)| (*c, e.clone()))
        .collect();
    let slots4 = first
        .slots
        .narrow
        .iter()
        .filter(|(c, e)| tys[1..].iter().all(|t| t.slots.narrow.get(c) == Some(e)))
        .map(|(c, e)| (*c, e.clone()))
        .collect();
    Ty {
        regs,
        facts,
        slots: A64Slots {
            wide: slots,
            narrow: slots4,
        },
        extra: A64Point {
            flags,
            vdirty: tys
                .iter()
                .flat_map(|t| t.extra.vdirty.iter().copied())
                .collect(),
        },
        // the own capabilities every path holds
        caps: first
            .caps
            .iter()
            .filter(|c| tys[1..].iter().all(|t| t.caps.contains(c)))
            .cloned()
            .collect(),
    }
}

/// The type an `inv`/`join` annotation gives: its registers, the kept registers' entry values,
/// its facts.
/// A register's or slot's annotated type: its expression, and the facts `u64`/`i64` add.
fn annot_one(
    rt: &crate::syntax::SRegTy,
    sc: &Scope,
) -> Result<Option<(Lin, Vec<Formula>)>, String> {
    let Some(e) = &rt.expr else { return Ok(None) };
    let l = sig::lin(e, sc)?;
    let mut fs = Vec::new();
    match rt.range {
        Some(crate::syntax::RangeKind::U64) => {
            fs.push(Formula::Ge(l.clone()));
            fs.push(Formula::lt(&l, &Lin::konst(TWO64)).ok_or("overflow")?);
        }
        Some(crate::syntax::RangeKind::I64) => {
            fs.push(Formula::Ge(l.add_const(TWO64 / 2).ok_or("overflow")?));
            fs.push(Formula::lt(&l, &Lin::konst(TWO64 / 2)).ok_or("overflow")?);
        }
        None => {}
    }
    Ok(Some((l, fs)))
}

/// An annotation's type, its measure, and its stack slots by their offset from the point's sp.
type AnnotTy = (Ty, Option<Lin>, Vec<(i64, u8, Lin)>);

/// An annotation's type, and its stack slots by their offset from the point's sp.
fn annot_ty(
    inv: &SInv,
    scope: &Scope,
    kept: &[(u8, Var)],
    names: &mut Names,
    vars_out: &mut Vec<Var>,
) -> Result<AnnotTy, String> {
    let mut sc = scope.clone();
    for v in &inv.vars {
        let x = names.fresh(v);
        sc.insert(v.clone(), x);
        vars_out.push(x);
    }
    let mut t = Ty::default();
    for (r, x) in kept {
        t.regs.insert(*r, Lin::var(*x));
    }
    for rt in &inv.regs {
        if let Some((l, fs)) = annot_one(rt, &sc)? {
            t.regs.insert(rt.reg.0, l);
            t.facts.extend(fs);
        }
    }
    let mut slots = Vec::new();
    for (c, w, rt) in &inv.slots {
        let c = i64::try_from(*c).map_err(|_| "slot offset out of range".to_string())?;
        if let Some((l, fs)) = annot_one(rt, &sc)? {
            slots.push((c, *w, l));
            t.facts.extend(fs);
        }
    }
    for w in &inv.wher {
        t.facts.extend(sig::formula(w, &sc)?.conjuncts());
    }
    let meas = match &inv.decreases {
        Some(d) => Some(sig::lin(d, &sc)?),
        None => None,
    };
    Ok((t, meas, slots))
}

/// What the rest of the function needs at a point: the registers whose values it reads
/// (`val`), the registers that must exist (`pres`, the return's `out` registers), and
/// whether it reads the flags. A backward analysis over the successors.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
struct Need {
    val: u32,
    pres: u32,
    flags: bool,
}

impl Need {
    fn union(self, o: Need) -> Need {
        Need {
            val: self.val | o.val,
            pres: self.pres | o.pres,
            flags: self.flags || o.flags,
        }
    }
}

fn bit(r: XReg) -> u32 {
    match r.num() {
        Some(n) => 1 << n,
        None => 0,
    }
}

/// The loop structure of a function: the order τ of its points, each point's position in τ,
/// the back edges `(source, head)` and each loop head's body.
struct Structure {
    order: Vec<usize>,
    pos: Vec<usize>,
    back: Vec<(usize, usize)>,
    bodies: BTreeMap<usize, Vec<usize>>,
}

/// The loop structure. With `natural`: a back edge goes to a point that
/// dominates its source, the graph without back edges must be acyclic, a loop is its head's
/// natural loop, and τ lists the points topologically with inner loops kept together (address
/// order among ready points). Without: an edge to a lower or equal address is a back edge and a
/// loop is the address interval from its head to its last back edge. Every back edge must go to
/// an `inv`; loops must be nested or apart (in τ). Not trusted: the Lean checker re-checks the
/// conditions its proof uses (`structOk`, `edgeOk`).
fn structure(f: &Func, natural: bool) -> F<Structure> {
    let n = f.instrs.len();
    let err = |line: usize, msg: &str| {
        Err(CheckError {
            rule: Rule::LoopInv,
            line,
            msg: msg.into(),
            callee: None,
        })
    };
    let succ: Vec<Vec<usize>> = (0..n)
        .map(|k| succ_ix(f, k).into_iter().filter(|j| *j < n).collect())
        .collect();
    let is_inv = |j: usize| f.invs.get(&j).is_some_and(|(inv, _)| inv.is_loop);
    if !natural {
        let mut back = Vec::new();
        let mut last: BTreeMap<usize, usize> = BTreeMap::new();
        for (k, ss) in succ.iter().enumerate() {
            for &j in ss {
                if j <= k {
                    if !is_inv(j) {
                        return err(
                            f.instrs[k].line,
                            "a backward branch goes to a point without a loop invariant ('inv')",
                        );
                    }
                    back.push((k, j));
                    let e = last.entry(j).or_insert(k);
                    *e = (*e).max(k);
                }
            }
        }
        let ivs: Vec<(usize, usize)> = last.into_iter().collect();
        for (i, a) in ivs.iter().enumerate() {
            for b in &ivs[i + 1..] {
                if !(a.1 < b.0 || b.1 <= a.1) {
                    return err(
                        f.instrs[b.0].line,
                        "two loops overlap without one inside the other",
                    );
                }
            }
        }
        return Ok(Structure {
            order: (0..n).collect(),
            pos: (0..n).collect(),
            back,
            bodies: ivs
                .into_iter()
                .map(|(h, e)| (h, (h..=e).collect()))
                .collect(),
        });
    }
    let mut preds: Vec<Vec<usize>> = vec![vec![]; n];
    for (k, ss) in succ.iter().enumerate() {
        for &j in ss {
            preds[j].push(k);
        }
    }
    // the points reachable from the entry
    let mut reach = vec![false; n];
    let mut stack = vec![0usize];
    while let Some(k) = stack.pop() {
        if k < n && !reach[k] {
            reach[k] = true;
            stack.extend(succ[k].iter().copied());
        }
    }
    // dominators (iterative, over the reachable points)
    let mut dom: Vec<Vec<bool>> = (0..n)
        .map(|k| {
            if k == 0 {
                (0..n).map(|i| i == 0).collect()
            } else {
                reach.clone()
            }
        })
        .collect();
    loop {
        let mut changed = false;
        for k in 1..n {
            if !reach[k] {
                continue;
            }
            let mut d: Vec<bool> = vec![true; n];
            for &p in preds[k].iter().filter(|p| reach[**p]) {
                for i in 0..n {
                    d[i] = d[i] && dom[p][i];
                }
            }
            d[k] = true;
            if d != dom[k] {
                dom[k] = d;
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    let mut back = Vec::new();
    for k in (0..n).filter(|k| reach[*k]) {
        for &j in &succ[k] {
            if dom[k][j] {
                if !is_inv(j) {
                    return err(
                        f.instrs[k].line,
                        "a back edge goes to a point without a loop invariant ('inv')",
                    );
                }
                back.push((k, j));
            }
        }
    }
    let is_back = |k: usize, j: usize| back.contains(&(k, j));
    // the graph without back edges is acyclic (the control flow is reducible)
    let mut indeg = vec![0usize; n];
    for k in (0..n).filter(|k| reach[*k]) {
        for &j in &succ[k] {
            if !is_back(k, j) {
                indeg[j] += 1;
            }
        }
    }
    let mut ready: Vec<usize> = (0..n).filter(|k| reach[*k] && indeg[*k] == 0).collect();
    let mut seen = 0;
    while let Some(k) = ready.pop() {
        seen += 1;
        for &j in &succ[k] {
            if !is_back(k, j) {
                indeg[j] -= 1;
                if indeg[j] == 0 {
                    ready.push(j);
                }
            }
        }
    }
    if seen != reach.iter().filter(|r| **r).count() {
        return err(
            f.line,
            "the control flow is not reducible (a cycle without a back edge to a dominating point)",
        );
    }
    // natural loops
    let mut bodies: BTreeMap<usize, std::collections::BTreeSet<usize>> = BTreeMap::new();
    for &(k, h) in &back {
        let body = bodies.entry(h).or_insert_with(|| [h].into_iter().collect());
        let mut stack = vec![k];
        while let Some(x) = stack.pop() {
            if body.insert(x) {
                stack.extend(preds[x].iter().copied().filter(|p| reach[*p]));
            }
        }
    }
    let all: std::collections::BTreeSet<usize> = (0..n).filter(|k| reach[*k]).collect();
    let mut order = tau_region(&all, None, &succ, &bodies, &back);
    order.extend((0..n).filter(|k| !reach[*k]));
    let mut pos = vec![0usize; n];
    for (i, k) in order.iter().enumerate() {
        pos[*k] = i;
    }
    // nested or apart in τ (true of natural loops; checked as Lean's `structOk` does)
    let ivs: Vec<(usize, usize, usize)> = bodies
        .iter()
        .map(|(h, b)| (pos[*h], b.iter().map(|k| pos[*k]).max().unwrap(), *h))
        .collect();
    for a in &ivs {
        for b in &ivs {
            if a.0 < b.0 && !(a.1 < b.0 || b.1 <= a.1) {
                return err(
                    f.instrs[b.2].line,
                    "two loops overlap without one inside the other",
                );
            }
        }
        // a loop is an interval of τ
        if a.1 - a.0 + 1 != bodies[&a.2].len() {
            return err(
                f.instrs[a.2].line,
                "a loop is not an interval of the order (internal)",
            );
        }
    }
    Ok(Structure {
        order,
        pos,
        back,
        bodies: bodies
            .into_iter()
            .map(|(h, b)| (h, b.into_iter().collect()))
            .collect(),
    })
}

/// The τ order of `region` (a loop body with head `head`, or the whole function): RISC-V's
/// `tau_region` (inner loops collapsed to their head, topological order with the lowest address
/// first among ready points, inner loops expanded in place).
fn tau_region(
    region: &std::collections::BTreeSet<usize>,
    head: Option<usize>,
    succ: &[Vec<usize>],
    bodies: &BTreeMap<usize, std::collections::BTreeSet<usize>>,
    back: &[(usize, usize)],
) -> Vec<usize> {
    let inner: Vec<(usize, &std::collections::BTreeSet<usize>)> = bodies
        .iter()
        .filter(|(h, b)| Some(**h) != head && b.is_subset(region) && region.contains(h))
        .filter(|(h, b)| {
            !bodies.iter().any(|(h2, b2)| {
                *h2 != **h
                    && Some(*h2) != head
                    && b2.is_subset(region)
                    && b.is_subset(b2)
                    && b2.len() > b.len()
            })
        })
        .map(|(h, b)| (*h, b))
        .collect();
    let rep = |x: usize| -> usize {
        inner
            .iter()
            .find(|(_, b)| b.contains(&x))
            .map(|(h, _)| *h)
            .unwrap_or(x)
    };
    let nodes: std::collections::BTreeSet<usize> = region.iter().map(|x| rep(*x)).collect();
    let mut indeg: BTreeMap<usize, usize> = nodes.iter().map(|x| (*x, 0)).collect();
    let mut edges: BTreeMap<usize, std::collections::BTreeSet<usize>> = BTreeMap::new();
    for &u in region {
        for &t in &succ[u] {
            if !region.contains(&t) || back.contains(&(u, t)) {
                continue;
            }
            let (a, b) = (rep(u), rep(t));
            if a != b && edges.entry(a).or_default().insert(b) {
                *indeg.get_mut(&b).unwrap() += 1;
            }
        }
    }
    let mut ready: std::collections::BTreeSet<usize> = indeg
        .iter()
        .filter(|(_, d)| **d == 0)
        .map(|(x, _)| *x)
        .collect();
    let mut out = Vec::new();
    while let Some(&x) = ready.iter().next() {
        ready.remove(&x);
        match inner.iter().find(|(h, _)| *h == x) {
            Some((h, b)) => out.extend(tau_region(b, Some(*h), succ, bodies, back)),
            None => out.push(x),
        }
        for y in edges.get(&x).cloned().unwrap_or_default() {
            let d = indeg.get_mut(&y).unwrap();
            *d -= 1;
            if *d == 0 {
                ready.insert(y);
            }
        }
    }
    out
}

/// `svc` at `k` ends the process: x8 is set to exit (93) or exit_group (94) by a `mov` before it
/// in the same straight-line run (no branch lands in between, nothing else writes x8). Only for
/// the control-flow structure; the rule itself reads x8 from the type.
fn svc_exits(f: &Func, k: usize) -> bool {
    let target = |j: usize| {
        f.instrs.iter().any(|p| match &p.ins {
            Ins::B { target }
            | Ins::BCond { target, .. }
            | Ins::Cbz { target, .. }
            | Ins::Tbz { target, .. } => {
                matches!(target, Label::Local(i) if *i == j)
            }
            _ => false,
        })
    };
    let mut j = k;
    while j > 0 && !target(j) {
        j -= 1;
        match &f.instrs[j].ins {
            Ins::Val {
                rd: XReg::X(8),
                op: super::parse::ValOp::Const(v),
            } => return *v == 93 || *v == 94,
            ins if writes(ins).0 & (1 << 8) != 0 => return false,
            Ins::B { .. } | Ins::Ret { .. } | Ins::TailCall { .. } => return false,
            _ => {}
        }
    }
    false
}

/// The successors of instruction `k` (`None`: the return).
fn succ_ix(f: &Func, k: usize) -> Vec<usize> {
    let tgt = |l: &Label| match l {
        Label::Local(i) => *i,
        Label::Name(_) => unreachable!("labels are resolved by the parser"),
    };
    match &f.instrs[k].ins {
        Ins::B { target } => vec![tgt(target)],
        Ins::BCond { target, .. } | Ins::Cbz { target, .. } | Ins::Tbz { target, .. } => {
            vec![tgt(target), k + 1]
        }
        Ins::Ret { .. } | Ins::TailCall { .. } => vec![],
        Ins::Svc { .. } if svc_exits(f, k) => vec![],
        _ => vec![k + 1],
    }
}

/// The registers among v8 to v15 an instruction writes (a bit per register number): a SIMD/FP
/// result or a vector load.
fn vwrites(ins: &Ins) -> u32 {
    let bit = |v: u8| if (8..16).contains(&v) { 1u32 << v } else { 0 };
    match ins {
        Ins::Simd { vd: Some(v), .. } => bit(*v),
        Ins::SimdMem {
            load: true, vts, ..
        } => vts.iter().map(|v| bit(*v)).fold(0, |a, b| a | b),
        _ => 0,
    }
}

/// The registers an instruction writes (a bit per register number) and whether it may write
/// the stack.
fn writes(ins: &Ins) -> (u32, bool) {
    let wbase = |a: &Addr| match a {
        Addr::Pre(b, _) | Addr::Post(b, _) => bit(*b),
        _ => 0,
    };
    match ins {
        Ins::Mov { rd, .. }
        | Ins::AddSubReg { rd, .. }
        | Ins::AddSubImm { rd, .. }
        | Ins::Val { rd, .. }
        | Ins::Adr { rd, .. }
        | Ins::AddLo12 { rd, .. }
        | Ins::Dp { rd, .. }
        | Ins::Sel { rd, .. } => (bit(*rd), false),
        Ins::Ldr { rt, addr, .. } => (bit(*rt) | wbase(addr), false),
        Ins::Str { addr, .. } => (wbase(addr), true),
        Ins::Pair {
            load,
            rt1,
            rt2,
            addr,
            ..
        } => {
            if *load {
                (bit(*rt1) | bit(*rt2) | wbase(addr), false)
            } else {
                (wbase(addr), true)
            }
        }
        Ins::Simd { gpr: Some(r), .. } => (bit(*r), false),
        Ins::SimdMem { load, addr, .. } => {
            let w = match addr {
                Addr::Pre(b, _) | Addr::Post(b, _) => bit(*b),
                _ => 0,
            };
            (w, !*load)
        }
        // the callee writes the stack only below the call's sp: the type after the call keeps
        // the slots above, and the edges check what an annotation inherits
        Ins::Bl { .. } | Ins::Blr { .. } => {
            let kept: u32 = PRESERVED.iter().map(|r| 1u32 << r).sum();
            (!kept, false)
        }
        // a system call returns in x0 (read writes its buffer, a capability, not the stack)
        Ins::Svc { .. } => (1, false),
        _ => (0, false),
    }
}

/// An annotated point's type with what it does not state taken from the forward edges into
/// it (RISC-V's rule: registers the loop does not write keep their values): every register
/// the annotation does not type and the loop (`span`) does not write, on which all incoming
/// types agree; the stack slots likewise when the loop writes no stack; and the incoming facts
/// on only those values' variables.
fn inherit(f: &Func, t: &Ty, typed: u32, span: Option<&[usize]>, incoming: &[Ty]) -> Ty {
    let Some(first) = incoming.first() else {
        return t.clone();
    };
    let (mut wr, mut wstack) = (0u32, false);
    let mut wv = 0u32;
    if let Some(body) = span {
        for p in body.iter().map(|i| &f.instrs[*i]) {
            let (m, st) = writes(&p.ins);
            wr |= m;
            wstack |= st;
            wv |= vwrites(&p.ins);
        }
    }
    let mut out = t.clone();
    // the marked vector registers: any incoming one's, and those the loop writes
    out.extra.vdirty = incoming
        .iter()
        .flat_map(|s| s.extra.vdirty.iter().copied())
        .collect();
    out.extra
        .vdirty
        .extend((8..16u8).filter(|v| wv & (1u32 << v) != 0));
    // the own capabilities every incoming path holds, their variables kept
    out.caps = first
        .caps
        .iter()
        .filter(|c| incoming[1..].iter().all(|s| s.caps.contains(c)))
        .cloned()
        .collect();
    let mut vars: BTreeSet<Var> = out.caps.iter().flat_map(|c| cap_vars(&c.cap)).collect();
    for (r, e) in &first.regs {
        let b = 1u32 << r;
        if typed & b != 0 || wr & b != 0 {
            continue;
        }
        if incoming[1..].iter().all(|s| s.regs.get(r) == Some(e)) {
            out.regs.insert(*r, e.clone());
            vars.extend(e.vars());
        }
    }
    // the slots the loop stores to through sp at a constant offset (sp kept by the loop);
    // `None`: other stores, which may hit any slot
    let sp0_off = first.regs.get(&31).and_then(|e| {
        let v = e.vars().next()?;
        let d = e.sub(&Lin::var(v))?.as_const()?;
        (e.vars().count() == 1 && e.coef(v) == 1).then_some(d)
    });
    let stored: Option<Vec<(i128, i128)>> = match (span, sp0_off) {
        _ if !wstack => Some(vec![]),
        (Some(body), Some(d)) if wr & (1u32 << 31) == 0 => {
            let mut v = Vec::new();
            let mut ok = true;
            for p in body.iter().map(|i| &f.instrs[*i]) {
                match &p.ins {
                    Ins::Str {
                        addr: Addr::Offset(XReg::Sp, o),
                        bytes,
                        ..
                    } => v.push((d + *o as i128, *bytes as i128)),
                    Ins::Pair {
                        load: false,
                        addr: Addr::Offset(XReg::Sp, o),
                        w32,
                        ..
                    } => v.push((d + *o as i128, if *w32 { 8 } else { 16 })),
                    Ins::SimdMem {
                        load: false,
                        addr: Addr::Offset(XReg::Sp, o),
                        vts,
                        bytes,
                        ..
                    } => v.push((d + *o as i128, *bytes as i128 * vts.len() as i128)),
                    Ins::SimdMem {
                        load: false,
                        addr:
                            Addr::Pre(XReg::Sp, _)
                            | Addr::Post(XReg::Sp, _)
                            | Addr::Reg(XReg::Sp, ..)
                            | Addr::RegW(XReg::Sp, ..),
                        ..
                    } => ok = false,
                    // through sp at an unknown place: any slot may change
                    Ins::Str {
                        addr:
                            Addr::Pre(XReg::Sp, _)
                            | Addr::Post(XReg::Sp, _)
                            | Addr::Reg(XReg::Sp, ..)
                            | Addr::RegW(XReg::Sp, ..),
                        ..
                    }
                    | Ins::Pair {
                        load: false,
                        addr: Addr::Pre(XReg::Sp, _) | Addr::Post(XReg::Sp, _),
                        ..
                    } => ok = false,
                    // through another register: usually a capability, which keeps the slots;
                    // if it hits the stack, the back edge's check finds the slot changed
                    Ins::Str { .. } | Ins::Pair { load: false, .. } => {}
                    _ => {}
                }
            }
            ok.then_some(v)
        }
        _ => None,
    };
    if let Some(stored) = stored {
        for (c, e) in &first.slots.wide {
            let hit = stored
                .iter()
                .any(|(o, n)| (*c as i128) < o + n && *o < (*c as i128) + 8);
            if !hit && incoming[1..].iter().all(|s| s.slots.wide.get(c) == Some(e)) {
                out.slots.wide.insert(*c, e.clone());
                vars.extend(e.vars());
            }
        }
        for (c, e) in &first.slots.narrow {
            let hit = stored
                .iter()
                .any(|(o, n)| (*c as i128) < o + n && *o < (*c as i128) + 4);
            if !hit
                && incoming[1..]
                    .iter()
                    .all(|s| s.slots.narrow.get(c) == Some(e))
            {
                out.slots.narrow.insert(*c, e.clone());
                vars.extend(e.vars());
            }
        }
    }
    for p in &first.facts {
        let mut vs = std::collections::BTreeSet::new();
        p.vars(&mut vs);
        if !vs.is_empty()
            && vs.iter().all(|v| vars.contains(v))
            && incoming[1..].iter().all(|s| s.facts.contains(p))
            && !out.facts.contains(p)
        {
            out.facts.push(p.clone());
        }
    }
    out
}

/// `Need` before each instruction. An annotated point needs every register its annotation
/// types (its type is fixed by the annotation).
fn needs(
    f: &Func,
    sig: &Sig,
    annotated: &BTreeMap<usize, Ty>,
    callees: &BTreeMap<String, Sig>,
) -> Vec<Need> {
    let n = f.instrs.len();
    let mut need = vec![Need::default(); n];
    let kept: u32 = KEPT.iter().map(|r| 1u32 << r).sum();
    let at_point = |k: usize, need: &[Need]| -> Need {
        match annotated.get(&k) {
            Some(t) => {
                let m: u32 = t.regs.keys().map(|r| 1u32 << r).sum();
                Need {
                    val: m,
                    pres: m,
                    flags: false,
                }
            }
            None => need.get(k).copied().unwrap_or_default(),
        }
    };
    loop {
        let mut changed = false;
        for k in (0..n).rev() {
            let mut nd = succ_ix(f, k)
                .into_iter()
                .fold(Need::default(), |a, j| a.union(at_point(j, &need)));
            let ins = &f.instrs[k].ins;
            // the register an instruction writes, whether its value was needed, and the
            // registers it reads to compute it
            let def = |nd: &mut Need, rd: XReg| -> bool {
                let b = bit(rd);
                let v = nd.val & b != 0;
                nd.val &= !b;
                nd.pres &= !b;
                v
            };
            let use_ = |nd: &mut Need, r: XReg| nd.val |= bit(r);
            match ins {
                Ins::Mov { rd, rm, .. } => {
                    if def(&mut nd, *rd) {
                        use_(&mut nd, *rm);
                    }
                }
                Ins::AddSubReg { op, rd, rn, rm, .. } => {
                    let fl = op.sets_flags() && std::mem::take(&mut nd.flags);
                    if def(&mut nd, *rd) || fl {
                        use_(&mut nd, *rn);
                        use_(&mut nd, *rm);
                    }
                }
                Ins::AddSubImm { op, rd, rn, .. } => {
                    let fl = op.sets_flags() && std::mem::take(&mut nd.flags);
                    if def(&mut nd, *rd) || fl {
                        use_(&mut nd, *rn);
                    }
                }
                Ins::Val { rd, op } => {
                    if def(&mut nd, *rd) {
                        match op {
                            ValOp::Const(_) => {}
                            ValOp::Movk { .. } => use_(&mut nd, *rd),
                            ValOp::Bitfield { rn, .. }
                            | ValOp::AndImm { rn, .. }
                            | ValOp::Not { rm: rn } => use_(&mut nd, *rn),
                            ValOp::Madd { rn, rm, ra, .. } => {
                                use_(&mut nd, *rn);
                                use_(&mut nd, *rm);
                                use_(&mut nd, *ra);
                            }
                        }
                    }
                }
                Ins::Adr { rd, .. } => {
                    def(&mut nd, *rd);
                }
                Ins::AddLo12 { rd, rn, .. } => {
                    if def(&mut nd, *rd) {
                        use_(&mut nd, *rn);
                    }
                }
                Ins::Dp { rd, flags } => {
                    def(&mut nd, *rd);
                    if *flags {
                        nd.flags = false;
                    }
                }
                Ins::CondCmp => nd.flags = false,
                Ins::Sel { rd, rn, rm, .. } => {
                    if def(&mut nd, *rd) {
                        use_(&mut nd, *rn);
                        use_(&mut nd, *rm);
                        nd.flags = true;
                    }
                }
                Ins::Ldr { rt, addr, .. } => {
                    def(&mut nd, *rt);
                    match addr {
                        Addr::Offset(b, _)
                        | Addr::Pre(b, _)
                        | Addr::Post(b, _)
                        | Addr::Lo12(b, _) => use_(&mut nd, *b),
                        Addr::Reg(b, i, _) | Addr::RegW(b, i, _, _) => {
                            use_(&mut nd, *b);
                            use_(&mut nd, *i);
                        }
                        Addr::RegExt => {}
                    }
                }
                Ins::Str { addr, rt, .. } => {
                    // the stored value may become a stack slot
                    use_(&mut nd, *rt);
                    match addr {
                        Addr::Offset(b, _)
                        | Addr::Pre(b, _)
                        | Addr::Post(b, _)
                        | Addr::Lo12(b, _) => use_(&mut nd, *b),
                        Addr::Reg(b, i, _) | Addr::RegW(b, i, _, _) => {
                            use_(&mut nd, *b);
                            use_(&mut nd, *i);
                        }
                        Addr::RegExt => {}
                    }
                }
                Ins::Pair {
                    load,
                    rt1,
                    rt2,
                    addr,
                    ..
                } => {
                    let b = match addr {
                        Addr::Offset(b, _) | Addr::Pre(b, _) | Addr::Post(b, _) => *b,
                        _ => XReg::Zr,
                    };
                    if *load {
                        def(&mut nd, *rt1);
                        def(&mut nd, *rt2);
                    } else {
                        use_(&mut nd, *rt1);
                        use_(&mut nd, *rt2);
                    }
                    use_(&mut nd, b);
                }
                Ins::Cbz { rt, .. } | Ins::Tbz { rt, .. } => use_(&mut nd, *rt),
                Ins::BCond { .. } => nd.flags = true,
                Ins::Ret { rn } => {
                    nd.val |= kept | bit(*rn);
                    nd.pres |= kept;
                    for (r, e) in &sig.outs {
                        nd.pres |= 1 << r.0;
                        // a bare `out` variable is any value, unless the exit constraint
                        // speaks of it
                        let constrained = e.as_var().is_some_and(|v| {
                            let mut vs = std::collections::BTreeSet::new();
                            Formula::and(sig.post.clone()).vars(&mut vs);
                            vs.contains(&v)
                        });
                        if constrained || e.as_var().is_none_or(|v| !sig.out_vars.contains(&v)) {
                            nd.val |= 1 << r.0;
                        }
                    }
                }
                Ins::TailCall { callee } => {
                    nd.val |= kept;
                    nd.pres |= kept;
                    if let Some(g) = callees.get(callee) {
                        for (r, _) in &g.ins {
                            nd.val |= 1 << r.0;
                        }
                    }
                }
                Ins::Blr { rn } => {
                    for r in 0..31u8 {
                        if !PRESERVED.contains(&r) {
                            def(&mut nd, XReg::X(r));
                        }
                    }
                    nd.flags = false;
                    nd.val |= (1 << 31) | bit(*rn);
                    // the arguments of any callee it may be
                    nd.val |= 0xff;
                }
                Ins::Bl { callee } => {
                    // the callee keeps x19 to x29 and sp; the rest is its (or unknown)
                    for r in 0..31u8 {
                        if !PRESERVED.contains(&r) {
                            def(&mut nd, XReg::X(r));
                        }
                    }
                    nd.flags = false;
                    nd.val |= 1 << 31;
                    if let Some(g) = callees.get(callee) {
                        for (r, _) in &g.ins {
                            nd.val |= 1 << r.0;
                        }
                    }
                }
                Ins::Simd { gpr, flags, .. } => {
                    if let Some(r) = gpr {
                        def(&mut nd, *r);
                    }
                    if *flags {
                        nd.flags = false;
                    }
                }
                Ins::SimdMem { addr, .. } => match addr {
                    Addr::Offset(b, _) | Addr::Pre(b, _) | Addr::Post(b, _) | Addr::Lo12(b, _) => {
                        use_(&mut nd, *b)
                    }
                    Addr::Reg(b, i, _) | Addr::RegW(b, i, _, _) => {
                        use_(&mut nd, *b);
                        use_(&mut nd, *i);
                    }
                    Addr::RegExt => {}
                },
                Ins::B { .. } | Ins::Nop | Ins::Other { .. } => {}
                Ins::Svc { .. } => {
                    def(&mut nd, XReg::X(0));
                    use_(&mut nd, XReg::X(8));
                    use_(&mut nd, XReg::X(1));
                    use_(&mut nd, XReg::X(2));
                }
            }
            if nd != need[k] {
                need[k] = need[k].union(nd);
                changed = true;
            }
        }
        if !changed {
            return need;
        }
    }
}

/// `a ∧ P(y) ∨ ¬a ∧ Q(y)`, with `a` free of `y` and `P`, `Q` on `y` alone: `cset`'s case split
/// on its result `y`. With `y` dead it says nothing about the other values (`∃y` of it is `a ∨ ¬a`).
fn split_on(ds: &[Formula], y: Var) -> bool {
    let parts = |d: &Formula| -> Option<(Vec<Formula>, bool)> {
        let cs: Vec<Formula> = match d {
            Formula::And(cs) => cs.clone(),
            c => vec![c.clone()],
        };
        let mut free = Vec::new();
        let mut on_y = false;
        for c in cs {
            let mut vs = BTreeSet::new();
            c.vars(&mut vs);
            if !vs.contains(&y) {
                free.push(c);
            } else if vs.len() == 1 {
                on_y = true;
            } else {
                return None;
            }
        }
        Some((free, on_y))
    };
    let [d1, d2] = ds else {
        return false;
    };
    match (parts(d1), parts(d2)) {
        (Some((a, true)), Some((b, true))) => match (a.as_slice(), b.as_slice()) {
            ([x], [Formula::Not(z)]) | ([Formula::Not(z)], [x]) => **z == *x,
            _ => false,
        },
        _ => false,
    }
}

/// The type at a point without what the rest of the function does not use: registers it
/// neither reads nor needs to exist, the flags if it does not read them, and the facts not
/// connected (through shared variables) to the registers it reads, the flags, the
/// capabilities and the static data. Weaker, so the Lean checker's edge checks still hold;
/// smaller, so its kernel checks are cheaper. Not trusted.
fn forget(t: &Ty, nd: Need, base: &std::collections::BTreeSet<Var>) -> Ty {
    let mut out = Ty::default();
    let mut rel = base.clone();
    for (r, e) in &t.regs {
        let b = 1u32 << r;
        if nd.val & b != 0 {
            rel.extend(e.vars());
        }
        if (nd.val | nd.pres) & b != 0 {
            out.regs.insert(*r, e.clone());
        }
    }
    // the slots stay (the return reads the saved registers back from them)
    for e in t.slots.wide.values() {
        rel.extend(e.vars());
    }
    out.slots.wide = t.slots.wide.clone();
    for e in t.slots.narrow.values() {
        rel.extend(e.vars());
    }
    out.slots.narrow = t.slots.narrow.clone();
    out.extra.vdirty = t.extra.vdirty.clone();
    // the own capabilities stay, with what is known of their variables
    out.caps = t.caps.clone();
    for c in &t.caps {
        rel.extend(cap_vars(&c.cap));
    }
    if nd.flags
        && let Some(fl) = &t.extra.flags
    {
        rel.extend(fl.a.vars().chain(fl.b.vars()));
        out.extra.flags = Some(fl.clone());
    }
    // the facts connected to the relevant variables
    let fv: Vec<std::collections::BTreeSet<Var>> = t
        .facts
        .iter()
        .map(|p| {
            let mut s = std::collections::BTreeSet::new();
            p.vars(&mut s);
            s
        })
        .collect();
    let mut keep = vec![false; t.facts.len()];
    // a case split on a value nothing uses any more (`cset`'s, after its register is
    // overwritten): an `or` fact with a variable `y` outside the live ones that no other fact
    // mentions but for bounds on `y` alone. Dropped with those bounds (a weakening; for
    // `cset`'s split, `y ≡ 0 or y ≡ 1` under one condition or the other, nothing is lost). Left
    // in, eight of them in a row cost 2^8 cases at the next entailment (musl memchr).
    let mut dropped = vec![false; t.facts.len()];
    // the values the type still holds (a register kept only to exist still holds its value)
    let mut held = rel.clone();
    for e in out.regs.values() {
        held.extend(e.vars());
    }
    for (i, p) in t.facts.iter().enumerate() {
        let Formula::Or(ds) = p else {
            continue;
        };
        let dead = fv[i].iter().find(|y| {
            !held.contains(y)
                && fv
                    .iter()
                    .enumerate()
                    .all(|(j, vs)| j == i || !vs.contains(y) || vs.len() == 1)
                && split_on(ds, **y)
        });
        if let Some(y) = dead {
            dropped[i] = true;
            for (j, vs) in fv.iter().enumerate() {
                if vs.len() == 1 && vs.contains(y) {
                    dropped[j] = true;
                }
            }
        }
    }
    loop {
        let mut grew = false;
        for (i, vs) in fv.iter().enumerate() {
            if !keep[i] && !dropped[i] && (vs.is_empty() || vs.iter().any(|v| rel.contains(v))) {
                keep[i] = true;
                rel.extend(vs.iter().copied());
                grew = true;
            }
        }
        if !grew {
            break;
        }
    }
    out.facts = t
        .facts
        .iter()
        .zip(&keep)
        .filter(|(_, k)| **k)
        .map(|(p, _)| p.clone())
        .collect();
    out
}

/// An `inv` or `join` point: its type, measure, bound variables, line, and whether it is a
/// loop head.
#[derive(Clone)]
struct Annotated(Ty, Option<Lin>, Vec<Var>, usize, bool);

fn check_fn(
    names: &mut Names,
    sig: &Sig,
    f: &Func,
    scope: &Scope,
    st: &Statics,
    callees: &BTreeMap<String, Sig>,
    natural: bool,
) -> FnResult {
    let t0 = std::time::Instant::now();
    let mut res = FnResult {
        name: f.name.clone(),
        kind: sig.kind,
        sig: Some(sig.clone()),
        error: None,
        types: vec![None; f.instrs.len()],
        reg_var: vec![],
        loops: vec![],
        fresh: 0,
        nqueries: 0,
        micros: 0,
        callees: vec![],
        blrs: vec![],
        tau: vec![],
        v_var: vec![],
    };
    for p in &f.instrs {
        if let Ins::Bl { callee } | Ins::TailCall { callee } = &p.ins
            && !res.callees.contains(callee)
        {
            res.callees.push(callee.clone());
        }
    }
    let r = check_body(names, sig, f, scope, st, callees, natural, &mut res);
    if let Err(e) = r {
        res.error = Some(e);
    }
    res.micros = t0.elapsed().as_micros();
    res
}

fn profile_sig(sig: &Sig) -> Result<(), String> {
    if sig.frame.is_some() {
        return Err("'frame' is not in the AArch64 profile yet".into());
    }
    for b in &sig.borrow {
        match &b.kind {
            CapKind::Token(_) if b.guard != Formula::True => {
                return Err("a borrowed token is unguarded (AArch64 profile)".into());
            }
            CapKind::Bytes { heap: true, .. } => {
                return Err(
                    "a borrowed heap unit is not in the AArch64 profile yet (take it)".into(),
                );
            }
            _ => {}
        }
        if b.out_fields.is_some() {
            return Err("exit fields are not in the AArch64 profile yet".into());
        }
    }
    for t in &sig.take {
        match &t.kind {
            CapKind::Token(_) => {
                return Err("taken tokens are not in the AArch64 profile yet".into());
            }
            CapKind::Bytes {
                heap: true,
                fields,
                u8s,
                mode,
                ..
            } if !fields.is_empty() || !u8s.is_empty() || *mode != crate::syntax::Mode::Rw => {
                return Err("a taken heap unit is rw without fields (AArch64 profile)".into());
            }
            _ => {}
        }
    }
    for c in &sig.give {
        let ok = c.guard == Formula::True
            && matches!(&c.kind, CapKind::Bytes { fields, u8s, heap, base, len, .. }
                if fields.is_empty() && u8s.is_empty() && !heap
                    && base.vars().chain(len.vars())
                        .all(|v| sig.params.contains(&v) || sig.out_vars.contains(&v)));
        if !ok {
            return Err("a given capability is an unguarded byte range without fields, in the parameters and 'out' variables (AArch64 profile)".into());
        }
    }
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn check_body(
    names: &mut Names,
    sig: &Sig,
    f: &Func,
    scope: &Scope,
    st: &Statics,
    callees: &BTreeMap<String, Sig>,
    natural: bool,
    res: &mut FnResult,
) -> F<()> {
    let line0 = f.line;
    if let Err(m) = profile_sig(sig) {
        return Err(CheckError {
            rule: Rule::Sig,
            line: sig.line,
            msg: m,
            callee: None,
        });
    }
    let n = f.instrs.len();
    // a computed jump (a jump table's `br`): outside the profile, as on RISC-V
    if let Some(p) = f
        .instrs
        .iter()
        .find(|p| matches!(&p.ins, Ins::Other { mnemonic } if mnemonic == "br"))
    {
        return Err(CheckError {
            rule: Rule::Profile,
            line: p.line,
            msg: "a computed jump ('br', a jump table) is outside the profile; compile with -fno-jump-tables".into(),
            callee: None,
        });
    }
    // entry values of the kept registers
    let reg_var: Vec<(u8, Var)> = KEPT
        .iter()
        .map(|r| {
            (
                *r,
                names.fresh(&format!("{}₀", Target::Aarch64.reg_name(Reg(*r)))),
            )
        })
        .collect();
    res.reg_var = reg_var.clone();
    // entry low halves of v8 to v15, when the function writes one (the Lean `Fn.vVar`)
    let v_var: BTreeMap<u8, Var> = if f.instrs.iter().any(|p| vwrites(&p.ins) != 0) {
        (8..16u8)
            .map(|i| (i, names.fresh(&format!("d{i}₀"))))
            .collect()
    } else {
        BTreeMap::new()
    };
    res.v_var = v_var.iter().map(|(i, x)| (*i, *x)).collect();
    // the loop structure: the order τ, each point's position in it, the back edges and each
    // loop head's body (natural loops, or address intervals with `--loops interval`)
    let Structure {
        order,
        pos,
        back: back_edges,
        bodies,
    } = structure(f, natural)?;
    // each loop's last point in τ
    let last_of = |h: usize| {
        bodies[&h]
            .iter()
            .map(|k| pos[*k])
            .max()
            .map(|p| order[p])
            .unwrap()
    };
    let spans: BTreeMap<usize, usize> = bodies.keys().map(|h| (*h, last_of(*h))).collect();
    // annotations, in the order of the code (an enclosing loop's head comes first)
    let mut ann: BTreeMap<usize, Annotated> = BTreeMap::new();
    let mut bound_names: BTreeMap<usize, Vec<(String, Var)>> = BTreeMap::new();
    let mut ann_slots: BTreeMap<usize, Vec<(i64, u8, Lin)>> = BTreeMap::new();
    let mut inv_order: Vec<(&usize, &(crate::syntax::SInv, usize))> = f.invs.iter().collect();
    inv_order.sort_by_key(|(ix, _)| pos[**ix]);
    for (ix, (inv, line)) in inv_order {
        let mut sc = scope.clone();
        for (h, last) in &spans {
            if pos[*h] < pos[*ix]
                && pos[*ix] <= pos[*last]
                && let Some(vs) = bound_names.get(h)
            {
                for (n, v) in vs {
                    sc.insert(n.clone(), *v);
                }
            }
        }
        let mut vs = Vec::new();
        let (t, meas, sl) =
            annot_ty(inv, &sc, &reg_var, names, &mut vs).map_err(|m| CheckError {
                rule: Rule::Syntax,
                line: *line,
                msg: m,
                callee: None,
            })?;
        if !sl.is_empty() {
            ann_slots.insert(*ix, sl);
        }
        bound_names.insert(
            *ix,
            inv.vars.iter().cloned().zip(vs.iter().copied()).collect(),
        );
        let mut t = t;
        t.facts
            .extend(st.lo_facts.iter().chain(&st.sym_facts).cloned());
        ann.insert(*ix, Annotated(t, meas, vs, *line, inv.is_loop));
    }
    // loops: the heads of back edges, with their annotation's measure
    let mut loops: Vec<Loop> = Vec::new();
    for (k, j) in &back_edges {
        let (k, j) = (*k, *j);
        match ann.get(&j) {
            Some(Annotated(_, meas, vs, line, true)) => {
                // a `partial` function's loops need no measure (the Lean `edgeOk` skips it)
                let m = match meas {
                    Some(m) => m.clone(),
                    None if sig.partial => Lin::konst(0),
                    None => {
                        return Err(CheckError {
                            rule: Rule::LoopDecreases,
                            line: *line,
                            msg: "a loop needs 'decreases' (or the function 'partial')".into(),
                            callee: None,
                        });
                    }
                };
                if !loops.iter().any(|l| l.head == j) {
                    loops.push(Loop {
                        head: j,
                        last: spans[&j],
                        vars: vs.clone(),
                        meas: m,
                    });
                }
            }
            _ => {
                return Err(CheckError {
                    rule: Rule::LoopInv,
                    line: f.instrs[k].line,
                    msg: if natural {
                        "a back edge goes to a point without a loop invariant ('inv')".into()
                    } else {
                        "a backward branch goes to a point without a loop invariant ('inv')".into()
                    },
                    callee: None,
                });
            }
        }
    }
    loops.sort_by_key(|l| pos[l.head]);
    res.tau = if order.iter().enumerate().all(|(i, k)| i == *k) {
        vec![]
    } else {
        order.clone()
    };
    // the numbering: every variable so far is below `fresh`
    let fresh = names.len() as u32;
    res.fresh = fresh;
    res.loops = loops.clone();
    // the held capabilities: borrowed, then taken (the Lean `entryCaps`)
    let caps: Vec<SigCap> = sig.borrow.iter().chain(&sig.take).cloned().collect();
    let mut ck = Ck {
        names,
        sig,
        f,
        caps,
        fresh,
        nqueries: 0,
        st,
        sp0: reg_var.iter().find(|p| p.0 == 31).unwrap().1,
        callees,
        reg_var: reg_var.clone(),
        blr_targets: BTreeMap::new(),
        v_var,
    };
    // the entry type
    let mut init = Ty::default();
    for (r, e) in &sig.ins {
        init.regs.insert(r.0, e.clone());
    }
    for (r, x) in &reg_var {
        init.regs.entry(*r).or_insert(Lin::var(*x));
    }
    init.facts
        .extend(sig.pre.iter().cloned().flat_map(Formula::conjuncts));
    init.facts.extend(st.lo_facts.iter().cloned());
    let spv = Lin::var(reg_var.iter().find(|p| p.0 == 31).unwrap().1);
    init.facts.push(Formula::Ge(spv.clone()));
    init.facts
        .push(Formula::lt(&spv, &Lin::konst(TWO64)).unwrap());
    init.facts.push(Formula::Dvd(16, spv.clone()));
    init.facts
        .push(Formula::le(&Lin::konst(sig.stack), &spv).unwrap());
    // the tokens and heap units: own capabilities from the entry (the Lean `ownInit`)
    init.caps = sig
        .borrow
        .iter()
        .chain(&sig.take)
        .enumerate()
        .filter(|(_, c)| !is_static(c))
        .map(|(i, c)| HCap {
            id: i,
            cap: SigCap {
                out_fields: None,
                ..c.clone()
            },
            origin: Some(i),
        })
        .collect();
    if n == 0 {
        return ck.err(Rule::Cfg, line0, "a function with no instructions");
    }
    // what each point needs, and the variables always relevant: the capabilities' and the
    // static data's
    let span_of = |k: usize| -> Option<&[usize]> {
        loops
            .iter()
            .any(|l| l.head == k)
            .then(|| bodies[&k].as_slice())
    };
    let annotated: BTreeMap<usize, Ty> = ann
        .iter()
        .map(|(k, a)| {
            // every register it may inherit, for the needs analysis
            let mut t = a.0.clone();
            let mut wr = 0u32;
            if let Some(body) = span_of(*k) {
                for &i in body {
                    wr |= writes(&f.instrs[i].ins).0;
                }
            }
            for r in 0..32u8 {
                if wr & (1 << r) == 0 {
                    t.regs.entry(r).or_default();
                }
            }
            (*k, t)
        })
        .collect();
    let need = needs(f, sig, &annotated, callees);
    let mut inherited: std::collections::BTreeSet<usize> = Default::default();
    let mut base_vars: std::collections::BTreeSet<Var> = Default::default();
    for c in sig.borrow.iter().chain(&sig.take) {
        let mut s = std::collections::BTreeSet::new();
        c.guard.vars(&mut s);
        base_vars.extend(s);
        if let CapKind::Bytes { base, len, .. } = &c.kind {
            base_vars.extend(base.vars().chain(len.vars()));
        }
    }
    base_vars.extend(st.sym_var.values().copied());
    for l in st.lo.values() {
        base_vars.extend(l.vars());
    }
    let mut incoming: Vec<Vec<Ty>> = vec![vec![]; n];
    incoming[0].push(init);
    let mut back: Vec<(usize, usize, Ty)> = Vec::new();
    for &k in &order {
        let line = f.instrs[k].line;
        // an incoming type that is contradictory comes from a path never taken: the join does
        // not follow it (the Lean `edgeOk` accepts an edge whose type entails false), so a dead
        // path does not weaken the type here. All of them contradictory: kept as they are.
        if incoming[k].len() > 1 {
            let live: Vec<Ty> = incoming[k]
                .iter()
                .filter(|t| !ck.ent(t, &Formula::False))
                .cloned()
                .collect();
            if !live.is_empty() && live.len() < incoming[k].len() {
                incoming[k] = live;
            }
        }
        if ann.contains_key(&k) && inherited.insert(k) {
            let typed: u32 = f.invs[&k].0.regs.iter().map(|r| 1u32 << r.reg.0).sum();
            let a = ann.get_mut(&k).unwrap();
            // kept registers the annotation does not type default to their entry values;
            // inheriting replaces the default when the incoming types agree
            let mut base = a.0.clone();
            for (r, _) in reg_var.iter() {
                if typed & (1 << r) == 0 {
                    base.regs.remove(r);
                }
            }
            a.0 = inherit(f, &base, typed, span_of(k), &incoming[k]);
            // the annotation's slots, at the point's sp (`sp₀ + d`)
            if let Some(sl) = ann_slots.get(&k) {
                let d =
                    a.0.regs
                        .get(&31)
                        .and_then(|e| e.sub(&Lin::var(ck.sp0))?.as_const());
                let Some(d) = d.and_then(|d| i64::try_from(d).ok()) else {
                    return ck.err(
                        Rule::StackShape,
                        a.3,
                        "a slot type needs sp at a known offset from the entry sp here",
                    );
                };
                for (c, w, e) in sl {
                    if *w == 4 {
                        a.0.slots.narrow.insert(d + c, e.clone());
                    } else {
                        a.0.slots.wide.insert(d + c, e.clone());
                    }
                }
            }
        }
        let ty = if let Some(Annotated(t, _, vs, aline, _)) = ann.get(&k).cloned() {
            for s in &incoming[k] {
                let th = ck.instantiate(s, &t, &vs);
                if let Err(m) = ck.sub(s, &th, &t) {
                    return ck.err(
                        Rule::LoopInv,
                        aline,
                        format!("the invariant does not hold on entry: {m}"),
                    );
                }
            }
            Some(t)
        } else if incoming[k].is_empty() {
            None
        } else if incoming[k].len() == 1 {
            Some(incoming[k][0].clone())
        } else {
            Some(join(&incoming[k], ck.names))
        };
        let ty = match ty {
            Some(t) if !ann.contains_key(&k) => Some(forget(&t, need[k], &base_vars)),
            t => t,
        };
        res.types[k] = ty.clone();
        let Some(s) = ty else { continue };
        match ck.step(k, &s)? {
            None => ret_check(&mut ck, &s, &reg_var, line)?,
            Some(outs) => {
                for (j, t) in outs {
                    if j >= n {
                        return ck.err(
                            Rule::Cfg,
                            line,
                            "control falls off the end of the function",
                        );
                    }
                    if pos[j] <= pos[k] {
                        back.push((k, j, t));
                    } else {
                        incoming[j].push(t);
                    }
                }
            }
        }
    }
    // backward edges: the invariant again, and the measure (not along a dead path)
    for (k, j, s) in back {
        let line = f.instrs[k].line;
        if ck.ent(&s, &Formula::False) {
            continue;
        }
        let Annotated(t, meas, vs, aline, _) = ann.get(&j).cloned().unwrap();
        let th = ck.instantiate(&s, &t, &vs);
        if let Err(m) = ck.sub(&s, &th, &t) {
            return ck.err(
                Rule::LoopInv,
                aline,
                format!("the invariant does not hold after an iteration: {m}"),
            );
        }
        if ck.sig.partial {
            continue;
        }
        let Some(m) = meas else { continue };
        let mt = m.subst_all(&th).unwrap_or_default();
        if !ck.ent(&s, &Formula::Ge(m.clone())) {
            return ck.err(
                Rule::LoopDecreases,
                line,
                format!("the measure {} may be negative", ck.show(&m)),
            );
        }
        if !ck.ent(&s, &Formula::lt(&mt, &m).unwrap_or(Formula::False)) {
            return ck.err(
                Rule::LoopDecreases,
                line,
                format!(
                    "the measure {} does not decrease (next: {})",
                    ck.show(&m),
                    ck.show(&mt)
                ),
            );
        }
    }
    res.nqueries = ck.nqueries;
    for (k, g) in &ck.blr_targets {
        if !res.callees.contains(g) {
            res.callees.push(g.clone());
        }
        res.blrs.push((*k, vec![g.clone()]));
    }
    Ok(())
}

/// The return: the kept registers hold their entry values, the `out` registers and the exit
/// constraint hold (the Lean `retOk`).
fn ret_check(ck: &mut Ck, s: &Ty, reg_var: &[(u8, Var)], line: usize) -> F<()> {
    ret_kept(ck, s, reg_var, line)?;
    ret_out(ck, s, line)
}

/// The kept registers hold their entry values (the Lean `retKept`).
fn ret_kept(ck: &mut Ck, s: &Ty, reg_var: &[(u8, Var)], line: usize) -> F<()> {
    for (r, x) in reg_var {
        let ok = match s.regs.get(r) {
            Some(e) => ck.ent_eqmod(s, e, &Lin::var(*x)),
            None => false,
        };
        if !ok {
            return ck.err(
                Rule::RetPreserved,
                line,
                format!(
                    "{} is not its entry value",
                    Target::Aarch64.reg_name(Reg(*r))
                ),
            );
        }
    }
    if let Some(v) = s.extra.vdirty.iter().next() {
        return ck.err(
            Rule::RetPreserved,
            line,
            format!("the low half of v{v} is not its entry value (save and restore it with a d register in the stack)"),
        );
    }
    Ok(())
}

/// The `out` registers and the exit constraint hold (the Lean `retOut`).
fn ret_out(ck: &mut Ck, s: &Ty, line: usize) -> F<()> {
    let sig = ck.sig;
    // the borrowed tokens are held again (the Lean `retOut`)
    for (i, b) in sig.borrow.iter().enumerate() {
        if is_static(b) {
            continue;
        }
        let c = HCap {
            id: i,
            cap: SigCap {
                out_fields: None,
                ..b.clone()
            },
            origin: Some(i),
        };
        if !s.caps.contains(&c) {
            return ck.err(
                Rule::RetOut,
                line,
                "a borrowed token or heap unit is not held at the return",
            );
        }
    }
    let mut target = Ty::default();
    for (r, e) in &sig.outs {
        target.regs.insert(r.0, e.clone());
    }
    let th = ck.instantiate(s, &target, &sig.out_vars);
    if let Err(m) = ck.sub(s, &th, &target) {
        return ck.err(Rule::RetOut, line, m);
    }
    for p in &sig.post {
        let q = p
            .map_lin(&mut |e| e.subst_all(&th))
            .unwrap_or(Formula::False);
        if !ck.ent(s, &q) {
            return ck.err(
                Rule::RetOut,
                line,
                format!("the exit constraint {} does not hold", q.display(ck.names)),
            );
        }
    }
    // the given ranges: each inside a taken one, apart where one is written (the Lean
    // `givesOk`)
    let ovf = || CheckError {
        rule: Rule::Syntax,
        line,
        msg: "overflow in an index expression".into(),
        callee: None,
    };
    let mut gives: Vec<(Lin, Lin, bool, usize)> = Vec::new();
    for c in &sig.give {
        let CapKind::Bytes {
            base, len, mode, ..
        } = &c.kind
        else {
            unreachable!("profile_sig");
        };
        let b = base.subst_all(&th).ok_or_else(ovf)?;
        let l = len.subst_all(&th).ok_or_else(ovf)?;
        let e = b.add(&l).ok_or_else(ovf)?;
        let mut from = None;
        for (i, t) in sig.take.iter().enumerate() {
            let CapKind::Bytes {
                base: tb,
                len: tl,
                mode: tm,
                ..
            } = &t.kind
            else {
                continue;
            };
            if matches!(&t.kind, CapKind::Bytes { heap: true, .. }) {
                continue;
            }
            if !ck.ent(s, &t.guard) {
                continue;
            }
            if *mode == crate::syntax::Mode::Rw && *tm != crate::syntax::Mode::Rw {
                continue;
            }
            let te = tb.add(tl).ok_or_else(ovf)?;
            let inside = Formula::and(vec![
                Formula::le(tb, &b).ok_or_else(ovf)?,
                Formula::le(&e, &te).ok_or_else(ovf)?,
                Formula::Ge(l.clone()),
            ]);
            if ck.ent(s, &inside) {
                from = Some(i);
                break;
            }
        }
        let Some(i) = from else {
            return ck.err(
                Rule::RetOut,
                line,
                format!(
                    "the given range [{}, {} + {}) is not inside a taken one",
                    ck.show(&b),
                    ck.show(&b),
                    ck.show(&l)
                ),
            );
        };
        gives.push((b, l, *mode == crate::syntax::Mode::Rw, i));
    }
    for (i, p) in gives.iter().enumerate() {
        for (j, q) in gives.iter().enumerate() {
            if i == j || p.3 != q.3 || (!p.2 && !q.2) {
                continue;
            }
            let pe = p.0.add(&p.1).ok_or_else(ovf)?;
            let qe = q.0.add(&q.1).ok_or_else(ovf)?;
            let apart = Formula::or(vec![
                Formula::le(&pe, &q.0).ok_or_else(ovf)?,
                Formula::le(&qe, &p.0).ok_or_else(ovf)?,
            ]);
            if !ck.ent(s, &apart) {
                return ck.err(
                    Rule::RetOut,
                    line,
                    "two given ranges from one taken range, one written, may overlap",
                );
            }
        }
    }
    Ok(())
}

/// Checks every function of the file that has a signature.
pub fn check_program(prog: &Program) -> Report {
    check_program_at(prog, None)
}

/// The data symbols' and the `:lo12:` values' facts, and the signature with a read-only
/// capability for each read-only symbol the function uses (as on RISC-V: readable
/// everywhere) and the image's address for each (`ℓ = address`).
fn statics_for(
    prog: &Program,
    f: &Func,
    sig: &Sig,
    sym_var: &BTreeMap<String, Var>,
    sym_addr: Option<&BTreeMap<String, u64>>,
    fn_names: &std::collections::BTreeSet<String>,
    names: &mut Names,
) -> Result<(Sig, Statics), CheckError> {
    let mut used: std::collections::BTreeSet<(SymOff, usize)> = Default::default();
    for p in &f.instrs {
        match &p.ins {
            Ins::Adr { at, .. } | Ins::AddLo12 { at, .. } => {
                used.insert((at.clone(), p.line));
            }
            Ins::Ldr {
                addr: Addr::Lo12(_, at),
                ..
            }
            | Ins::Str {
                addr: Addr::Lo12(_, at),
                ..
            } => {
                used.insert((at.clone(), p.line));
            }
            _ => {}
        }
    }
    let mut sig = sig.clone();
    let mut st = Statics::default();
    let mut seen = std::collections::BTreeSet::new();
    for (at, line) in &used {
        let Some(d) = prog.data.get(&at.sym) else {
            if fn_names.contains(&at.sym) {
                let a = match sym_addr.and_then(|m| m.get(&at.sym)) {
                    Some(a) => Lin::konst(*a as i128),
                    None => Lin::var(names.fresh(&format!("ℓ{}", at.sym))),
                };
                st.fn_addr.entry(at.sym.clone()).or_insert(a.clone());
                if !st.lo.contains_key(at) {
                    let lo = match a.as_const() {
                        Some(c) => Lin::konst((c + at.off as i128).rem_euclid(4096)),
                        None => {
                            let x = Lin::var(names.fresh("lo"));
                            st.lo_facts.extend([
                                Formula::Ge(x.clone()),
                                Formula::lt(&x, &Lin::konst(4096)).unwrap(),
                                Formula::Dvd(
                                    4096,
                                    a.add_const(at.off as i128).unwrap().sub(&x).unwrap(),
                                ),
                            ]);
                            x
                        }
                    };
                    st.lo.insert(at.clone(), lo);
                }
            }
            continue;
        };
        let err = |msg: String| CheckError {
            rule: Rule::StaticData,
            line: *line,
            msg,
            callee: None,
        };
        if let Some(why) = &d.unusable {
            return Err(err(why.clone()));
        }
        let v = sym_var[&at.sym];
        let l = Lin::var(v);
        if seen.insert(at.sym.clone()) {
            st.sym_var.insert(at.sym.clone(), v);
            let size = d.bytes.len() as i128;
            let mut fs = vec![
                Formula::Ge(l.clone()),
                Formula::le(&l.add_const(size).unwrap(), &Lin::konst(TWO64)).unwrap(),
            ];
            if d.align > 1 {
                fs.push(Formula::Dvd(d.align as i128, l.clone()));
            }
            if let Some(a) = sym_addr.and_then(|m| m.get(&at.sym)) {
                fs.push(Formula::eq(&l, &Lin::konst(*a as i128)).unwrap());
            }
            if !sig.params.contains(&v) {
                sig.params.push(v);
            }
            if d.ro {
                sig.borrow.push(SigCap {
                    guard: Formula::True,
                    kind: CapKind::Bytes {
                        base: l.clone(),
                        len: Lin::konst(size),
                        mode: crate::syntax::Mode::Ro,
                        heap: false,
                        fields: BTreeMap::new(),
                        u8s: BTreeMap::new(),
                    },
                    out_fields: None,
                });
            } else {
                let held = sig.borrow.iter().any(|c| match &c.kind {
                    CapKind::Bytes { base, .. } => base.vars().any(|x| x == v),
                    _ => false,
                });
                if !held {
                    return Err(err(format!(
                        "'{}' is writable data: the signature needs a capability for @{} (I32)",
                        at.sym, at.sym
                    )));
                }
            }
            sig.pre.extend(fs.iter().cloned());
            st.sym_facts.extend(fs);
        }
        if !st.lo.contains_key(at) {
            let lo = match sym_addr.and_then(|m| m.get(&at.sym)) {
                Some(a) => Lin::konst((*a as i128 + at.off as i128).rem_euclid(4096)),
                None => {
                    let x = Lin::var(names.fresh("lo"));
                    st.lo_facts.extend([
                        Formula::Ge(x.clone()),
                        Formula::lt(&x, &Lin::konst(4096)).unwrap(),
                        Formula::Dvd(4096, l.add_const(at.off as i128).unwrap().sub(&x).unwrap()),
                    ]);
                    x
                }
            };
            st.lo.insert(at.clone(), lo);
        }
    }
    Ok((sig, st))
}

/// `check_program` with the data symbols' linked addresses (from the image).
pub fn check_program_at(prog: &Program, sym_addr: Option<&BTreeMap<String, u64>>) -> Report {
    check_program_loops(prog, sym_addr, true)
}

/// `check_program_at` with the loop rule: natural loops (`natural`, RISC-V's default) or
/// address intervals (`--loops interval`).
pub fn check_program_loops(
    prog: &Program,
    sym_addr: Option<&BTreeMap<String, u64>>,
    natural: bool,
) -> Report {
    let mut names = Names::default();
    let mut global = Vec::new();
    // a variable for each usable data symbol's address; `@sym` in signatures
    let mut sym_var: BTreeMap<String, Var> = BTreeMap::new();
    for (name, d) in &prog.data {
        if d.unusable.is_none() {
            let clean: String = name
                .chars()
                .filter(|c| c.is_alphanumeric() || *c == '_')
                .collect();
            sym_var.insert(name.clone(), names.fresh(&format!("ℓ{clean}")));
        }
    }
    let syms: Scope = sym_var.iter().map(|(n, v)| (format!("@{n}"), *v)).collect();
    let mut sigs: BTreeMap<String, Sig> = BTreeMap::new();
    for (s, line) in &prog.sigs {
        match sig::resolve_for(s, *line, &mut names, &syms, Target::Aarch64) {
            Ok(g) => {
                sigs.insert(g.name.clone(), g);
            }
            Err(m) => global.push(CheckError {
                rule: Rule::Sig,
                line: *line,
                msg: m,
                callee: None,
            }),
        }
    }
    // each safe function's signature with its static data (what a caller instantiates), then
    // the functions
    let mut prepared: BTreeMap<String, Result<(Sig, Statics), CheckError>> = BTreeMap::new();
    let fn_names: std::collections::BTreeSet<String> = sigs.keys().cloned().collect();
    for f in &prog.funcs {
        let Some(sig) = sigs.get(&f.name) else {
            continue;
        };
        if sig.kind == FnKind::Safe {
            prepared.insert(
                f.name.clone(),
                statics_for(prog, f, sig, &sym_var, sym_addr, &fn_names, &mut names),
            );
        }
    }
    let mut callees = sigs.clone();
    for (n, r) in &prepared {
        if let Ok((g, _)) = r {
            callees.insert(n.clone(), g.clone());
        }
    }
    let mut funcs = Vec::new();
    for f in &prog.funcs {
        let Some(sig) = sigs.get(&f.name).cloned() else {
            continue;
        };
        if sig.kind != FnKind::Safe {
            funcs.push(FnResult {
                name: f.name.clone(),
                kind: sig.kind,
                sig: Some(sig),
                error: None,
                types: vec![],
                reg_var: vec![],
                loops: vec![],
                fresh: 0,
                nqueries: 0,
                micros: 0,
                callees: vec![],
                blrs: vec![],
                tau: vec![],
                v_var: vec![],
            });
            continue;
        }
        // the signature's names and the data symbols' addresses (`@sym`), for the annotations
        let mut scope = syms.clone();
        for (v, n) in &sig.src_names {
            scope.insert(n.clone(), *v);
        }
        match prepared.remove(&f.name).expect("prepared above") {
            Ok((sig, st)) => funcs.push(check_fn(
                &mut names, &sig, f, &scope, &st, &callees, natural,
            )),
            Err(e) => funcs.push(FnResult {
                name: f.name.clone(),
                kind: sig.kind,
                sig: Some(sig),
                error: Some(e),
                types: vec![],
                reg_var: vec![],
                loops: vec![],
                fresh: 0,
                nqueries: 0,
                micros: 0,
                callees: vec![],
                blrs: vec![],
                tau: vec![],
                v_var: vec![],
            }),
        }
    }
    for (name, s) in &sigs {
        if s.kind == FnKind::Safe && !prog.funcs.iter().any(|f| &f.name == name) {
            global.push(CheckError {
                rule: Rule::Sig,
                line: s.line,
                msg: format!("signature for '{name}', which the file does not define"),
                callee: None,
            });
        }
    }
    Report {
        global,
        funcs,
        names,
        callees,
    }
}
