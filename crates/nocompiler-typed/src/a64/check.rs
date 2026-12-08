//! The AArch64 checker: types every point of a function by the rules of the Lean checker
//! (lean/NoCompiler/A64/Check.lean), one for one, and records them for the export.
//!
//! The rules are the Lean ones so that the record this writes is the one `A64.Fn.check`
//! re-checks; this side adds the error messages and the joins. A type is the registers'
//! values modulo 2^64 (a register not listed is any word), facts, and the flags as the
//! operands of the last `adds`/`subs`. Fresh variables are numbered as the Lean rules number
//! them (`freshAt`), so the record's types and the Lean rules' agree variable for variable.

use super::parse::{AddSubOp, Addr, Cond, Ext, Func, Ins, Label, Program, SymOff, ValOp, XReg};
use crate::diagnostic::{CheckError, Rule};
use crate::formula::Formula;
use crate::isa::Reg;
use crate::lin::{Lin, Names, TWO64, Var};
use crate::point::{
    BindingMismatch, Point, check_bindings, check_facts, intersect_slots, slots_after_write,
    solve_affine_bindings,
};
use crate::sig::{self, CapKind, Scope, Sig, SigCap};
use crate::syntax::{FnKind, SInv};
use crate::target::Target;
use crate::transfer::{
    Access, AccessProof, AddSub, Arithmetic, Demand as Need, Indexing, Operand, RegisterEffect,
    branch, register_mask,
};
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

/// Saved 8-byte and 4-byte values at entry-SP-relative offsets.
pub type A64Slots = crate::point::StackSlots<i64>;

#[derive(Clone, Debug, PartialEq, Eq, Default)]
pub struct A64Point {
    pub flags: Option<Flags>,
    /// Low halves of v8–v15 that may differ from their entry values.
    pub vdirty: BTreeSet<u8>,
}

/// Own capabilities record the originating entry clause, if any.
pub type HCap = crate::point::HeldCapability<usize, Option<usize>>;

/// A capability whose meaning depends on no token footprint: a byte range that is not a heap
/// unit (the Lean `isStatic`).
pub fn is_static(c: &SigCap) -> bool {
    matches!(&c.kind, CapKind::Bytes { heap, .. } if !heap)
}

/// The registers whose entry values are kept: x30, then x19 to x29 and sp (the Lean
/// `keptRegs` order).
pub const KEPT: [u8; 13] = [30, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31];

/// The registers a callee gives back unchanged: x19 to x29 and sp (the Lean `preservedRegs`).
pub const PRESERVED: [u8; 12] = [19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31];

/// A callee the call rule takes (the Lean `calleeOk`).
fn callee_ok(g: &Sig) -> Result<(), String> {
    // what the callee gives is not used: without tokens a given range lies in a taken one
    for b in g.entry_caps() {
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
        let scoped = sig::cap_vars(&c.guard, &c.kind)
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
            None => crate::presburger::pinned(y, &pre).map(Lin::konst),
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
                s.caps.iter().find_map(|d| match &d.kind {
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
    /// The last instruction is a `bl` (to a callee that does not return): the Lean `lastCall`.
    pub last_call: bool,
}

impl FnResult {
    fn new(name: String, sig: Sig, instructions: usize) -> Self {
        Self {
            name,
            kind: sig.kind,
            sig: Some(sig),
            error: None,
            types: vec![None; instructions],
            reg_var: vec![],
            loops: vec![],
            fresh: 0,
            nqueries: 0,
            micros: 0,
            callees: vec![],
            blrs: vec![],
            tau: vec![],
            v_var: vec![],
            last_call: false,
        }
    }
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

// Base, length, mode and source capability index.
type Loan = (Lin, Lin, crate::syntax::Mode, usize);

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
            .flat_map(|c| sig::cap_vars(&c.guard, &c.kind))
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

fn immediate_address(base: Lin, offset: i64, indexing: Indexing) -> (Lin, Option<Lin>) {
    crate::transfer::address::<std::convert::Infallible>(
        base,
        &Lin::konst(offset as i128),
        indexing,
        || Ok(Lin::default()),
    )
    .expect("AArch64 addresses fall back on overflow")
}

fn index_overflow(line: usize) -> CheckError {
    CheckError::new(Rule::Syntax, line, "overflow in an index expression")
}

impl Ck<'_> {
    fn err<T>(&self, rule: Rule, line: usize, msg: impl Into<String>) -> F<T> {
        Err(CheckError::new(rule, line, msg))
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
            .chain(s.caps.iter().map(|c| c.clause()))
            .collect()
    }

    /// The hypotheses of a query: the facts, and what each capability gives (as `STy.hyps`).
    fn hyps(&self, s: &Ty) -> Vec<Formula> {
        let static_caps = self
            .caps
            .iter()
            .filter(|c| is_static(c))
            .map(|c| (&c.guard, &c.kind));
        let own_caps = s.caps.iter().map(|c| (&c.guard, &c.kind));
        let mut hyps = s.facts.clone();
        hyps.extend(static_caps.chain(own_caps).filter_map(|(guard, kind)| {
            crate::transfer::capability_facts(
                guard,
                kind,
                crate::transfer::CapabilityValidity::RangeBounds,
                TWO64,
            )
        }));
        hyps
    }

    fn ent(&mut self, s: &Ty, goal: &Formula) -> bool {
        self.nqueries += 1;
        crate::presburger::query(
            crate::presburger::QueryPolicy::ExactFacts(&s.facts),
            goal,
            || self.hyps(s),
        )
        .0
    }

    fn ent_eqmod(&mut self, s: &Ty, a: &Lin, b: &Lin) -> bool {
        crate::transfer::equal_modulo(a, b, TWO64, |g| self.ent(s, g))
    }

    /// As the Lean `freshAt`.
    fn fresh_at(&mut self, s: &Ty) -> Var {
        let v = self.fresh.max(s.max_var() + 1);
        self.names.ensure(Var(v))
    }

    fn read(&self, s: &Ty, r: XReg) -> Option<Lin> {
        match r {
            XReg::Zr => Some(Lin::konst(0)),
            _ => r.num().and_then(|n| s.regs.get(&n).cloned()),
        }
    }

    /// Write `e` to `rd`; xzr drops it; sp is not written by these rules.
    fn write(&self, s: &Ty, rd: XReg, e: Lin, _line: usize) -> F<Ty> {
        let mut t = s.clone();
        if let Some(reg) = rd.num() {
            t.regs.insert(reg, e);
        }
        Ok(t)
    }

    fn write_any(&self, s: &Ty, rd: XReg, x: Var, line: usize) -> F<Ty> {
        if rd == XReg::Zr {
            return self.write(s, rd, Lin::var(x), line);
        }
        self.write_below(s, rd, x, TWO64, line)
    }

    fn write_below(&self, s: &Ty, rd: XReg, x: Var, bound: i128, line: usize) -> F<Ty> {
        let value = Lin::var(x);
        let mut t = self.write(s, rd, value.clone(), line)?;
        t.facts
            .splice(0..0, Formula::unsigned_bounds(&value, bound).unwrap());
        Ok(t)
    }

    fn aligned_stack_access(&mut self, s: &Ty, base: XReg, line: usize) -> F<()> {
        if base == XReg::Sp {
            let sp = s.regs.get(&31).cloned().unwrap_or_default();
            if !self.ent(s, &Formula::Dvd(16, sp)) {
                return self.err(
                    Rule::StackShape,
                    line,
                    "an access through sp needs sp 16-byte aligned",
                );
            }
        }
        Ok(())
    }

    /// The type after writing to `rd` a value below 2^32 congruent to `e` modulo 2^32 (the Lean
    /// `write32`).
    fn write32(&self, s: &Ty, rd: XReg, x: Var, e: &Lin, line: usize) -> F<Ty> {
        // as the Lean `write32`: the facts even when `rd` is the zero register (`cmp w…`)
        let value = Lin::var(x);
        let mut t = self.write(s, rd, value.clone(), line)?;
        let facts = crate::transfer::representative_facts(
            &value,
            1i128 << 32,
            false,
            e.sub(&value).unwrap_or_default(),
        )
        .unwrap();
        t.facts.splice(0..0, facts);
        Ok(t)
    }

    fn add_sub(
        &mut self,
        s: &Ty,
        op: AddSubOp,
        rd: XReg,
        operands: (Operand<XReg>, Operand<XReg>),
        w32: bool,
        line: usize,
    ) -> F<Ty> {
        let op_value = AddSub {
            lhs: operands.0,
            rhs: operands.1,
            subtract: op.is_sub(),
        };
        let value = op_value
            .evaluate(|r| self.read(s, r))
            .map_err(|_| index_overflow(line))?;
        match value {
            Some(Arithmetic {
                lhs: a,
                rhs: b,
                value: res,
            }) => {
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
            None => {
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

    fn conditional(
        s: &Ty,
        taken: usize,
        next: usize,
        conditions: Option<(Vec<Formula>, Formula, Formula)>,
    ) -> Vec<(usize, Ty)> {
        let (facts, yes, no) = match conditions {
            Some((facts, yes, no)) => (facts, Some(yes), Some(no)),
            None => (vec![], None, None),
        };
        branch(s, [(taken, yes), (next, no)], &facts, |point, facts| {
            let mut point = point.clone();
            point.facts.splice(0..0, facts);
            Some(point)
        })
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
                let operands = (
                    Operand::Register(*rn),
                    Operand::ScaledRegister(*rm, 1i128 << lsl),
                );
                vec![(next, self.add_sub(s, *op, *rd, operands, *w32, line)?)]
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
                let imm = if *sh {
                    *imm as i128 * 4096
                } else {
                    *imm as i128
                };
                let operands = (Operand::Register(*rn), Operand::Immediate(imm));
                vec![(next, self.add_sub(s, *op, *rd, operands, *w32, line)?)]
            }
            Ins::Cbz {
                nz,
                rt,
                target,
                w32,
            } => {
                let j = self.target(target);
                let conditions = self.read(s, *rt).map(|e| {
                    // The register at the instruction's width is zero.
                    let z = Formula::Dvd(if *w32 { 1i128 << 32 } else { TWO64 }, e);
                    let (taken, fall) = crate::transfer::branch_guards(z, !*nz);
                    (vec![], taken, fall)
                });
                Self::conditional(s, j, next, conditions)
            }
            Ins::BCond { cond, target } => {
                let j = self.target(target);
                let info = match &s.extra.flags {
                    Some(fl) => self.cond_info(s, fl, *cond),
                    None => None,
                };
                let conditions = info.map(|(facts, p)| {
                    let not = Formula::negate(p.clone());
                    (facts, p, not)
                });
                Self::conditional(s, j, next, conditions)
            }
            Ins::Tbz {
                nz,
                rt,
                bit,
                target,
            } => {
                let j = self.target(target);
                let conditions = self.read(s, *rt).map(|e| {
                    // bit `bit` is 0 exactly when `e` modulo 2^(bit+1), a fresh `x`, is
                    // below 2^bit (Lean `succs`, `.tbz`)
                    let x = self.fresh_at(s);
                    let vx = Lin::var(x);
                    let m = 1i128 << (bit + 1);
                    let facts = crate::transfer::representative_facts(
                        &vx,
                        m,
                        false,
                        e.sub(&vx).unwrap_or_default(),
                    )
                    .unwrap();
                    let z = Formula::lt(&vx, &Lin::konst(1i128 << bit)).unwrap();
                    let (pt, pf) = crate::transfer::branch_guards(z, !*nz);
                    (facts.into(), pt, pf)
                });
                Self::conditional(s, j, next, conditions)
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
                    Addr::Offset(_, o) => immediate_address(b, o, Indexing::Offset),
                    Addr::Pre(_, o) => immediate_address(b, o, Indexing::Before),
                    Addr::Post(_, o) => immediate_address(b, o, Indexing::After),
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
                self.aligned_stack_access(s, base, line)?;
                if store {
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
                    let v = self.read(s, *rt);
                    if !self.store_keeps(s, &ea, *bytes as i128, v.as_ref()) {
                        return self.err(
                            Rule::Profile,
                            line,
                            format!(
                                "the store of {bytes} bytes at {} may break a field of a capability (neither apart from it nor the whole field with its type), or a token's validity",
                                self.show(&ea)
                            ),
                        );
                    }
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
                use crate::transfer::{LoadExtension, load_limits};
                let extension = if *signed {
                    LoadExtension::Word
                } else {
                    LoadExtension::Zero
                };
                let (_, bound) = load_limits(8, *bytes as i128, extension);
                vec![(next, self.write_below(&s1, *rt, x, bound, line)?)]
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
                let (base, off, indexing) = match *addr {
                    Addr::Offset(b, o) => (b, o, Indexing::Offset),
                    Addr::Pre(b, o) => (b, o, Indexing::Before),
                    Addr::Post(b, o) => (b, o, Indexing::After),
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
                let (ea, wb) = immediate_address(b, off, indexing);
                self.aligned_stack_access(s, base, line)?;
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
                    let t1 = self.write_below(&t0, *rt1, x1, bound, line)?;
                    let x2 = self.fresh_at(&t1);
                    let t2 = self.write_below(&t1, *rt2, x2, bound, line)?;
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
                        self.names.ensure(y);
                        let vy = Lin::var(y);
                        let m = if *w32 { 1i128 << 32 } else { TWO64 };
                        let b2 = if *inc { b.add_const(1) } else { Some(b) };
                        let (Some(da), Some(db)) = (vy.sub(&a), b2.and_then(|b| vy.sub(&b))) else {
                            return self.err(Rule::Syntax, line, "overflow in an index expression");
                        };
                        let (yes, no) = crate::transfer::branch_guards(p, true);
                        let sel = crate::transfer::cases(
                            (yes, Formula::Dvd(m, da)),
                            (no, Formula::Dvd(m, db)),
                        );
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
            Ins::Bl { callee } => {
                let t = self.call(s, callee, line, false)?;
                if next < self.f.instrs.len() {
                    vec![(next, t)]
                } else if self.ent(&t, &Formula::False) {
                    // a last call to a callee that does not return (its exit condition is
                    // false, as `panic_bounds_check`): no successor (the Lean `edge` to a point
                    // past the end with an infeasible type)
                    vec![]
                } else {
                    return self.err(Rule::Cfg, line, "a call as the last instruction");
                }
            }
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
                if next >= self.f.instrs.len() {
                    return self.err(Rule::Cfg, line, "a call as the last instruction");
                }
                vec![(next, self.call(s, &callee, line, false)?)]
            }
            Ins::TailCall { callee } => {
                // the frame given back, then the callee's exit is ours (the Lean `tailOk`)
                let rv = self.reg_var.clone();
                ret_kept(self, s, &rv, line)?;
                let t = self.call(s, callee, line, true)?;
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
                        let indexing = match addr {
                            Addr::Offset(..) => Indexing::Offset,
                            Addr::Pre(..) => Indexing::Before,
                            _ => Indexing::After,
                        };
                        let (address, update) = immediate_address(bv, *o, indexing);
                        (*b, address, update)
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
                self.aligned_stack_access(s, base, line)?;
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
        let low =
            |v, len, e| crate::transfer::unsigned_representative(e, v, 1i128 << len).map(Vec::from);
        // `y` is `u` shifted right by `r` (Lean `shrFacts`)
        let shr = |u: &Lin, y: &Lin, r: u32| {
            crate::transfer::quotient_facts(
                u,
                y,
                1i128 << r,
                crate::transfer::QuotientProof::EndpointBounds,
            )
        };
        let two = |v: &mut Self| {
            v.names.ensure(y);
        };
        match *op {
            ValOp::Const(v) => Some((vec![], Lin::konst(v as i128))),
            ValOp::Movk { imm, hw, w32 } => {
                let old = self.read(s, rd)?.as_const()?;
                Some((vec![], crate::transfer::replace_halfword(old, imm, hw, w32)))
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
                if let Some(len) = crate::transfer::low_mask_width(m) {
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
            // the Lean `orrInfo`: a word whose low k ≤ 4 bits are zero iff both operands' are
            // (`orBit`), for an alignment test of both at once (`(n | p) & 7`)
            ValOp::Or { rn, rm, w32 } => {
                let (a, b) = (self.read(s, rn)?, self.read(s, rm)?);
                let n: u32 = if w32 { 32 } else { 64 };
                let mut ds = vec![
                    Formula::Ge(vx.clone()),
                    Formula::lt(&vx, &Lin::konst(1i128 << n))?,
                ];
                for k in 1..=4 {
                    let m = 1i128 << k;
                    ds.push(crate::transfer::iff(
                        Formula::Dvd(m, vx.clone()),
                        Formula::and(vec![Formula::Dvd(m, a.clone()), Formula::Dvd(m, b.clone())]),
                    ));
                }
                Some((ds, vx))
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
                let p = crate::transfer::affine_product(&a, &b).ok().flatten()?;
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
        self.names.ensure(y);
        let (vx, vy) = (Lin::var(x), Lin::var(y));
        let rep = |v: &Lin, e: &Lin, signed| {
            crate::transfer::representative_facts(v, m, signed, e.sub(v).unwrap_or_default())
                .unwrap()
        };
        let signed = matches!(cond, Cond::Ge | Cond::Lt | Cond::Gt | Cond::Le);
        let unsigned = matches!(cond, Cond::Cs | Cond::Cc | Cond::Hi | Cond::Ls);
        if !signed && !unsigned {
            return None;
        }
        let mut ds = Vec::from(rep(&vx, &fl.a, signed));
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
        slots_after_write(&s.slots.narrow, self.off_of(e), n, 4, v)
    }

    /// The slots after a store of `n` bytes of `v` at `e` (the Lean `slotsAfter`).
    fn slots_after(&self, s: &Ty, e: &Lin, n: i64, v: Option<Lin>) -> BTreeMap<i64, Lin> {
        slots_after_write(&s.slots.wide, self.off_of(e), n, 8, v)
    }

    /// A store of `n` bytes of `v` at `e` keeps every static capability valid: each field is
    /// missed or overwritten with its type; no tokens (the Lean `storeKeeps`, M6's shared
    /// `Generic.Typed.fieldsStoreOk`).
    fn store_keeps(&mut self, s: &Ty, e: &Lin, n: i128, v: Option<&Lin>) -> bool {
        let caps: Vec<_> = self.caps.iter().filter(|c| is_static(c)).cloned().collect();
        caps.iter().all(|c| match &c.kind {
            CapKind::Bytes {
                base, fields, u8s, ..
            } => fields
                .iter()
                .map(|(o, t)| (*o, t, 8))
                .chain(u8s.iter().map(|(o, t)| (*o, t, 1)))
                .all(|(off, ty, w)| self.field_kept(s, base, off, w, ty, e, n, v)),
            CapKind::Token(_) => false,
        })
    }

    /// One field of `fieldsStoreOk`: the store ends before it, starts after it, or is the
    /// whole field with a value entailed equal to its type (a byte field's in `[0, 256)`).
    #[allow(clippy::too_many_arguments)]
    fn field_kept(
        &mut self,
        s: &Ty,
        base: &Lin,
        off: i128,
        w: i128,
        ty: &Lin,
        e: &Lin,
        n: i128,
        v: Option<&Lin>,
    ) -> bool {
        let (Some(fa), Some(end)) = (base.add_const(off), e.add_const(n)) else {
            return false;
        };
        let Some(fend) = fa.add_const(w) else {
            return false;
        };
        let mut ent = |g: Option<Formula>| g.is_some_and(|g| self.ent(s, &g));
        if ent(Formula::le(&end, &fa)) || ent(Formula::le(&fend, e)) {
            return true;
        }
        n == w
            && ent(Formula::eq(e, &fa))
            && v.is_some_and(|v| {
                ent(Formula::eq(v, ty))
                    && (w != 1
                        || (ent(Formula::le(&Lin::konst(0), ty))
                            && ent(Formula::lt(ty, &Lin::konst(256)))))
            })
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
            93 | 94 if !self.sig.exits => {
                return self.err(
                    Rule::Syscall,
                    line,
                    format!("svc: system call {num} ends the process: the signature needs 'exits'"),
                );
            }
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
        let ovf = || index_overflow(line);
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
    fn call(&mut self, s: &Ty, callee: &str, line: usize, tail: bool) -> F<Ty> {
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
        crate::program::check_partial_call(self.sig, &g, line, &what)?;
        if !self.fieldless() {
            return self.err(
                Rule::CallCap,
                line,
                format!("{what}: a capability with fields or a token is held (the callee could change them)"),
            );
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
        let ovf = || index_overflow(line);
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
        use crate::program::{CallSite, ContractGoal, check_register_contract};
        check_register_contract(
            &g.ins,
            std::slice::from_ref(&pre),
            &th,
            |r| s.regs.get(&r.0),
            |goal| match goal {
                ContractGoal::Register(have, want) => self.ent_eqmod(s, have, want),
                ContractGoal::Condition(goal) => self.ent(s, goal),
            },
        )
        .map_err(|failure| {
            failure.diagnostic(
                CallSite {
                    target: Target::Aarch64,
                    names: self.names,
                    description: &what,
                    line,
                    syscall: false,
                },
                String::new,
                ovf,
            )
        })?;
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
            let mut lent: Vec<Loan> = Vec::new();
            for b in g.entry_caps() {
                let CapKind::Bytes {
                    base, len, mode, ..
                } = &b.kind
                else {
                    unreachable!("callee_ok");
                };
                let (xb, xl, xe) =
                    crate::transfer::instantiated_range(base, len, &th).ok_or_else(ovf)?;
                let from = self.loan_source(s, &caps, (&xb, &xl, &xe, *mode), line)?;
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
            if !self.loans_separate(s, &lent, line)? {
                return self.err(
                    Rule::CallCap,
                    line,
                    format!("{what}: two borrowed ranges, one written, may overlap"),
                );
            }
        }
        // the type after the call (the Lean `afterCallAt`)
        let x = self.fresh_at(s);
        let (regs, rho) = crate::program::call_registers(
            self,
            &g,
            th,
            |ck, i, _| ck.names.ensure(Var(x.0 + i as u32)),
            |_| {
                s.regs
                    .iter()
                    .filter(|(r, _)| PRESERVED.contains(r))
                    .map(|(r, value)| (*r, value.clone()))
                    .collect::<BTreeMap<_, _>>()
            },
            |regs, r, value| {
                regs.entry(r.0).or_insert(value);
            },
            ovf,
        )?;
        let mut t = Ty {
            regs,
            ..Default::default()
        };
        let post = Formula::and(g.post.clone())
            .map_lin(&mut |e| e.subst_all(&rho))
            .ok_or_else(ovf)?;
        t.facts = post.conjuncts();
        t.facts.extend(s.facts.iter().cloned());
        t.slots.wide = crate::point::stable_slots(&s.slots.wide, std::iter::empty(), |p| c <= p);
        t.slots.narrow =
            crate::point::stable_slots(&s.slots.narrow, std::iter::empty(), |p| c <= p);
        t.extra.vdirty = s.extra.vdirty.clone();
        // the own capabilities: as they were, or without the taken units and with the given
        // ranges, renamed, under new identities (the Lean `afterTokCall`)
        t.caps = match &srcs {
            None => s.caps.clone(),
            Some(srcs) => {
                let next = next_id(self.caps.len(), s);
                let mut own = s.caps.clone();
                crate::program::remove_taken(
                    &mut own,
                    srcs[g.borrow.len()..].iter().map(|i| s.caps[*i].id),
                );
                for (i, cap) in crate::program::given_capabilities(&g, &rho).enumerate() {
                    own.push(HCap::from_clause(next + i, None, cap.ok_or_else(ovf)?));
                }
                own
            }
        };
        Ok(t)
    }

    /// The own capability each clause of a callee on own capabilities is lent from (the Lean
    /// `tokLend`): a held unguarded token of the name, or a held writable heap unit whose range
    /// is the clause's; all distinct, a borrowed token the only own one of its name.
    fn loans_separate(&mut self, s: &Ty, loans: &[Loan], line: usize) -> F<bool> {
        for (a, b) in crate::transfer::same_origin_pairs(loans, true, |loan| loan.3) {
            if !crate::transfer::prove_loan_separation(
                (&a.0, &a.1, a.2),
                (&b.0, &b.1, b.2),
                |goal| self.ent(s, goal),
            )
            .ok_or_else(|| index_overflow(line))?
            {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn loan_source(
        &mut self,
        s: &Ty,
        candidates: &[SigCap],
        (base, len, end, mode): (&Lin, &Lin, &Lin, crate::syntax::Mode),
        line: usize,
    ) -> F<Option<usize>> {
        let overflow = || index_overflow(line);
        for (i, capability) in candidates.iter().enumerate() {
            let CapKind::Bytes {
                base: held_base,
                len: held_len,
                mode: held_mode,
                heap: false,
                ..
            } = &capability.kind
            else {
                continue;
            };
            if !self.ent(s, &capability.guard) || !held_mode.permits(mode) {
                continue;
            }
            let held_end = held_base.add(held_len).ok_or_else(overflow)?;
            let inside = crate::transfer::loan_bounds(base, len, end, held_base, &held_end, true)
                .ok_or_else(overflow)?;
            if self.ent(s, &inside) {
                return Ok(Some(i));
            }
        }
        Ok(None)
    }

    fn tok_lends(
        &mut self,
        s: &Ty,
        g: &Sig,
        th: &BTreeMap<Var, Lin>,
        what: &str,
        line: usize,
    ) -> F<Vec<usize>> {
        let ovf = || index_overflow(line);
        let mut srcs: Vec<usize> = Vec::new();
        for c in g.entry_caps() {
            let found = match &c.kind {
                CapKind::Token(t) => s.caps.iter().position(|d| {
                    d.guard == Formula::True && matches!(&d.kind, CapKind::Token(u) if u == t)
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
                        } = &d.kind
                        else {
                            continue;
                        };
                        if *mode == crate::syntax::Mode::Rw
                            && self.ent(s, &d.guard)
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
            if s.caps.iter().any(|e| e.id != d.id && e.kind == d.kind) {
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
        self.cap_for_mode(s, e, n, true)
    }

    fn cap_for(&mut self, s: &Ty, e: &Lin, n: i128) -> bool {
        self.cap_for_mode(s, e, n, false)
    }

    fn cap_for_mode(&mut self, s: &Ty, e: &Lin, n: i128, write: bool) -> bool {
        let access = Access {
            address: e,
            width: n,
        };
        self.held(s).iter().any(|c| match &c.kind {
            CapKind::Bytes {
                base, len, mode, ..
            } if !write || *mode == crate::syntax::Mode::Rw => access
                .covered(
                    (base, len),
                    &c.guard,
                    AccessProof::GuardThenBounds,
                    |_, goal| self.ent(s, goal),
                )
                .unwrap_or(false),
            _ => false,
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
        let equations = ys.iter().flat_map(|y| {
            t.regs.iter().filter_map(move |(r, pattern)| {
                s.regs.get(r).map(|value| (pattern, value, Some(*y)))
            })
        });
        solve_affine_bindings(&mut th, ys, equations, 3, true);
        th
    }

    /// The own capability `c2` (renamed by `th`) is inside `c` held at `s` (the Lean `capSub`,
    /// for capabilities without fields).
    fn cap_sub(&mut self, s: &Ty, th: &BTreeMap<Var, Lin>, c: &HCap, c2: &HCap) -> bool {
        if c.id != c2.id || c.origin != c2.origin {
            return false;
        }
        let guards = (c2.guard == Formula::True && c.guard == Formula::True)
            || c2
                .guard
                .map_lin(&mut |e| e.subst_all(th))
                .is_some_and(|g2| {
                    let imp = Formula::or(vec![Formula::negate(g2), c.guard.clone()]);
                    self.ent(s, &imp)
                });
        if !guards {
            return false;
        }
        match (&c.kind, &c2.kind) {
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
                    i32s,
                },
            ) => {
                if mode != m2
                    || heap != h2
                    || !fields.is_empty()
                    || !u8s.is_empty()
                    || !i32s.is_empty()
                {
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
                return Err(match &c2.kind {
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
        check_facts(&t.facts, th, |q| self.ent(s, q)).map_err(|failure| match failure {
            None => "overflow".into(),
            Some(q) => format!("the fact {} does not hold here", q.display(self.names)),
        })?;
        check_bindings(&s.regs, &t.regs, th, |a, b| self.ent_eqmod(s, a, b)).map_err(
            |failure| match failure {
                BindingMismatch::Overflow => "overflow".into(),
                BindingMismatch::Value {
                    key,
                    actual: Some(actual),
                    expected,
                } => format!(
                    "{} is {}, not {}",
                    Target::Aarch64.reg_name(Reg(key)),
                    self.show(actual),
                    self.show(&expected)
                ),
                BindingMismatch::Value {
                    key,
                    actual: None,
                    expected,
                } => format!(
                    "{} has no known value, the type says {}",
                    Target::Aarch64.reg_name(Reg(key)),
                    self.show(&expected)
                ),
            },
        )?;
        check_bindings(&s.slots.wide, &t.slots.wide, th, |a, b| {
            self.ent_eqmod(s, a, b)
        })
        .map_err(|failure| match failure {
            BindingMismatch::Overflow => "overflow".into(),
            BindingMismatch::Value { key, expected, .. } => format!(
                "the stack word at sp₀{key:+} is not {}",
                self.show(&expected)
            ),
        })?;
        check_bindings(&s.slots.narrow, &t.slots.narrow, th, |a, b| {
            crate::transfer::equal_modulo(a, b, 1i128 << 32, |g| self.ent(s, g))
        })
        .map_err(|failure| match failure {
            BindingMismatch::Overflow => "overflow".into(),
            BindingMismatch::Value { key, expected, .. } => format!(
                "the 4-byte stack word at sp₀{key:+} is not {}",
                self.show(&expected)
            ),
        })?;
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
    let regs =
        crate::point::join_sparse_registers(&first.regs, tys[1..].iter().map(|t| &t.regs), |r| {
            names.fresh(Target::Aarch64.reg_name(Reg(r)))
        });
    let (facts, slots) = first.join_facts_and_slots(&tys[1..], |fact| fact);
    let flags =
        crate::point::agreed(&first.extra.flags, tys[1..].iter().map(|t| &t.extra.flags)).flatten();
    let slots4 = intersect_slots(
        &first.slots.narrow,
        tys[1..].iter().map(|t| &t.slots.narrow),
    );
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
        caps: crate::point::equal_capabilities(
            &first.caps,
            tys[1..].iter().map(|t| t.caps.as_slice()),
        ),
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
    let fs = match rt.range {
        Some(crate::syntax::RangeKind::U64) => Formula::unsigned_bounds(&l, TWO64),
        Some(crate::syntax::RangeKind::I64) => Formula::bounds(&l, -(TWO64 / 2), TWO64 / 2),
        None => return Ok(Some((l, vec![]))),
    }
    .ok_or("overflow")?
    .into();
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
    vars_out.extend(sig::bind_point_variables(&inv.vars, &mut sc, names));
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
    let (facts, meas) = sig::point_constraints(inv, &sc)?;
    t.facts
        .extend(facts.into_iter().flat_map(Formula::conjuncts));
    Ok((t, meas, slots))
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
    let err = |line: usize, msg: &str| CheckError {
        rule: Rule::LoopInv,
        line,
        msg: msg.into(),
        callee: None,
    };
    let succ: Vec<Vec<usize>> = (0..n)
        .map(|k| succ_ix(f, k).into_iter().filter(|j| *j < n).collect())
        .collect();
    let is_inv = |j: usize| f.invs.get(&j).is_some_and(|(inv, _)| inv.is_loop);
    if !natural {
        let layout = crate::cfg::interval_layout(succ, |from, to| {
            if is_inv(to) {
                Ok(())
            } else {
                Err(err(
                    f.instrs[from].line,
                    "a backward branch goes to a point without a loop invariant ('inv')",
                ))
            }
        })?;
        let spans = crate::cfg::loop_spans(&layout.bodies, |i| i);
        if let Some(head) = crate::cfg::crossing_loop(&spans) {
            return Err(err(
                f.instrs[head].line,
                "two loops overlap without one inside the other",
            ));
        }
        return Ok(Structure {
            order: layout.order,
            pos: (0..n).collect(),
            back: layout.back,
            bodies: layout
                .bodies
                .into_iter()
                .map(|(h, b)| (h, b.into_iter().collect()))
                .collect(),
        });
    }
    let Some(layout) = crate::cfg::natural_layout(succ, None, true, |from, to| {
        if is_inv(to) {
            Ok(())
        } else {
            Err(err(
                f.instrs[from].line,
                "a back edge goes to a point without a loop invariant ('inv')",
            ))
        }
    })?
    else {
        return Err(err(
            f.line,
            "the control flow is not reducible (a cycle without a back edge to a dominating point)",
        ));
    };
    let (mut order, back, bodies) = (layout.order, layout.back, layout.bodies);
    order.extend((0..n).filter(|k| !layout.reachable.contains(k)));
    let pos = crate::cfg::order_positions(&order, n);
    // Nested or apart, and each body an interval of τ (Lean `structOk`).
    let spans = crate::cfg::loop_spans(&bodies, |i| pos[i]);
    for span in &spans {
        if let Some(other) = spans.iter().find(|other| span.crosses(**other)) {
            return Err(err(
                f.instrs[other.head].line,
                "two loops overlap without one inside the other",
            ));
        }
        if !span.is_contiguous() {
            return Err(err(
                f.instrs[span.head].line,
                "a loop is not an interval of the order (internal)",
            ));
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
    out.caps = crate::point::equal_capabilities(
        &first.caps,
        incoming[1..].iter().map(|s| s.caps.as_slice()),
    );
    let mut vars: BTreeSet<Var> = out
        .caps
        .iter()
        .flat_map(|c| sig::cap_vars(&c.guard, &c.kind))
        .collect();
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
        let inherits_slot = |slot: i64, width: i128| {
            let slot = slot as i128;
            !stored
                .iter()
                .any(|(offset, size)| slot < offset + size && *offset < slot + width)
        };
        let wide = crate::point::stable_slots(
            &first.slots.wide,
            incoming[1..].iter().map(|s| &s.slots.wide),
            |slot| inherits_slot(slot, 8),
        );
        let narrow = crate::point::stable_slots(
            &first.slots.narrow,
            incoming[1..].iter().map(|s| &s.slots.narrow),
            |slot| inherits_slot(slot, 4),
        );
        vars.extend(wide.values().chain(narrow.values()).flat_map(Lin::vars));
        out.slots.wide.extend(wide);
        out.slots.narrow.extend(narrow);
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
    let keep = register_mask(KEPT);
    let clobbered = !register_mask(PRESERVED);
    let address_uses = |address: &Addr| match address {
        Addr::Offset(base, _) | Addr::Pre(base, _) | Addr::Post(base, _) | Addr::Lo12(base, _) => {
            bit(*base)
        }
        Addr::Reg(base, index, _) | Addr::RegW(base, index, _, _) => bit(*base) | bit(*index),
        Addr::RegExt => 0,
    };
    let inputs = |callee: &str| {
        callees
            .get(callee)
            .map_or(0, |g| register_mask(g.ins.iter().map(|(r, _)| r.0)))
    };
    let mut post_vars = BTreeSet::new();
    Formula::and(sig.post.clone()).vars(&mut post_vars);
    let present = register_mask(sig.outs.iter().map(|(r, _)| r.0));
    let values = register_mask(sig.outs.iter().filter_map(|(r, e)| {
        let unconstrained = e
            .as_var()
            .is_some_and(|v| sig.out_vars.contains(&v) && !post_vars.contains(&v));
        (!unconstrained).then_some(r.0)
    }));
    let effects: Vec<_> = f
        .instrs
        .iter()
        .map(|point| {
            let mut effect = RegisterEffect::default();
            match &point.ins {
                Ins::Mov { rd, rm, .. } => {
                    effect.writes = bit(*rd);
                    effect.operands = bit(*rm);
                }
                Ins::AddSubReg { op, rd, rn, rm, .. } => {
                    effect.writes = bit(*rd);
                    effect.operands = bit(*rn) | bit(*rm);
                    effect.writes_flags = op.sets_flags();
                }
                Ins::AddSubImm { op, rd, rn, .. } => {
                    effect.writes = bit(*rd);
                    effect.operands = bit(*rn);
                    effect.writes_flags = op.sets_flags();
                }
                Ins::Val { rd, op } => {
                    effect.writes = bit(*rd);
                    effect.operands = match op {
                        ValOp::Const(_) => 0,
                        ValOp::Movk { .. } => bit(*rd),
                        ValOp::Bitfield { rn, .. }
                        | ValOp::AndImm { rn, .. }
                        | ValOp::Not { rm: rn } => bit(*rn),
                        ValOp::Madd { rn, rm, ra, .. } => bit(*rn) | bit(*rm) | bit(*ra),
                        ValOp::Or { rn, rm, .. } => bit(*rn) | bit(*rm),
                    };
                }
                Ins::Adr { rd, .. } => effect.writes = bit(*rd),
                Ins::AddLo12 { rd, rn, .. } => {
                    effect.writes = bit(*rd);
                    effect.operands = bit(*rn);
                }
                Ins::Dp { rd, flags } => {
                    effect.writes = bit(*rd);
                    effect.writes_flags = *flags;
                }
                Ins::CondCmp => effect.writes_flags = true,
                Ins::Sel { rd, rn, rm, .. } => {
                    effect.writes = bit(*rd);
                    effect.operands = bit(*rn) | bit(*rm);
                    effect.reads_flags_for_result = true;
                }
                Ins::Ldr { rt, addr, .. } => {
                    effect.writes = bit(*rt);
                    effect.required.val = address_uses(addr);
                }
                Ins::Str { addr, rt, .. } => effect.required.val = bit(*rt) | address_uses(addr),
                Ins::Pair {
                    load,
                    rt1,
                    rt2,
                    addr,
                    ..
                } => {
                    let base = match addr {
                        Addr::Offset(b, _) | Addr::Pre(b, _) | Addr::Post(b, _) => bit(*b),
                        _ => 0,
                    };
                    let regs = bit(*rt1) | bit(*rt2);
                    effect.required.val = base;
                    if *load {
                        effect.writes = regs;
                    } else {
                        effect.required.val |= regs;
                    }
                }
                Ins::Cbz { rt, .. } | Ins::Tbz { rt, .. } => effect.required.val = bit(*rt),
                Ins::BCond { .. } => effect.required.flags = true,
                Ins::Ret { rn } => {
                    effect.required.val = keep | bit(*rn) | values;
                    effect.required.pres = keep | present;
                }
                Ins::TailCall { callee } => {
                    effect.required.val = keep | inputs(callee);
                    effect.required.pres = keep;
                }
                Ins::Blr { rn } => {
                    effect.writes = clobbered;
                    effect.writes_flags = true;
                    effect.required.val = (1 << 31) | bit(*rn) | 0xff;
                }
                Ins::Bl { callee } => {
                    effect.writes = clobbered;
                    effect.writes_flags = true;
                    effect.required.val = (1 << 31) | inputs(callee);
                }
                Ins::Simd { gpr, flags, .. } => {
                    effect.writes = gpr.map_or(0, bit);
                    effect.writes_flags = *flags;
                }
                Ins::SimdMem { addr, .. } => effect.required.val = address_uses(addr),
                Ins::B { .. } | Ins::Nop | Ins::Other { .. } => {}
                Ins::Svc { .. } => {
                    effect.writes = 1;
                    effect.required.val = register_mask([8, 1, 2]);
                }
            }
            effect
        })
        .collect();
    crate::cfg::backward_requirements(
        n,
        |k| succ_ix(f, k),
        at_point,
        Need::union,
        |k, after| effects[k].backwards(after),
    )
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
        rel.extend(sig::cap_vars(&c.guard, &c.kind));
    }
    if nd.flags
        && let Some(fl) = &t.extra.flags
    {
        rel.extend(fl.a.vars().chain(fl.b.vars()));
        out.extra.flags = Some(fl.clone());
    }
    let present = out.regs.values().flat_map(Lin::vars);
    out.facts = crate::presburger::project_live_facts(&t.facts, rel, present);
    out
}

type Annotated = crate::point::Annotation<Ty, bool>;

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
    let mut res = FnResult::new(f.name.clone(), sig.clone(), f.instrs.len());
    for p in &f.instrs {
        if let Ins::Bl { callee } | Ins::TailCall { callee } = &p.ins
            && !res.callees.contains(callee)
        {
            res.callees.push(callee.clone());
        }
    }
    res.last_call = matches!(f.instrs.last().map(|p| &p.ins), Some(Ins::Bl { .. }));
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
            && matches!(&c.kind, CapKind::Bytes { fields, u8s, heap, mode, base, len, .. }
                if fields.is_empty() && u8s.is_empty()
                    && (!heap || *mode == crate::syntax::Mode::Rw)
                    && base.vars().chain(len.vars())
                        .all(|v| sig.params.contains(&v) || sig.out_vars.contains(&v)));
        if !ok {
            return Err("a given capability is an unguarded byte range without fields (a heap unit rw), in the parameters and 'out' variables (AArch64 profile)".into());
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
    let spans: BTreeMap<_, _> = bodies
        .iter()
        .map(|(&head, body)| (head, crate::cfg::last_in_order(body, |k| pos[k]).unwrap()))
        .collect();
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
        ann.insert(
            *ix,
            Annotated {
                state: t,
                measure: meas,
                bound: vs,
                line: *line,
                extra: inv.is_loop,
            },
        );
    }
    // loops: the heads of back edges, with their annotation's measure
    let mut loops: Vec<Loop> = Vec::new();
    for (k, j) in &back_edges {
        let (k, j) = (*k, *j);
        match ann.get(&j) {
            Some(Annotated {
                measure: meas,
                bound: vs,
                line,
                extra: true,
                ..
            }) => {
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
    let caps: Vec<SigCap> = sig.entry_caps().cloned().collect();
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
    init.facts
        .extend(crate::program::stack_entry_facts(&spv, sig.stack));
    // the tokens and heap units: own capabilities from the entry (the Lean `ownInit`)
    init.caps = sig
        .entry_caps()
        .enumerate()
        .filter(|(_, c)| !is_static(c))
        .map(|(i, c)| HCap::from_clause(i, Some(i), c.clone()))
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
            let mut t = a.state.clone();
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
    for c in sig.entry_caps() {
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
    let mut back: Vec<(usize, usize, Ty)> = Vec::new();
    crate::cfg::check_points(
        &mut ck,
        order.iter().copied(),
        n,
        init,
        crate::cfg::PointPolicy {
            point: &mut |ck, k, mut incoming| {
                // an incoming type that is contradictory comes from a path never taken: the join does
                // not follow it (the Lean `edgeOk` accepts an edge whose type entails false), so a dead
                // path does not weaken the type here. All of them contradictory: kept as they are.
                if incoming.len() > 1 {
                    let live: Vec<Ty> = incoming
                        .iter()
                        .filter(|t| !ck.ent(t, &Formula::False))
                        .cloned()
                        .collect();
                    if !live.is_empty() && live.len() < incoming.len() {
                        incoming = live;
                    }
                }
                if ann.contains_key(&k) && inherited.insert(k) {
                    let typed: u32 = f.invs[&k].0.regs.iter().map(|r| 1u32 << r.reg.0).sum();
                    let a = ann.get_mut(&k).unwrap();
                    // kept registers the annotation does not type default to their entry values;
                    // inheriting replaces the default when the incoming types agree
                    let mut base = a.state.clone();
                    for (r, _) in reg_var.iter() {
                        if typed & (1 << r) == 0 {
                            base.regs.remove(r);
                        }
                    }
                    a.state = inherit(f, &base, typed, span_of(k), &incoming);
                    // the annotation's slots, at the point's sp (`sp₀ + d`)
                    if let Some(sl) = ann_slots.get(&k) {
                        let d = a
                            .state
                            .regs
                            .get(&31)
                            .and_then(|e| e.sub(&Lin::var(ck.sp0))?.as_const());
                        let Some(d) = d.and_then(|d| i64::try_from(d).ok()) else {
                            return ck.err(
                                Rule::StackShape,
                                a.line,
                                "a slot type needs sp at a known offset from the entry sp here",
                            );
                        };
                        for (c, w, e) in sl {
                            if *w == 4 {
                                a.state.slots.narrow.insert(d + c, e.clone());
                            } else {
                                a.state.slots.wide.insert(d + c, e.clone());
                            }
                        }
                    }
                }
                let ty = if let Some(annotation) = ann.get(&k) {
                    for s in &incoming {
                        check_invariant_edge(ck, annotation, s, "on entry")?;
                    }
                    Some(annotation.state.clone())
                } else if incoming.is_empty() {
                    None
                } else if incoming.len() == 1 {
                    Some(incoming[0].clone())
                } else {
                    Some(join(&incoming, ck.names))
                };
                let ty = match ty {
                    Some(t) if !ann.contains_key(&k) => Some(forget(&t, need[k], &base_vars)),
                    t => t,
                };
                res.types[k] = ty.clone();
                Ok(ty)
            },
            transfer: &mut |ck, k, state| {
                use crate::cfg::Step;
                Ok(match ck.step(k, &state)? {
                    Some(edges) => Step::Edges(edges),
                    None => Step::Return(state),
                })
            },
            check_return: &mut |ck, k, state| ret_check(ck, &state, &reg_var, f.instrs[k].line),
            falls_off: &mut |_, k| {
                CheckError::new(
                    Rule::Cfg,
                    f.instrs[k].line,
                    "control falls off the end of the function",
                )
            },
            backward: &mut |_, k, j| pos[j] <= pos[k],
            back_edge: &mut |_, k, j, t| {
                back.push((k, j, t));
                Ok(())
            },
        },
    )?;
    // backward edges: the invariant again, and the measure (not along a dead path)
    for (k, j, s) in back {
        let line = f.instrs[k].line;
        if ck.ent(&s, &Formula::False) {
            continue;
        }
        let annotation = &ann[&j];
        let th = check_invariant_edge(&mut ck, annotation, &s, "after an iteration")?;
        if ck.sig.partial {
            continue;
        }
        let Some(m) = &annotation.measure else {
            continue;
        };
        use crate::transfer::{DecreaseFailure, DecreaseProof, check_decrease};
        let msg = match check_decrease(m, &th, DecreaseProof::SeparateGoals, |goal| {
            ck.ent(&s, goal)
        }) {
            Ok(()) => continue,
            Err(DecreaseFailure::Overflow) => {
                unreachable!("separate decrease queries use fallback goals")
            }
            Err(DecreaseFailure::Nonnegative) => {
                format!("the measure {} may be negative", ck.show(m))
            }
            Err(DecreaseFailure::Strict(next)) => format!(
                "the measure {} does not decrease (next: {})",
                ck.show(m),
                ck.show(&next)
            ),
        };
        return ck.err(Rule::LoopDecreases, line, msg);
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

fn check_invariant_edge(
    ck: &mut Ck,
    annotation: &Annotated,
    state: &Ty,
    phase: &str,
) -> F<BTreeMap<Var, Lin>> {
    annotation.check_edge(
        ck,
        state,
        |ck, target, state| Ok(ck.instantiate(state, &target.state, &target.bound)),
        |ck, target, state, theta| {
            if let Err(message) = ck.sub(state, theta, &target.state) {
                return ck.err(
                    Rule::LoopInv,
                    target.line,
                    format!("the invariant does not hold {phase}: {message}"),
                );
            }
            Ok(())
        },
    )
}

/// The return: the kept registers hold their entry values, the `out` registers and the exit
/// constraint hold (the Lean `retOk`).
fn ret_check(ck: &mut Ck, s: &Ty, reg_var: &[(u8, Var)], line: usize) -> F<()> {
    ret_kept(ck, s, reg_var, line)?;
    ret_out(ck, s, line)
}

/// The kept registers hold their entry values (the Lean `retKept`).
fn ret_kept(ck: &mut Ck, s: &Ty, reg_var: &[(u8, Var)], line: usize) -> F<()> {
    if let Some((r, _)) = crate::program::changed_preserved(
        reg_var.iter().copied(),
        |r| s.regs.get(&r),
        |have, want| ck.ent_eqmod(s, have, want),
    ) {
        return ck.err(
            Rule::RetPreserved,
            line,
            format!(
                "{} is not its entry value",
                Target::Aarch64.reg_name(Reg(r))
            ),
        );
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
        let c = HCap::from_clause(i, Some(i), b.clone());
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
    let goals = sig.post.iter().map(|fact| {
        Some(
            fact.map_lin(&mut |e| e.subst_all(&th))
                .unwrap_or(Formula::False),
        )
    });
    if let Err(query) = crate::point::check_goals(goals, |q| ck.ent(s, q)) {
        let query = query.expect("the return uses a false goal on overflow");
        return ck.err(
            Rule::RetOut,
            line,
            format!(
                "the exit constraint {} does not hold",
                query.display(ck.names)
            ),
        );
    }
    // the given ranges: each inside a taken one or an own heap unit, apart where one is written
    // and two come from one source (the Lean `givesOk`, `giveSrc`)
    let ovf = || index_overflow(line);
    let mut gives: Vec<Loan> = Vec::new();
    for c in &sig.give {
        let CapKind::Bytes {
            base,
            len,
            mode,
            heap,
            ..
        } = &c.kind
        else {
            unreachable!("profile_sig");
        };
        let (b, l, e) = crate::transfer::instantiated_range(base, len, &th).ok_or_else(ovf)?;
        if *heap {
            // the Lean `giveUnit`: the first own heap unit, unguarded, without fields, with this
            // base and length; its source key apart from the `take` indices
            let mut unit = None;
            for o in &s.caps {
                let CapKind::Bytes {
                    base: ob,
                    len: ol,
                    heap: true,
                    fields,
                    u8s,
                    ..
                } = &o.kind
                else {
                    continue;
                };
                if o.guard != Formula::True || !fields.is_empty() || !u8s.is_empty() {
                    continue;
                }
                let same = Formula::and(vec![
                    Formula::eq(ob, &b).ok_or_else(ovf)?,
                    Formula::eq(ol, &l).ok_or_else(ovf)?,
                ]);
                if ck.ent(s, &same) {
                    unit = Some(o.id);
                    break;
                }
            }
            let Some(id) = unit else {
                return ck.err(
                    Rule::RetOut,
                    line,
                    format!(
                        "the given heap unit [{}, {} + {}) is not an own heap unit",
                        ck.show(&b),
                        ck.show(&b),
                        ck.show(&l)
                    ),
                );
            };
            gives.push((b, l, *mode, usize::MAX - id));
            continue;
        }
        let from = ck.loan_source(s, &sig.take, (&b, &l, &e, *mode), line)?;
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
        gives.push((b, l, *mode, i));
    }
    if !ck.loans_separate(s, &gives, line)? {
        return ck.err(
            Rule::RetOut,
            line,
            "two given ranges from one taken range or heap unit, one written, may overlap",
        );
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
            let mut fs = crate::program::data_address_facts(&l, size, d.align as i128);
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
                        i32s: BTreeMap::new(),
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
    let sym_var = prog
        .data
        .iter()
        .filter(|(_, d)| d.unusable.is_none())
        .map(|(name, _)| (name.clone(), crate::program::data_symbol(&mut names, name)))
        .collect();
    let syms = crate::program::symbol_scope(&sym_var);
    let (sigs, mut global) = crate::program::resolve_signatures(
        &prog.sigs,
        Target::Aarch64,
        &mut names,
        &syms,
        false,
        |_, msg| msg,
    );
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
    let funcs = crate::program::check_declared(
        &mut names,
        &prog.funcs,
        |_, f| sigs.get(&f.name).cloned(),
        |f, sig| FnResult::new(f.name.clone(), sig.clone(), 0),
        |names, f, sig, result| {
            // The signature names and data addresses are in scope for annotations.
            let mut scope = syms.clone();
            for (v, name) in &sig.src_names {
                scope.insert(name.clone(), *v);
            }
            match prepared.remove(&f.name).expect("prepared above") {
                Ok((sig, st)) => *result = check_fn(names, &sig, f, &scope, &st, &callees, natural),
                Err(error) => result.error = Some(error),
            }
        },
    );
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
