//! The typing rules and the structural checks S1–S5, for safe functions.
//!
//! One forward pass in address order: by S2 every edge is forward except back edges to
//! `inv` heads, so the state type of each point is the join of its forward incoming edges,
//! or, at a loop head, the annotation. Every edge is checked against the type of its
//! target (the proof's D7).

use crate::asm::{Func, PInstr, Program, Reloc};
use crate::formula::Formula;
use crate::isa::*;
use crate::lin::{Lin, Names, TWO64, Var};
use crate::point::{BindingMismatch, Point, check_bindings, solve_affine_bindings};
use crate::presburger::{self, Verdict};
use crate::sig::{self, CapKind, Scope, Sig};
use crate::syntax::{FnKind, Mode, SInv, SLin};
use crate::transfer::{Access, AccessProof, AccessRequirement, AddSub, Operand, branch};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

pub use crate::diagnostic::{CheckError, Query, Rule};

pub type Cap = crate::point::HeldCapability<u32, ()>;

/// RV64 stores slots relative to lowered SP and facts with identities for joins.
pub type State =
    Point<Vec<Lin>, (u32, Formula), crate::point::StackSlots<i128, ()>, Cap, Rv64Point>;

#[derive(Clone, Debug, Default)]
pub struct Rv64Point {
    pub depth: i128,
}

/// What the exporter needs about a checked function (docs/implementation/checker.md).
#[derive(Clone, Debug, Default)]
pub struct FnExport {
    /// The variable of each register's entry value: ra, then sp, gp, tp, s0–s11.
    pub reg_var: Vec<(Reg, Var)>,
    /// (head index, last index, bound variables, measure) per loop; "last" is the body's
    /// last point in τ, so the loop is the τ-interval from head to last.
    pub loops: Vec<(usize, usize, Vec<Var>, Option<Lin>)>,
    /// τ: the reached instruction indices in checking order (address order under
    /// `--loops interval`). Every edge but a back edge goes up in τ; loops are intervals.
    pub tau: Vec<usize>,
    /// Identity of each entry `borrow` capability, by clause.
    pub borrow_ids: Vec<u32>,
    /// The state type before each reached instruction (instruction index).
    pub snapshots: Vec<(usize, State)>,
    /// Direct calls whose entry points were checked on a reachable path.
    pub reachable_calls: BTreeSet<String>,
    /// θ per edge into an `inv`/`join` point: (source instruction or `usize::MAX` for the
    /// entry, target instruction, θ).
    pub thetas: Vec<(usize, usize, BTreeMap<Var, Lin>)>,
    /// Variables are numbered below this.
    pub fresh: u32,
    /// The `%pcrel_lo` variable L of each `auipc %pcrel_hi(sym)`: (instruction index, L, sym).
    pub lo_vars: Vec<(usize, Var, String)>,
    /// The bit counts `k` of the masks `2^k − 1` whose fact `2^k ∣ a xor b ⇔ 2^k ∣ a − b` the
    /// xor rule wrote (the widths of the function's `andi` masks): the Lean checker adds
    /// the same facts at each xor.
    pub xor_bits: Vec<u32>,
    /// `x = a xor b` for the xor results (true in every state): the export adds the facts
    /// `2^k ∣ x ⇔ 2^k ∣ a − b` (k in `xor_bits`) to each point where x, a and b are live.
    pub xor_defs: Vec<(Var, Lin, Lin)>,
    /// `x = a or b` for the or results: the export adds `2^k ∣ x ⇔ 2^k ∣ a ∧ 2^k ∣ b`
    /// (k in `xor_bits`) where x, a and b are live, as the Lean checker's or rule.
    pub or_defs: Vec<(Var, Lin, Lin)>,
    /// The widths `k` at which an `or` was found to have disjoint operands:
    /// `2^k ∣ a` and `0 ≤ b < 2^k`, so `a or b = a + b`. The Lean or rule tries them.
    pub or_add_bits: Vec<u32>,
}

/// What the checker did for one function (the ledger's "判断の記録").
#[derive(Clone, Debug, Default)]
pub struct FnReport {
    pub name: String,
    pub kind: Option<FnKind>,
    pub error: Option<CheckError>,
    /// The state type at each instruction (index, line, text), for reached points.
    pub states: Vec<(usize, usize, String)>,
    /// Instantiations chosen: (line, what, var := expr).
    pub insts: Vec<(usize, String, String)>,
    pub queries: Vec<Query>,
    pub retries: usize,
    pub micros: u128,
    pub export: Option<FnExport>,
    /// The export of a rejected function as far as the check got (sig, entry, size and the
    /// states reached): never an acceptance; only `--export-rejected` writes it, for a
    /// hand-written proof that needs the function's definitions (`Fn.check` is false for it).
    pub rejected_export: Option<FnExport>,
    /// Solver queries made (all of them; `queries` keeps them only when recording).
    pub nqueries: usize,
}

#[derive(Clone, Debug, Default)]
pub struct Report {
    pub funcs: Vec<FnReport>,
    /// Errors that are not about one function (signatures, S5).
    pub global: Vec<CheckError>,
}

impl Report {
    pub fn ok(&self) -> bool {
        self.global.is_empty() && self.funcs.iter().all(|f| f.error.is_none())
    }
}

/// Program-wide context: all signatures and the name table.
pub struct Checker {
    pub names: Names,
    pub sigs: BTreeMap<String, Sig>,
    /// Record every query and state in the report (the ledger); off for speed.
    pub record: bool,
    /// Read-only data symbols: implicitly held by every function (note, 静的データ).
    pub statics: Vec<Static>,
    /// Writable data symbols: no implicit capability; a signature lends them.
    pub writable_data: BTreeSet<String>,
    /// Every data symbol's address variable ℓ_sym, named `@sym` in annotations.
    pub sym_vars: BTreeMap<String, Var>,
    /// Size and alignment of every data symbol.
    pub sym_info: BTreeMap<String, (i128, i128)>,
    /// Data symbols that cannot be relied on, with the reason.
    pub unusable_data: BTreeMap<String, String>,
    /// Loops as natural loops of a reducible CFG instead of address
    /// intervals (S2). Off by default.
    pub natural_loops: bool,
}

#[derive(Clone, Debug)]
pub struct Static {
    pub name: String,
    /// ℓ_sym: the symbol's address after linking (S6).
    pub var: Var,
    pub size: i128,
    pub align: i128,
    /// The 8-byte words the source gives, at offsets that are multiples of 8.
    pub fields: BTreeMap<i128, Lin>,
}

#[derive(Clone, Copy, Debug)]
pub struct Options {
    /// Record states, instantiations and queries (ledger, export).
    pub record: bool,
    /// Natural loops instead of S2's address intervals.
    pub natural_loops: bool,
}

/// Checks every safe function of a parsed program.
impl Default for Options {
    /// Natural loops are the default since the user's decision of 2026-11-23.
    fn default() -> Self {
        Options {
            record: false,
            natural_loops: true,
        }
    }
}

pub fn check_program(p: &Program, record: bool) -> (Checker, Report) {
    check_program_opts(
        p,
        Options {
            record,
            natural_loops: true,
        },
    )
}

pub fn check_program_opts(p: &Program, opts: Options) -> (Checker, Report) {
    let record = opts.record;
    let mut ck = Checker {
        names: Names::default(),
        sigs: BTreeMap::new(),
        record,
        statics: vec![],
        writable_data: BTreeSet::new(),
        sym_vars: BTreeMap::new(),
        sym_info: BTreeMap::new(),
        unusable_data: BTreeMap::new(),
        natural_loops: opts.natural_loops,
    };
    for (name, d) in &p.data {
        if let Some(why) = &d.unusable {
            ck.unusable_data.insert(name.clone(), why.clone());
            continue;
        }
        let var = crate::program::data_symbol(&mut ck.names, name);
        ck.sym_vars.insert(name.clone(), var);
        ck.sym_info
            .insert(name.clone(), (d.bytes.len() as i128, d.align as i128));
        if !d.ro {
            ck.writable_data.insert(name.clone());
            continue;
        }
        let mut fields = BTreeMap::new();
        if d.align >= 8 {
            for k in (0..d.bytes.len() / 8).map(|k| k * 8) {
                let w: Option<Vec<u8>> = d.bytes[k..k + 8].iter().copied().collect();
                if let Some(w) = w {
                    let v = u64::from_le_bytes(w.try_into().unwrap());
                    fields.insert(k as i128, Lin::konst(v as i128));
                }
            }
        }
        ck.statics.push(Static {
            name: name.clone(),
            var,
            size: d.bytes.len() as i128,
            align: d.align as i128,
            fields,
        });
    }
    let (sigs, global) = crate::program::resolve_signatures(
        &p.sigs,
        crate::target::Target::Riscv64,
        &mut ck.names,
        &crate::program::symbol_scope(&ck.sym_vars),
        true,
        |name, msg| format!("signature of '{name}': {msg}"),
    );
    ck.sigs = sigs;
    let mut rep = Report {
        global,
        ..Default::default()
    };
    // S5: no cycle among the safe functions' calls.
    let bodies: BTreeMap<&str, &Func> = p.funcs.iter().map(|f| (f.name.as_str(), f)).collect();
    let callees = |f: &Func| -> Vec<String> {
        f.instrs
            .iter()
            .filter_map(|pi| match &pi.instr {
                Instr::Jal {
                    target: Target::Symbol(s),
                    ..
                }
                | Instr::CallPair {
                    target: Target::Symbol(s),
                    ..
                } => Some(s.clone()),
                _ => None,
            })
            .collect()
    };
    let safe: Vec<&str> = ck
        .sigs
        .values()
        .filter(|s| s.kind == FnKind::Safe)
        .map(|s| s.name.as_str())
        .collect();
    let mut cyclic = BTreeSet::new();
    for s in &safe {
        // DFS from s looking for s.
        let mut stack: Vec<String> = bodies.get(s).map(|f| callees(f)).unwrap_or_default();
        let mut seen = BTreeSet::new();
        while let Some(g) = stack.pop() {
            if g == *s {
                cyclic.insert(s.to_string());
                break;
            }
            if !seen.insert(g.clone()) || !safe.contains(&g.as_str()) {
                continue;
            }
            if let Some(f) = bodies.get(g.as_str()) {
                stack.extend(callees(f));
            }
        }
    }
    rep.funcs = crate::program::check_declared(
        &mut ck,
        &p.funcs,
        |ck, f| ck.sigs.get(&f.name).cloned(),
        |f, sg| FnReport {
            name: f.name.clone(),
            kind: Some(sg.kind),
            ..Default::default()
        },
        |ck, f, sg, fr| {
            let t0 = std::time::Instant::now();
            if cyclic.contains(&f.name) {
                fr.error = Some(CheckError {
                    callee: None,
                    rule: Rule::Recursion,
                    line: f.line,
                    msg: "the call graph of safe functions has a cycle through this function (S5)"
                        .into(),
                });
            } else {
                let mut drops = Drops::default();
                loop {
                    let mut fc = FnCheck::new(ck, &sg, f, &drops);
                    let r = fc.run();
                    let exp = fc.export_info();
                    let (states, insts, queries) = (fc.states, fc.insts, fc.queries);
                    fr.nqueries += fc.nqueries;
                    match r {
                        Err(Fail::Retry(d)) if fr.retries < 64 => {
                            fr.retries += 1;
                            drops.merge(d);
                        }
                        Err(Fail::Retry(_)) => {
                            fr.error = Some(CheckError {
                                callee: None,
                                rule: Rule::LoopInv,
                                line: f.line,
                                msg: "loop head fields did not stabilise".into(),
                            });
                            // as for any rejection: the definitions, for `--export-rejected`
                            // (hand-written region proofs) only
                            fr.rejected_export = Some(exp);
                            break;
                        }
                        Err(Fail::Err(e)) => {
                            fr.error = Some(e);
                            fr.rejected_export = Some(exp);
                            fr.states = states;
                            fr.insts = insts;
                            fr.queries = queries;
                            break;
                        }
                        Ok(()) => {
                            fr.export = Some(exp);
                            fr.states = states;
                            fr.insts = insts;
                            fr.queries = queries;
                            break;
                        }
                    }
                }
            }
            fr.micros = t0.elapsed().as_micros();
        },
    );
    (ck, rep)
}

/// Loop-head fields and slots to drop, found by earlier attempts.
#[derive(Clone, Debug, Default)]
struct Drops {
    fields: BTreeSet<(usize, u32, i128)>,
    slots: BTreeSet<(usize, i128)>,
}

impl Drops {
    fn merge(&mut self, o: Drops) {
        self.fields.extend(o.fields);
        self.slots.extend(o.slots);
    }
}

enum Fail {
    Err(CheckError),
    Retry(Drops),
}

impl From<CheckError> for Fail {
    fn from(e: CheckError) -> Fail {
        Fail::Err(e)
    }
}

type F<T> = Result<T, Fail>;

type Head = crate::point::Annotation<State, Vec<(String, Var)>>;

struct Loop {
    head: usize,

    body: BTreeSet<usize>,
    written: u32,
}

struct FnCheck<'a> {
    ck: &'a mut Checker,
    me: &'a Sig,
    f: &'a Func,
    drops: &'a Drops,
    x_ra: Var,
    sigma0: Var,
    /// `sp` at the entry: σ0, or `e` under `in sp: int(e)` (σ0 ≡ e).
    sp_entry: Lin,
    entry_preserved: BTreeMap<Reg, Var>,
    /// Identities of the entry `borrow` capabilities, by clause.
    borrow_ids: Vec<u32>,
    /// Identities of the implicit read-only data capabilities, in `ck.statics` order.
    static_ids: Vec<u32>,
    frame_ids: Vec<u32>,
    next_fact: u32,
    next_cap: u32,
    heads: BTreeMap<usize, Head>,
    loops: Vec<Loop>,
    states: Vec<(usize, usize, String)>,
    snapshots: Vec<(usize, State)>,
    reachable_calls: BTreeSet<String>,
    /// θ chosen on each edge into an annotated point: (source, target, θ); source
    /// `usize::MAX` = the function's entry.
    thetas: Vec<(usize, usize, BTreeMap<Var, Lin>)>,
    insts: Vec<(usize, String, String)>,
    queries: Vec<Query>,
    nqueries: usize,
    /// `x = a xor b` for the fresh variables xor results get (true in every state).
    xor_defs: BTreeMap<Var, (Lin, Lin)>,
    /// `x = a or b` for the fresh variables or results get.
    or_defs: BTreeMap<Var, (Lin, Lin)>,
    /// The `%pcrel_lo` value of each `auipc %pcrel_hi` (by instruction index).
    lo_vars: BTreeMap<usize, Var>,
    /// See `FnExport::xor_bits`.
    xor_bits: std::collections::BTreeSet<u32>,
    /// The widths k of the function's `andi` masks 2^k − 1: an xor result gets the fact
    /// `2^k ∣ x ⇔ 2^k ∣ a − b` for each, so the record carries what a later mask needs (the
    /// Lean checker has no `xor_defs`, only the types).
    mask_ks: std::collections::BTreeSet<u32>,
    /// The function's constant shift amounts: candidate widths for an `or` of operands
    /// with disjoint bits.
    shift_ks: std::collections::BTreeSet<u32>,
    /// See `FnExport::or_add_bits`.
    or_add_bits: std::collections::BTreeSet<u32>,
    /// The order points are checked in, the back edges, and each loop head's body.
    order: Vec<usize>,
    back: BTreeSet<(usize, usize)>,
    loop_bodies: Vec<(usize, BTreeSet<usize>)>,
    line: usize,
}

fn ovf(line: usize) -> CheckError {
    CheckError::new(
        Rule::Syntax,
        line,
        "arithmetic overflow in an index expression",
    )
}

fn caller_saved(r: Reg) -> bool {
    r != ZERO && !r.is_preserved()
}

impl<'a> FnCheck<'a> {
    fn new(ck: &'a mut Checker, me: &'a Sig, f: &'a Func, drops: &'a Drops) -> Self {
        let x_ra = ck.names.fresh("ra0");
        let sigma0 = ck.names.fresh("σ0");
        FnCheck {
            ck,
            me,
            f,
            drops,
            x_ra,
            sigma0,
            sp_entry: Lin::var(sigma0),
            entry_preserved: BTreeMap::new(),
            borrow_ids: vec![],
            static_ids: vec![],
            frame_ids: vec![],
            next_fact: 0,
            next_cap: 0,
            heads: BTreeMap::new(),
            loops: vec![],
            states: vec![],
            snapshots: vec![],
            reachable_calls: BTreeSet::new(),
            thetas: vec![],
            insts: vec![],
            queries: vec![],
            nqueries: 0,
            xor_defs: BTreeMap::new(),
            or_defs: BTreeMap::new(),
            lo_vars: BTreeMap::new(),
            xor_bits: Default::default(),
            mask_ks: f
                .instrs
                .iter()
                .filter_map(|pi| match pi.instr {
                    // `andi` masks, and `li` constants a register `and` may use as its mask
                    Instr::IOp {
                        op: IOp::Andi, imm, ..
                    }
                    | Instr::IOp {
                        op: IOp::Addi,
                        rs1: Reg(0),
                        imm,
                        ..
                    } if imm > 0 && (imm + 1).count_ones() == 1 && imm < (1 << 11) => {
                        Some((imm + 1).trailing_zeros())
                    }
                    _ => None,
                })
                .collect(),
            shift_ks: f
                .instrs
                .iter()
                .filter_map(|pi| match pi.instr {
                    Instr::Shift { sh, .. } | Instr::ShiftW { sh, .. } if (1..64).contains(&sh) => {
                        Some(sh)
                    }
                    _ => None,
                })
                .collect(),
            or_add_bits: Default::default(),
            order: vec![],
            back: BTreeSet::new(),
            loop_bodies: vec![],
            line: f.line,
        }
    }

    fn export_info(&self) -> FnExport {
        let mut reg_var = vec![(RA, self.x_ra), (SP, self.sigma0)];
        for r in [GP, TP]
            .into_iter()
            .chain(Reg::all().filter(|r| r.is_saved()))
        {
            if let Some(v) = self.entry_preserved.get(&r) {
                reg_var.push((r, *v));
            }
        }
        let tpos: BTreeMap<usize, usize> = self
            .order
            .iter()
            .enumerate()
            .map(|(i, x)| (*x, i))
            .collect();
        let loops = self
            .loops
            .iter()
            .map(|l| {
                let h = self.heads.get(&l.head);
                let last =
                    crate::cfg::last_in_order(&l.body, |x| tpos.get(&x).copied().unwrap_or(0))
                        .unwrap();
                (
                    l.head,
                    last,
                    h.map(|h| h.extra.iter().map(|x| x.1).collect())
                        .unwrap_or_default(),
                    h.and_then(|h| h.measure.clone()),
                )
            })
            .collect();
        let lo_vars = self
            .lo_vars
            .iter()
            .filter_map(|(ix, v)| match &self.f.instrs.get(*ix)?.reloc {
                Some(Reloc::PcrelHi(sym)) => Some((*ix, *v, sym.clone())),
                _ => None,
            })
            .collect();
        FnExport {
            or_add_bits: self.or_add_bits.iter().copied().collect(),
            xor_bits: self.xor_bits.iter().copied().collect(),
            xor_defs: self
                .xor_defs
                .iter()
                .map(|(v, (a, b))| (*v, a.clone(), b.clone()))
                .collect(),
            or_defs: self
                .or_defs
                .iter()
                .map(|(v, (a, b))| (*v, a.clone(), b.clone()))
                .collect(),
            lo_vars,
            reg_var,
            loops,
            tau: self.order.clone(),
            // the export lists the implicit data capabilities as borrow clauses after the
            // signature's own (docs/implementation/checker.md), so their identities follow
            borrow_ids: self
                .borrow_ids
                .iter()
                .chain(&self.static_ids)
                .copied()
                .collect(),
            snapshots: self.snapshots.clone(),
            reachable_calls: self.reachable_calls.clone(),
            thetas: self.thetas.clone(),
            fresh: self.ck.names.len() as u32,
        }
    }

    fn lo_var(&mut self, auipc_ix: usize) -> Var {
        if let Some(v) = self.lo_vars.get(&auipc_ix) {
            return *v;
        }
        let v = self.fresh("lo");
        self.lo_vars.insert(auipc_ix, v);
        v
    }

    fn missing_signature<T>(&self, callee: &str, msg: String) -> F<T> {
        Err(Fail::Err(CheckError {
            rule: Rule::CallSig,
            line: self.line,
            msg,
            callee: Some(callee.to_owned()),
        }))
    }

    fn err<T>(&self, rule: Rule, msg: impl Into<String>) -> F<T> {
        Err(CheckError::new(rule, self.line, msg).into())
    }

    fn fresh(&mut self, base: &str) -> Var {
        self.ck.names.fresh(base)
    }

    fn add_fact(&mut self, st: &mut State, f: Formula) {
        if f == Formula::True {
            return;
        }
        self.next_fact += 1;
        st.facts.push((self.next_fact, f));
    }

    fn new_cap(&mut self, guard: Formula, kind: CapKind) -> Cap {
        self.next_cap += 1;
        Cap {
            id: self.next_cap,
            guard,
            kind,
            origin: (),
        }
    }

    fn show(&self, e: &Lin) -> String {
        e.display(&self.ck.names).to_string()
    }
    fn showf(&self, f: &Formula) -> String {
        f.display(&self.ck.names).to_string()
    }

    fn hyps(&self, st: &State) -> Vec<Formula> {
        let mut h: Vec<Formula> = st.facts.iter().map(|(_, f)| f.clone()).collect();
        h.extend(st.caps.iter().filter_map(|cap| {
            crate::transfer::capability_facts(
                &cap.guard,
                &cap.kind,
                crate::transfer::CapabilityValidity::FieldBounds,
                TWO64,
            )
        }));
        h
    }

    /// Ψ ⊢ goal.
    fn prove(&mut self, st: &State, goal: &Formula, why: &str) -> bool {
        // reachability pruning only sharpens: a small budget suffices
        let budget = if why == "edge reachable?" {
            presburger::Budget {
                constraints: 20_000,
                ..Default::default()
            }
        } else {
            presburger::Budget::default()
        };
        let (proved, trace) =
            presburger::query(presburger::QueryPolicy::Projected(budget), goal, || {
                self.hyps(st)
            });
        if let Some(trace) = trace {
            self.nqueries += 1;
            Query::record(
                &mut self.queries,
                trace,
                &self.ck.names,
                self.ck.record,
                self.line,
                why,
            );
        }
        proved
    }

    /// `a ≡ b (mod 2^64)`.
    fn prove_eq64(&mut self, st: &State, a: &Lin, b: &Lin, why: &str) -> bool {
        crate::transfer::equal_modulo(a, b, TWO64, |g| self.prove(st, g, why))
    }

    fn prove_eq(&mut self, st: &State, a: &Lin, b: &Lin, why: &str) -> bool {
        if a == b {
            return true;
        }
        match Formula::eq(a, b) {
            Some(g) => self.prove(st, &g, why),
            None => false,
        }
    }

    fn fstate(&self, st: &State) -> String {
        let n = &self.ck.names;
        let mut s = String::new();
        let _ = write!(s, "regs:");
        for r in Reg::all().skip(1) {
            let e = &st.regs[r.0 as usize];
            let _ = write!(s, " {r}={}", e.display(n));
        }
        let _ = write!(s, "\n  facts:");
        for (_, f) in &st.facts {
            let _ = write!(s, " [{}]", f.display(n));
        }
        if !st.slots.wide.is_empty() {
            let _ = write!(s, "\n  slots:");
            for (k, e) in &st.slots.wide {
                let _ = write!(s, " {k}:{}", e.display(n));
            }
        }
        let _ = write!(s, "\n  caps:");
        for c in &st.caps {
            let g = if c.guard == Formula::True {
                String::new()
            } else {
                format!("{} => ", c.guard.display(n))
            };
            match &c.kind {
                CapKind::Token(t) => {
                    let _ = write!(s, " #{} {g}{t};", c.id);
                }
                CapKind::Bytes {
                    base,
                    len,
                    mode,
                    heap,
                    fields,
                    u8s,
                    i32s,
                } => {
                    let _ = write!(
                        s,
                        " #{} {g}{} |-> bytes[{}] {}{}",
                        c.id,
                        base.display(n),
                        len.display(n),
                        if *mode == Mode::Rw { "rw" } else { "ro" },
                        if *heap { " heap" } else { "" }
                    );
                    if !fields.is_empty() || !u8s.is_empty() || !i32s.is_empty() {
                        let _ = write!(s, " {{");
                        for (k, e) in fields {
                            let _ = write!(s, "{k}: int({}), ", e.display(n));
                        }
                        for (k, e) in u8s {
                            let _ = write!(s, "{k}: u8({}), ", e.display(n));
                        }
                        for (k, e) in i32s {
                            let _ = write!(s, "{k}: i32({}), ", e.display(n));
                        }
                        let _ = write!(s, "}}");
                    }
                    let _ = write!(s, ";");
                }
            }
        }
        let _ = write!(s, "\n  depth: {}", st.extra.depth);
        s
    }

    fn fail_detail(&self, st: &State) -> String {
        let mut s = format!("\n  state: {}", self.fstate(st));
        if let Some(q) = self
            .queries
            .iter()
            .rev()
            .find(|q| q.verdict != Verdict::Proved)
        {
            let _ = write!(s, "\n  failed goal: {} ({:?})", q.goal, q.verdict);
        }
        s
    }

    // ------------------------------------------------------------------ structure

    fn structure(&mut self) -> F<()> {
        let n = self.f.instrs.len();
        if n == 0 {
            self.line = self.f.line;
            return self.err(Rule::Cfg, "the function has no instructions");
        }
        // S1: the profile, control targets.
        for pi in self.f.instrs.iter() {
            self.line = pi.line;
            match &pi.instr {
                Instr::Jalr { rd, rs1, off } if !(*rd == ZERO && *rs1 == RA && *off == 0) => {
                    return self.err(
                        Rule::Profile,
                        "computed jump: only 'jalr zero, 0(ra)' (return) is in the profile",
                    );
                }
                Instr::Jal { rd, target } => match target {
                    Target::Local(_) if *rd != ZERO => {
                        return self
                            .err(Rule::Profile, "'jal' with a link register to a local label");
                    }
                    Target::Symbol(s) if *rd != ZERO && *rd != RA => {
                        return self.err(Rule::Profile, format!("call of '{s}' must link in ra"));
                    }
                    _ => {}
                },
                Instr::CallPair {
                    target: Target::Local(_),
                    ..
                } => {
                    return self.err(Rule::Profile, "call/tail of a local label");
                }
                Instr::Branch {
                    target: Target::Symbol(s),
                    ..
                } => {
                    return self.err(
                        Rule::Cfg,
                        format!("branch to '{s}', which is not a label of this function"),
                    );
                }
                Instr::Auipc { .. } => match &pi.reloc {
                    Some(Reloc::LinkedAuipc(_)) => {}
                    Some(Reloc::PcrelHi(sym)) if self.ck.sym_vars.contains_key(sym) => {}
                    Some(Reloc::PcrelHi(sym)) if self.ck.unusable_data.contains_key(sym) => {
                        let why = self.ck.unusable_data[sym].clone();
                        return self
                            .err(Rule::StaticData, format!("{why}: the linker may change it"));
                    }
                    Some(Reloc::PcrelHi(sym)) => {
                        return self.err(
                            Rule::StaticData,
                            format!("auipc to '{sym}', which is not a data symbol of this file"),
                        );
                    }
                    _ => {
                        return self.err(
                            Rule::StaticData,
                            "auipc without %pcrel_hi(symbol): pc-relative values are not typed",
                        );
                    }
                },
                i if pi.reloc.is_some() => match pi.reloc.as_ref().unwrap() {
                    Reloc::PcrelLo(label)
                        if matches!(
                            i,
                            Instr::IOp { op: IOp::Addi, .. }
                                | Instr::Load { .. }
                                | Instr::Store { .. }
                        ) =>
                    {
                        let ok = self.f.labels.get(label).is_some_and(|ix| {
                            matches!(self.f.instrs.get(*ix), Some(p) if matches!(p.instr, Instr::Auipc { .. }) && matches!(p.reloc, Some(Reloc::PcrelHi(_))))
                        });
                        if !ok {
                            return self.err(Rule::StaticData, format!("%pcrel_lo({label}) must name the label of an auipc %pcrel_hi in this function"));
                        }
                    }
                    r => {
                        return self.err(
                            Rule::StaticData,
                            format!("relocation operand {r:?} is not supported"),
                        );
                    }
                },
                _ => {}
            }
        }
        if self.ck.natural_loops {
            self.structure_natural()?;
        } else {
            self.structure_s2()?;
        }
        let clobbered =
            crate::transfer::register_mask(Reg::all().filter(|r| caller_saved(*r)).map(|r| r.0));
        for (h, body) in self.loop_bodies.clone() {
            let written = body.iter().fold(0, |written, &k| {
                let instr = &self.f.instrs[k].instr;
                let call = matches!(instr, Instr::Jal { rd, target: Target::Symbol(_) } if *rd == RA)
                    || matches!(instr, Instr::CallPair { rd, .. } if *rd == RA);
                let defs = crate::transfer::register_mask(instr.rd().map(|r| r.0));
                written | defs | if call { clobbered } else { 0 }
            });
            self.loops.push(Loop {
                head: h,
                body,
                written,
            });
        }
        for (ix, (inv, line)) in &self.f.invs {
            // An `inv` that is not a loop head is a `join` (its measure is unused)
            if inv.is_loop && !self.ck.natural_loops && !self.loops.iter().any(|l| l.head == *ix) {
                self.line = *line;
                return self.err(Rule::Cfg, "'inv' on a label that no backward jump reaches (use 'join' for a forward join)");
            }
        }
        Ok(())
    }

    /// S2 as the note and the proof state it: an edge to a lower or equal address is a back
    /// edge and goes to an `inv` head; a loop is the interval from its head to its last back
    /// edge; intervals nest; no edge enters an interval except at its head.
    fn successors(&self) -> Vec<Vec<usize>> {
        let n = self.f.instrs.len();
        self.f
            .instrs
            .iter()
            .enumerate()
            .map(|(i, p)| {
                crate::cfg::static_successors(&p.instr, i)
                    .into_iter()
                    .filter(|&t| t < n)
                    .collect()
            })
            .collect()
    }

    fn require_loop(&mut self, from: usize, to: usize, message: &str) -> F<()> {
        self.line = self.f.instrs[from].line;
        if !self.f.invs.get(&to).is_some_and(|(inv, _)| inv.is_loop) {
            return self.err(Rule::Cfg, message);
        }
        Ok(())
    }

    fn structure_s2(&mut self) -> F<()> {
        let layout = crate::cfg::interval_layout(self.successors(), |from, to| {
            self.require_loop(
                from,
                to,
                "backward jump to a label without an 'inv' annotation (S2)",
            )
        })?;
        self.back.extend(layout.back);
        let spans = crate::cfg::loop_spans(&layout.bodies, |i| i);
        if let Some(head) = crate::cfg::crossing_loop(&spans) {
            self.line = self.f.instrs[head].line;
            return self.err(Rule::Cfg, "loops overlap without nesting (S2)");
        }
        for (ix, next) in layout.successors.iter().enumerate() {
            for &t in next {
                if spans.iter().any(|span| span.enters_middle(ix, t)) {
                    self.line = self.f.instrs[ix].line;
                    return self.err(Rule::Cfg, "jump into the middle of a loop (S2)");
                }
            }
        }
        self.order = layout.order;
        self.loop_bodies = layout.bodies.into_iter().collect();
        Ok(())
    }

    /// The natural-loop reading of S2: a back edge is an edge u → h
    /// where h dominates u, and goes to an `inv` head; the graph without back edges must be
    /// acyclic (the CFG is reducible); a loop is h's natural loop. Points are checked in a
    /// topological order of the acyclic graph.
    fn structure_natural(&mut self) -> F<()> {
        let n = self.f.instrs.len();
        let Some(layout) =
            crate::cfg::natural_layout(self.successors(), Some(0), false, |from, to| {
                self.require_loop(
                    from,
                    to,
                    "back edge (to a dominating label) without an 'inv' annotation",
                )
            })?
        else {
            self.line = self.f.line;
            return self.err(
                Rule::Cfg,
                "the control-flow graph is irreducible: a cycle without a dominating head",
            );
        };
        self.back.extend(layout.back);
        let (tau, succ, bodies) = (layout.order, layout.successors, layout.bodies);
        // check the τ conditions themselves (what the Lean checker will check)
        let pos = crate::cfg::order_positions(&tau, n);
        let spans = crate::cfg::loop_spans(&bodies, |i| pos[i]);
        for &u in &tau {
            for &t in &succ[u] {
                let ok = if self.back.contains(&(u, t)) {
                    pos[t] <= pos[u]
                } else {
                    pos[t] > pos[u]
                };
                let entering = spans.iter().any(|span| span.enters_middle(pos[u], pos[t]));
                if !ok || entering {
                    self.line = self.f.instrs[u].line;
                    return self.err(
                        Rule::Cfg,
                        "no loop-contiguous order τ for this control-flow graph",
                    );
                }
            }
        }
        if let Some(span) = spans.iter().find(|span| !span.is_contiguous()) {
            self.line = self.f.instrs[span.head].line;
            return self.err(Rule::Cfg, "a natural loop is not contiguous in τ");
        }
        self.order = tau;
        self.loop_bodies = bodies.into_iter().collect();
        Ok(())
    }

    // ------------------------------------------------------------------ entry (T0)

    fn entry_state(&mut self) -> F<State> {
        let me = self.me;
        let mut regs: Vec<Lin> = Vec::with_capacity(32);
        for r in Reg::all() {
            regs.push(if r == ZERO {
                Lin::konst(0)
            } else {
                Lin::default()
            });
        }
        for r in Reg::all().skip(1) {
            let v = if r == RA {
                self.x_ra
            } else if r == SP {
                self.sigma0
            } else if r.is_preserved() {
                let v = self.fresh(&format!("{}0", r.name()));
                self.entry_preserved.insert(r, v);
                v
            } else {
                self.fresh(r.name())
            };
            regs[r.0 as usize] = Lin::var(v);
        }
        let mut sp_in = None;
        for (r, e) in &me.ins {
            if *r == SP {
                // `in sp: int(e)`: `sp` is `e` (as the Lean entry type has it), and the entry
                // variable σ0 ≡ e (the Lean checker's `Fn.inKept` fact)
                sp_in = Some(e.clone());
                regs[r.0 as usize] = e.clone();
                self.sp_entry = e.clone();
                continue;
            }
            if *r == ZERO || *r == RA || r.is_preserved() {
                self.line = me.line;
                return self.err(
                    Rule::Sig,
                    format!("'in' may not type {r} (it is fixed by the calling convention)"),
                );
            }
            regs[r.0 as usize] = e.clone();
        }
        let mut st = State {
            regs,
            facts: vec![],
            slots: Default::default(),
            caps: vec![],
            extra: Rv64Point { depth: 0 },
        };
        for f in me.pre.clone() {
            self.add_fact(&mut st, f);
        }
        let s0 = Lin::var(self.sigma0);
        self.add_fact(&mut st, Formula::in_u64(&s0).unwrap());
        if let Some(e) = sp_in {
            match Formula::eq64(&s0, &e) {
                Some(f) => self.add_fact(&mut st, f),
                None => {
                    self.line = me.line;
                    return self.err(Rule::Sig, "'in sp': overflow".to_string());
                }
            }
        }
        for fact in crate::program::stack_entry_facts(&s0, me.stack) {
            self.add_fact(&mut st, fact);
        }
        for (i, clause) in me.entry_caps().enumerate() {
            let cap = self.new_cap(clause.guard.clone(), clause.kind.clone());
            if i < me.borrow.len() {
                self.borrow_ids.push(cap.id);
            }
            st.caps.push(cap);
        }
        // every data symbol's address is its linked address (S6): in range and aligned
        for (name, v) in self.ck.sym_vars.clone() {
            let (size, align) = self.ck.sym_info[&name];
            for fact in crate::program::data_address_facts(&Lin::var(v), size, align) {
                self.add_fact(&mut st, fact);
            }
        }
        for sd in self.ck.statics.clone() {
            let l = Lin::var(sd.var);
            let c = self.new_cap(
                Formula::True,
                CapKind::Bytes {
                    base: l,
                    len: Lin::konst(sd.size),
                    mode: Mode::Ro,
                    heap: false,
                    fields: sd.fields.clone(),
                    u8s: BTreeMap::new(),
                    i32s: BTreeMap::new(),
                },
            );
            self.static_ids.push(c.id);
            st.caps.push(c);
        }
        Ok(st)
    }

    // ------------------------------------------------------------------ main pass

    fn run(&mut self) -> F<()> {
        self.structure()?;
        let n = self.f.instrs.len();
        let entry = self.entry_state()?;
        let order = self.order.clone();
        crate::cfg::check_points(
            self,
            order,
            n,
            (usize::MAX, entry),
            crate::cfg::PointPolicy {
                point: &mut |ck, ix, edges| {
                    ck.line = ck.f.instrs[ix].line;
                    if edges.is_empty() {
                        return Ok(None);
                    }
                    let st = if let Some((inv, line)) = ck.f.invs.get(&ix).cloned() {
                        ck.build_point(ix, &inv, line, edges)?
                    } else {
                        ck.join(edges.into_iter().map(|e| e.1).collect())?
                    };
                    if ck.ck.record {
                        let state = ck.fstate(&st);
                        ck.states.push((ix, ck.f.instrs[ix].line, state));
                        ck.snapshots.push((ix, st.clone()));
                    }
                    Ok(Some(st))
                },
                transfer: &mut |ck, ix, st| {
                    use crate::cfg::Step;
                    if matches!(&ck.f.instrs[ix].instr, Instr::Jalr { .. }) {
                        return Ok(Step::Return(st));
                    }
                    Ok(Step::Edges(
                        ck.step(ix, st)?
                            .into_iter()
                            .map(|(to, st)| (to, (ix, st)))
                            .collect(),
                    ))
                },
                check_return: &mut |ck, ix, state| ck.ret(&state, None, ix),
                falls_off: &mut |ck, ix| {
                    CheckError::new(
                        Rule::Cfg,
                        ck.f.instrs[ix].line,
                        "control falls off the end of the function",
                    )
                    .into()
                },
                backward: &mut |ck, ix, to| ck.back.contains(&(ix, to)),
                back_edge: &mut |ck, ix, to, edge| {
                    ck.line = ck.f.instrs[ix].line;
                    ck.back_edge(ix, to, edge.1)
                },
            },
        )
    }

    /// A forward join without annotation (note decision 2).
    fn join(&mut self, mut edges: Vec<State>) -> F<State> {
        if edges.len() == 1 {
            return Ok(edges.pop().unwrap());
        }
        let d = edges[0].extra.depth;
        if edges.iter().any(|e| e.extra.depth != d) {
            return self.err(
                Rule::StackShape,
                "the frame depth differs between the edges into this point (S3)",
            );
        }
        let mut out = edges[0].clone();
        for r in Reg::all().skip(1) {
            let index = r.0 as usize;
            out.regs[index] = crate::point::join_register(
                &edges[0].regs[index],
                edges[1..].iter().map(|e| Some(&e.regs[index])),
                || self.fresh(r.name()),
            )
            .expect("RV64 register bindings are dense");
        }
        (out.facts, out.slots.wide) = edges[0].join_facts_and_slots(&edges[1..], |(id, _)| id);
        let mut caps = crate::point::join_capabilities(
            &edges[0].caps,
            edges[1..].iter().map(|e| e.caps.as_slice()),
            |c, d| c.id == d.id,
            crate::point::merge_capability,
        );
        // Preserve a bounded entry field across a join when every incoming
        // edge can establish the same bound for its current value.
        let entry_fields: Vec<_> = self
            .borrow_ids
            .iter()
            .zip(&self.me.borrow)
            .filter_map(|(&id, clause)| match &clause.kind {
                CapKind::Bytes { fields, .. } if clause.guard == Formula::True => {
                    Some((id, fields.clone()))
                }
                _ => None,
            })
            .collect();
        for (id, entry) in entry_fields {
            let Some(cap) = caps.iter_mut().find(|cap| cap.id == id) else {
                continue;
            };
            let CapKind::Bytes { fields, .. } = &mut cap.kind else {
                continue;
            };
            for (offset, original) in entry {
                if fields.contains_key(&offset) {
                    continue;
                }
                let Some(var) = original.as_var() else {
                    continue;
                };
                let bounds: Vec<_> = self
                    .me
                    .pre
                    .iter()
                    .filter(|fact| {
                        let mut vars = BTreeSet::new();
                        fact.vars(&mut vars);
                        vars == BTreeSet::from([var])
                    })
                    .cloned()
                    .collect();
                if bounds.is_empty() {
                    continue;
                }
                let holds = edges.iter().all(|edge| {
                    let value = edge.caps.iter().find_map(|other| match &other.kind {
                        CapKind::Bytes { fields, .. }
                            if other.id == id && other.guard == Formula::True =>
                        {
                            fields.get(&offset).cloned()
                        }
                        _ => None,
                    });
                    let Some(value) = value else { return false };
                    let subst = BTreeMap::from([(var, value)]);
                    bounds.iter().all(|bound| {
                        bound
                            .map_lin(&mut |expr| expr.subst_all(&subst))
                            .is_some_and(|fact| self.prove(edge, &fact, "join field bound"))
                    })
                });
                if holds {
                    let joined = Lin::var(self.fresh("joined_field"));
                    let subst = BTreeMap::from([(var, joined.clone())]);
                    for bound in bounds {
                        if let Some(fact) = bound.map_lin(&mut |expr| expr.subst_all(&subst)) {
                            self.add_fact(&mut out, fact);
                        }
                    }
                    fields.insert(offset, joined);
                }
            }
        }
        out.caps = caps;
        Ok(out)
    }

    /// The enclosing loop heads' variables and the signature's, for annotation names.
    fn scope_at(&self, ix: usize) -> Scope {
        let mut sc = Scope::new();
        // signature parameters: names are those given to `fresh` (unique), so map by the
        // signature's own text names.
        for (n, v) in self.sig_scope() {
            sc.insert(n, v);
        }
        for l in &self.loops {
            if l.head != ix
                && l.body.contains(&ix)
                && let Some(h) = self.heads.get(&l.head)
            {
                for (n, v) in &h.extra {
                    sc.insert(n.clone(), *v);
                }
            }
        }
        sc
    }

    fn sig_scope(&self) -> Vec<(String, Var)> {
        // Parameters were created with their source names (fresh adds a suffix only on a
        // clash, then the source name is the prefix before the digits).
        self.me
            .params
            .iter()
            .map(|v| (self.me.src_names[v].clone(), *v))
            .chain(self.ck.sym_vars.iter().map(|(n, v)| (format!("@{n}"), *v)))
            .collect()
    }

    /// A loop head or an annotated forward join: build its state type from the annotation
    /// and the incoming edges, and check every incoming edge against it (D7).
    fn build_point(
        &mut self,
        ix: usize,
        inv: &SInv,
        line: usize,
        edges: Vec<(usize, State)>,
    ) -> F<State> {
        self.line = line;
        let rule = if inv.is_loop {
            Rule::LoopInv
        } else {
            Rule::Join
        };
        let d = edges[0].1.extra.depth;
        if edges.iter().any(|e| e.1.extra.depth != d) {
            return self.err(
                Rule::StackShape,
                "the frame depth differs between the edges into this point (S3)",
            );
        }
        let mut scope = self.scope_at(ix);
        let mut bound = sig::bind_point_variables(&inv.vars, &mut scope, &mut self.ck.names);
        let inv_vars = inv
            .vars
            .iter()
            .cloned()
            .zip(bound.iter().copied())
            .collect();
        let written = if inv.is_loop {
            self.loops
                .iter()
                .find(|l| l.head == ix)
                .map(|l| l.written)
                .unwrap_or_default()
        } else {
            0
        };
        let mut st = edges[0].1.clone();
        let mut annotated = BTreeSet::new();
        let mut where_facts = Vec::new();
        for rt in &inv.regs {
            if rt.reg == ZERO || rt.reg == SP {
                return self.err(Rule::Syntax, format!("{} cannot be annotated", rt.reg));
            }
            let e = match &rt.expr {
                Some(e) => sig::lin(e, &scope).map_err(|m| CheckError {
                    callee: None,
                    rule: Rule::Syntax,
                    line,
                    msg: m,
                })?,
                None => {
                    let v = self.fresh(rt.reg.name());
                    bound.push(v);
                    Lin::var(v)
                }
            };
            if let Some(k) = rt.range {
                where_facts.push(sig::range_fact(k, &e));
            }
            annotated.insert(rt.reg);
            st.regs[rt.reg.0 as usize] = e;
        }
        for r in Reg::all().skip(1) {
            if annotated.contains(&r) {
                continue;
            }
            let e0 = &edges[0].1.regs[r.0 as usize];
            if (written & (1 << r.0)) != 0 || edges.iter().any(|e| e.1.regs[r.0 as usize] != *e0) {
                let v = self.fresh(r.name());
                bound.push(v);
                st.regs[r.0 as usize] = Lin::var(v);
            }
        }
        st.facts
            .retain(|(id, _)| edges.iter().all(|e| e.1.facts.iter().any(|(j, _)| j == id)));
        st.slots.wide = crate::point::stable_slots(
            &st.slots.wide,
            edges[1..].iter().map(|(_, state)| &state.slots.wide),
            |key| !self.drops.slots.contains(&(ix, key)),
        );
        st.caps
            .retain(|c| edges.iter().all(|e| e.1.caps.iter().any(|d| d.id == c.id)));
        for c in st.caps.iter_mut() {
            if let CapKind::Bytes {
                fields, u8s, i32s, ..
            } = &mut c.kind
            {
                // 4-byte fields (read-only, set at entry): kept when equal on every edge
                i32s.retain(|k, v| {
                    edges.iter().all(|e| {
                        e.1.caps.iter().any(|d| d.id == c.id && matches!(&d.kind, CapKind::Bytes { i32s: g, .. } if g.get(k) == Some(v)))
                    })
                });
                fields.retain(|k, v| {
                    !self.drops.fields.contains(&(ix, c.id, *k))
                        && edges.iter().all(|e| {
                            e.1.caps.iter().any(|d| d.id == c.id && matches!(&d.kind, CapKind::Bytes { fields: g, .. } if g.get(k) == Some(v)))
                        })
                });
                // byte fields are dropped under the key -1 - offset
                u8s.retain(|k, v| {
                    !self.drops.fields.contains(&(ix, c.id, -1 - *k))
                        && edges.iter().all(|e| {
                            e.1.caps.iter().any(|d| d.id == c.id && matches!(&d.kind, CapKind::Bytes { u8s: g, .. } if g.get(k) == Some(v)))
                        })
                });
            }
            // a guard that differs between edges: the conjunction (weaker capability)
            let gs: Vec<Formula> = edges
                .iter()
                .filter_map(|e| {
                    e.1.caps
                        .iter()
                        .find(|d| d.id == c.id)
                        .map(|d| d.guard.clone())
                })
                .collect();
            if gs.iter().any(|g| *g != c.guard) {
                c.guard = Formula::and(gs);
            }
        }
        let (constraints, measure) =
            sig::point_constraints(inv, &scope).map_err(|msg| CheckError {
                callee: None,
                rule: Rule::Syntax,
                line,
                msg,
            })?;
        for f in where_facts.into_iter().chain(constraints) {
            self.add_fact(&mut st, f);
        }
        // (an `inv` on a label that heads no loop is a `join` and needs no measure)
        let heads_loop = self.loops.iter().any(|l| l.head == ix);
        if inv.is_loop && heads_loop && measure.is_none() && !self.me.partial {
            return self.err(
                Rule::LoopDecreases,
                "a loop of a function that is not 'partial' needs 'decreases'",
            );
        }
        let head = Head {
            state: st.clone(),
            bound,
            extra: inv_vars,
            measure,
            line,
        };
        for (src, e) in &edges {
            self.line = if *src == usize::MAX {
                self.f.line
            } else {
                self.f.instrs[*src].line
            };
            self.check_annotation_edge(&head, e, *src, ix, rule, None)?;
        }
        self.heads.insert(ix, head);
        Ok(st)
    }

    fn check_annotation_edge(
        &mut self,
        head: &Head,
        state: &State,
        source: usize,
        target: usize,
        rule: Rule,
        back_head: Option<usize>,
    ) -> F<BTreeMap<Var, Lin>> {
        head.check_edge(
            self,
            state,
            |ck, h, e| ck.instantiate_head(h, e, source),
            |ck, h, e, theta| {
                if ck.ck.record {
                    ck.thetas.push((source, target, theta.clone()));
                }
                ck.subtype(e, h, theta, rule, back_head)
            },
        )
    }

    /// θ for the head's bound variables on an edge with state `e`.
    fn instantiate_head(&mut self, h: &Head, e: &State, src: usize) -> F<BTreeMap<Var, Lin>> {
        let mut th: BTreeMap<Var, Lin> = BTreeMap::new();
        // fresh register variables: the edge's expressions
        for r in Reg::all().skip(1) {
            if let Some(v) = h.state.regs[r.0 as usize].as_var()
                && h.bound.contains(&v)
            {
                th.entry(v).or_insert_with(|| e.regs[r.0 as usize].clone());
            }
        }
        let eqs: Vec<(Lin, Lin)> = Reg::all()
            .skip(1)
            .map(|r| {
                (
                    h.state.regs[r.0 as usize].clone(),
                    e.regs[r.0 as usize].clone(),
                )
            })
            .collect();
        let hints = if src == usize::MAX {
            vec![]
        } else {
            self.f.instrs[src].hints.clone()
        };
        let scope: Scope = h.extra.iter().cloned().collect();
        self.solve_vars(&mut th, &h.bound, &eqs, &hints, &scope, e)?;
        for v in &h.bound {
            if !th.contains_key(v) {
                let n = self.ck.names.name(*v).to_string();
                return self.err(Rule::CallInst, format!("cannot instantiate '{n}' on this edge: type a register with a bare int({n}), or write '#: with {n} := …' before the jump"));
            }
        }
        if self.ck.record {
            for (v, x) in &th {
                if h.extra.iter().any(|(_, w)| w == v) {
                    self.insts.push((
                        self.line,
                        format!("head line {}", h.line),
                        format!("{} := {}", self.ck.names.name(*v), self.show(x)),
                    ));
                }
            }
        }
        Ok(th)
    }

    /// Fills θ for `vars`: bare equations `x = e`, then equations solvable for one unknown
    /// with a coefficient dividing the rest, then hints. Only a choice of θ: every
    /// obligation is still proved afterwards.
    fn solve_vars(
        &mut self,
        th: &mut BTreeMap<Var, Lin>,
        vars: &[Var],
        eqs: &[(Lin, Lin)],
        hints: &[(String, SLin)],
        hint_scope: &Scope,
        st: &State,
    ) -> F<()> {
        crate::point::seed_bindings(
            th,
            vars,
            eqs.iter().map(|(pattern, value)| (pattern, value)),
        );
        solve_affine_bindings(
            th,
            vars,
            eqs.iter().map(|(pattern, value)| (pattern, value, None)),
            vars.len(),
            false,
        );
        if !hints.is_empty() {
            // hint expressions may use the signature's names and enclosing loop variables
            let mut sc = self.scope_at(usize::MAX);
            for l in &self.loops {
                if let Some(h) = self.heads.get(&l.head) {
                    for (n, v) in &h.extra {
                        sc.insert(n.clone(), *v);
                    }
                }
            }
            for (n, e) in hints {
                let Some(v) = hint_scope.get(n) else { continue };
                if th.contains_key(v) {
                    continue;
                }
                let x = sig::lin(e, &sc).map_err(|m| CheckError {
                    callee: None,
                    rule: Rule::Syntax,
                    line: self.line,
                    msg: format!("in 'with': {m}"),
                })?;
                th.insert(*v, x);
            }
        }
        let _ = st;
        Ok(())
    }

    /// Σ_edge ⊑ θ(Σ_target) (the proof's D7).
    fn subtype(
        &mut self,
        e: &State,
        h: &Head,
        th: &BTreeMap<Var, Lin>,
        rule: Rule,
        back_head: Option<usize>,
    ) -> F<()> {
        let t = &h.state;
        if e.extra.depth != t.extra.depth {
            return self.err(
                Rule::StackShape,
                "frame depth differs from the annotated point (S3)",
            );
        }
        let bindings = Reg::all().skip(1).map(|r| {
            let i = r.0 as usize;
            (r, Some(&e.regs[i]), &t.regs[i])
        });
        match crate::point::check_values(bindings, th, |r, have, want| {
            self.prove_eq64(e, have, want, &format!("{r} at the annotated point"))
        }) {
            Ok(()) => {}
            Err(BindingMismatch::Overflow) => return Err(ovf(self.line).into()),
            Err(BindingMismatch::Value {
                key,
                actual,
                expected,
            }) => {
                return self.err(
                    rule,
                    format!(
                        "{key} is {} here but the annotation at line {} needs {}{}",
                        self.show(actual.expect("RV64 register bindings are dense")),
                        h.line,
                        self.show(&expected),
                        self.fail_detail(e)
                    ),
                );
            }
        }
        match check_bindings(&e.slots.wide, &t.slots.wide, th, |have, want| {
            self.prove_eq64(e, have, want, "slot")
        }) {
            Ok(()) => {}
            Err(BindingMismatch::Overflow) => return Err(ovf(self.line).into()),
            Err(BindingMismatch::Value { key, .. }) => {
                if let Some(hix) = back_head {
                    let mut drops = Drops::default();
                    drops.slots.insert((hix, key));
                    return Err(Fail::Retry(drops));
                }
                return self.err(
                    rule,
                    format!("slot {key} does not match the annotated point"),
                );
            }
        }
        for c in &t.caps {
            let Some(ec) = e.caps.iter().find(|d| d.id == c.id).cloned() else {
                return self.err(
                    rule,
                    format!(
                        "capability #{} held at the annotated point is missing on this edge{}",
                        c.id,
                        self.fail_detail(e)
                    ),
                );
            };
            let Some(g) = c.guard.map_lin(&mut |x| x.subst_all(th)) else {
                return Err(ovf(self.line).into());
            };
            if g != ec.guard && ec.guard != Formula::True {
                let imp = crate::transfer::guarded_fact(&g, ec.guard.clone());
                if !self.prove(e, &imp, "capability guard") {
                    return self.err(
                        rule,
                        format!("capability #{}: its guard is weaker on this edge", c.id),
                    );
                }
            }
            if let (CapKind::Bytes { u8s, .. }, CapKind::Bytes { u8s: eu, .. }) =
                (&c.kind, &ec.kind)
            {
                self.check_edge_fields(e, eu, u8s, th, rule, back_head, c.id, true)?;
            }
            if let (CapKind::Bytes { i32s, .. }, CapKind::Bytes { i32s: ei, .. }) =
                (&c.kind, &ec.kind)
            {
                self.check_edge_fields(e, ei, i32s, th, rule, back_head, c.id, true)?;
            }
            if let (CapKind::Bytes { fields, .. }, CapKind::Bytes { fields: ef, .. }) =
                (&c.kind, &ec.kind)
            {
                self.check_edge_fields(e, ef, fields, th, rule, back_head, c.id, false)?;
            }
        }
        // An inherited fact only discharges the target fact if θ leaves it unchanged.
        let required = t.facts.iter().filter_map(|(id, fact)| {
            let mut variables = BTreeSet::new();
            fact.vars(&mut variables);
            let inherited = e.facts.iter().any(|(j, _)| j == id)
                && !variables.iter().any(|v| th.contains_key(v));
            (!inherited).then_some(fact)
        });
        if let Err(query) =
            crate::point::check_facts(required, th, |g| self.prove(e, g, "annotation constraint"))
        {
            let g = query.ok_or_else(|| ovf(self.line))?;
            return self.err(
                rule,
                format!(
                    "the constraint {} of the annotation at line {} does not follow here{}",
                    self.showf(&g),
                    h.line,
                    self.fail_detail(e)
                ),
            );
        }
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    fn check_edge_fields(
        &mut self,
        edge: &State,
        actual: &BTreeMap<i128, Lin>,
        expected: &BTreeMap<i128, Lin>,
        th: &BTreeMap<Var, Lin>,
        rule: Rule,
        back_head: Option<usize>,
        cap_id: u32,
        byte: bool,
    ) -> F<()> {
        match check_bindings(actual, expected, th, |have, want| {
            if byte {
                self.prove_eq(edge, have, want, "byte field")
            } else {
                self.prove_eq64(edge, have, want, "field")
            }
        }) {
            Ok(()) => Ok(()),
            Err(BindingMismatch::Overflow) => Err(ovf(self.line).into()),
            Err(BindingMismatch::Value { key, .. }) => {
                if let Some(head) = back_head {
                    let mut drops = Drops::default();
                    let field = if byte { -1 - key } else { key };
                    drops.fields.insert((head, cap_id, field));
                    return Err(Fail::Retry(drops));
                }
                let label = if byte { "byte field" } else { "field" };
                self.err(
                    rule,
                    format!("{label} {key} of capability #{cap_id} does not match"),
                )
            }
        }
    }

    fn back_edge(&mut self, src: usize, t: usize, e: State) -> F<()> {
        let Some(h) = self.heads.remove(&t) else {
            return self.err(
                Rule::Cfg,
                "backward jump to a loop head that was never reached",
            );
        };
        let r = (|| -> F<()> {
            let th = self.check_annotation_edge(&h, &e, src, t, Rule::LoopInv, Some(t))?;
            if let Some(m) = &h.measure {
                use crate::transfer::{DecreaseFailure, DecreaseProof, check_decrease};
                match check_decrease(m, &th, DecreaseProof::Conjunction, |goal| {
                    self.prove(&e, goal, "decreases")
                }) {
                    Ok(()) => {}
                    Err(DecreaseFailure::Overflow) => return Err(ovf(self.line).into()),
                    Err(DecreaseFailure::Nonnegative) => unreachable!("conjunctive decrease query"),
                    Err(DecreaseFailure::Strict(next)) => {
                        return self.err(Rule::LoopDecreases, format!(
                            "the measure {} does not decrease to {} while staying ≥ 0 on this back edge{}",
                            self.show(m), self.show(&next), self.fail_detail(&e)
                        ));
                    }
                }
            }
            Ok(())
        })();
        self.heads.insert(t, h);
        r
    }

    // ------------------------------------------------------------------ helpers

    fn reg(&self, st: &State, r: Reg) -> Lin {
        st.regs[r.0 as usize].clone()
    }

    fn set(&mut self, st: &mut State, rd: Reg, e: Lin) -> F<()> {
        if rd == ZERO {
            return Ok(());
        }
        if rd == SP {
            return self.err(
                Rule::StackShape,
                "sp is written only by 'addi sp, sp, ±F' (S3)",
            );
        }
        st.regs[rd.0 as usize] = e;
        Ok(())
    }

    fn add_sub(&self, st: &State, lhs: Operand<Reg>, rhs: Operand<Reg>, subtract: bool) -> F<Lin> {
        AddSub { lhs, rhs, subtract }
            .evaluate(|r| Some(self.reg(st, r)))
            .ok()
            .flatten()
            .map(|result| result.value)
            .ok_or_else(|| ovf(self.line).into())
    }

    /// A fresh variable for an unknown 64-bit word: `0 ≤ x < 2^64`.
    fn unknown_word(&mut self, st: &mut State, base: &str) -> Lin {
        let x = Lin::var(self.fresh(base));
        self.add_fact(st, Formula::in_u64(&x).unwrap());
        x
    }

    /// `srai` by 63 of a signed value `e`: a fresh `m` with `m = −1 ∧ e < 0 ∨ m = 0 ∧ e ≥ 0`
    /// (as the Lean checker's `Fn.signMask`).
    fn sign_mask(&mut self, st: &mut State, e: &Lin) -> F<Lin> {
        let line = self.line;
        let m = Lin::var(self.fresh("m"));
        let neg = Formula::and(vec![
            Formula::eq(&m, &Lin::konst(-1)).ok_or_else(|| ovf(line))?,
            Formula::lt(e, &Lin::default()).ok_or_else(|| ovf(line))?,
        ]);
        let pos = Formula::and(vec![Formula::Eq(m.clone()), Formula::Ge(e.clone())]);
        self.add_fact(st, Formula::or(vec![neg, pos]));
        Ok(m)
    }

    fn urep(&mut self, st: &mut State, e: &Lin) -> F<Lin> {
        self.representative(st, e, false)
    }

    fn srep(&mut self, st: &mut State, e: &Lin) -> F<Lin> {
        self.representative(st, e, true)
    }

    /// Use a bounded congruent expression without introducing a quotient witness.
    fn representative(&mut self, st: &mut State, e: &Lin, signed: bool) -> F<Lin> {
        if let Some(value) = e.as_const() {
            return Ok(Lin::konst(crate::transfer::constant_representative(
                value, TWO64, signed,
            )));
        }
        let (name, reason, range) = if signed {
            (
                "s",
                "s(e) = e",
                sig::range_fact(crate::syntax::RangeKind::I64, e),
            )
        } else {
            (
                "u",
                "u(e) = e",
                Formula::in_u64(e).ok_or_else(|| ovf(self.line))?,
            )
        };
        if self.prove(st, &range, reason) {
            return Ok(e.clone());
        }
        let x = Lin::var(self.fresh(name));
        let difference = e.sub(&x).ok_or_else(|| ovf(self.line))?;
        let [lo, hi, congruence] =
            crate::transfer::representative_facts(&x, TWO64, signed, difference).unwrap();
        self.add_fact(st, congruence);
        self.add_fact(st, Formula::and(vec![lo, hi]));
        Ok(x)
    }

    /// The quotient `q = ⌊e / d⌋` (fresh), as `0 ≤ e − d·q < d` (no remainder variable).
    fn divq(&mut self, st: &mut State, e: &Lin, d: i128) -> F<Lin> {
        let line = self.line;
        let q = Lin::var(self.fresh("q"));
        let facts = crate::transfer::quotient_facts(
            e,
            &q,
            d,
            crate::transfer::QuotientProof::RemainderBounds,
        )
        .ok_or_else(|| ovf(line))?;
        for fact in facts {
            self.add_fact(st, fact);
        }
        Ok(q)
    }

    /// The remainder `r = e mod d` (fresh), as `d ∣ e − r`, `0 ≤ r < d` (no quotient variable).
    fn divr(&mut self, st: &mut State, e: &Lin, d: i128) -> F<Lin> {
        let line = self.line;
        let r = Lin::var(self.fresh("r"));
        let [lo, hi, divides] =
            crate::transfer::unsigned_representative(e, &r, d).ok_or_else(|| ovf(line))?;
        for fact in [divides, lo, hi] {
            self.add_fact(st, fact);
        }
        Ok(r)
    }

    /// Bounds read off the facts are hints and must still be established by a query.
    fn int_bound(&mut self, st: &State, e: &Lin, upper: bool) -> Option<i128> {
        let (bound, goal) =
            presburger::affine_bound(st.facts.iter().map(|(_, fact)| fact), e, upper)?;
        self.prove(st, &goal, "operand bound").then_some(bound)
    }

    /// `mul` of two non-constant operands of known ranges: a fresh `x` (the integer product,
    /// congruent to the word mod 2^64) between the corner products, and `x ≥ 0` for a square.
    /// Otherwise an unknown word.
    fn mul_bounded(&mut self, st: &mut State, a: &Lin, b: &Lin) -> F<Lin> {
        let bounds = (
            self.int_bound(st, a, false),
            self.int_bound(st, a, true),
            self.int_bound(st, b, false),
            self.int_bound(st, b, true),
        );
        if let (Some(l1), Some(u1), Some(l2), Some(u2)) = bounds {
            let cs = [l1 * l2, l1 * u2, u1 * l2, u1 * u2];
            let (lo, hi) = (*cs.iter().min().unwrap(), *cs.iter().max().unwrap());
            let x = Lin::var(self.fresh("p"));
            self.add_fact(st, Formula::le(&Lin::konst(lo), &x).unwrap());
            self.add_fact(st, Formula::le(&x, &Lin::konst(hi)).unwrap());
            if a == b {
                self.add_fact(st, Formula::Ge(x.clone()));
            }
            return Ok(x);
        }
        Ok(self.unknown_word(st, "x"))
    }

    /// `mulw` of bounded operands (the Lean `mulwBound`): the product `p` within the corner
    /// bounds, and the result `w`, its sign-extended low word: `2^32 | p − w`,
    /// `−2^31 ≤ w < 2^31`.
    fn mulw_bounded(&mut self, st: &mut State, a: &Lin, b: &Lin) -> F<Lin> {
        let bounds = (
            self.int_bound(st, a, false),
            self.int_bound(st, a, true),
            self.int_bound(st, b, false),
            self.int_bound(st, b, true),
        );
        let (Some(l1), Some(u1), Some(l2), Some(u2)) = bounds else {
            return Ok(self.unknown_word(st, "x"));
        };
        let cs = [l1 * l2, l1 * u2, u1 * l2, u1 * u2];
        let (lo, hi) = (*cs.iter().min().unwrap(), *cs.iter().max().unwrap());
        let p = Lin::var(self.fresh("p"));
        self.add_fact(st, Formula::le(&Lin::konst(lo), &p).unwrap());
        self.add_fact(st, Formula::le(&p, &Lin::konst(hi)).unwrap());
        if a == b {
            self.add_fact(st, Formula::Ge(p.clone()));
        }
        let w = Lin::var(self.fresh("w"));
        self.add_fact(
            st,
            Formula::Dvd(1 << 32, p.sub(&w).ok_or_else(|| ovf(self.line))?),
        );
        self.add_fact(st, Formula::le(&Lin::konst(-(1 << 31)), &w).unwrap());
        self.add_fact(st, Formula::lt(&w, &Lin::konst(1 << 31)).unwrap());
        Ok(w)
    }

    /// The 32-bit result rule: `e = x + 2^32·j`, `−2^31 ≤ x < 2^31`.
    fn word32(&mut self, st: &mut State, e: &Lin) -> F<Lin> {
        if let Some(c) = e.as_const() {
            return Ok(Lin::konst(c.rem_euclid(1 << 32) as u32 as i32 as i128));
        }
        // Already a signed 32-bit value: sign extension keeps it.
        let lo = Formula::le(&Lin::konst(-(1 << 31)), e).ok_or_else(|| ovf(self.line))?;
        let hi = Formula::lt(e, &Lin::konst(1 << 31)).ok_or_else(|| ovf(self.line))?;
        if self.prove(st, &Formula::and(vec![lo, hi]), "32-bit range") {
            return Ok(e.clone());
        }
        let x = Lin::var(self.fresh("w"));
        self.add_fact(
            st,
            Formula::Dvd(1 << 32, e.sub(&x).ok_or_else(|| ovf(self.line))?),
        );
        self.add_fact(st, Formula::le(&Lin::konst(-(1 << 31)), &x).unwrap());
        self.add_fact(st, Formula::lt(&x, &Lin::konst(1 << 31)).unwrap());
        Ok(x)
    }

    /// zext32(e): `e = z + 2^32·j`, `0 ≤ z < 2^32`.
    fn zext32(&mut self, st: &mut State, e: &Lin) -> F<Lin> {
        if let Some(c) = e.as_const() {
            return Ok(Lin::konst(c.rem_euclid(1 << 32)));
        }
        self.divr(st, e, 1 << 32)
    }

    /// `x` with `x = 1 ⇔ a < b` (given representatives).
    fn set_less(&mut self, st: &mut State, a: &Lin, b: &Lin) -> F<Lin> {
        if let (Some(x), Some(y)) = (a.as_const(), b.as_const()) {
            return Ok(Lin::konst((x < y) as i128));
        }
        let x = Lin::var(self.fresh("b"));
        let one = Formula::eq(&x, &Lin::konst(1)).unwrap();
        let zero = Formula::eq(&x, &Lin::konst(0)).unwrap();
        let lt = Formula::lt(a, b).ok_or_else(|| ovf(self.line))?;
        let ge = Formula::le(b, a).ok_or_else(|| ovf(self.line))?;
        self.add_fact(st, crate::transfer::cases((one, lt), (zero, ge)));
        Ok(x)
    }

    // ------------------------------------------------------------------ one instruction

    fn step(&mut self, ix: usize, mut st: State) -> F<Vec<(usize, State)>> {
        let pi: &PInstr = &self.f.instrs[ix];
        let ins = pi.instr.clone();
        let next = ix + 1;
        let me = self.me;
        // The immediate of a `%pcrel_lo(label)` operand is the variable L of that auipc
        let sym_off: Option<Lin> = match &pi.reloc {
            Some(Reloc::PcrelLo(label)) => {
                let aix = self.f.labels[label];
                Some(Lin::var(self.lo_var(aix)))
            }
            _ => None,
        };
        if let (Instr::Auipc { rd, .. }, Some(Reloc::LinkedAuipc(value))) = (&ins, &pi.reloc) {
            self.set(&mut st, *rd, Lin::konst(i128::from(*value)))?;
            return Ok(vec![(next, st)]);
        }
        if let (Instr::Auipc { rd, .. }, Some(Reloc::PcrelHi(sym))) = (&ins, &pi.reloc) {
            // auipc rd, %pcrel_hi(sym) = ℓ_sym − lo, where lo is the paired %pcrel_lo value
            let l = self.ck.sym_vars[sym];
            let lo = self.lo_var(ix);
            let e = Lin::var(l)
                .sub(&Lin::var(lo))
                .ok_or_else(|| ovf(self.line))?;
            self.set(&mut st, *rd, e)?;
            return Ok(vec![(next, st)]);
        }
        if let Some(off) = sym_off.clone() {
            match &ins {
                Instr::IOp {
                    op: IOp::Addi,
                    rd,
                    rs1,
                    ..
                } => {
                    let e = self
                        .reg(&st, *rs1)
                        .add(&off)
                        .ok_or_else(|| ovf(self.line))?;
                    self.set(&mut st, *rd, e)?;
                }
                Instr::Load { op, rd, rs1, .. } => self.load(&mut st, *op, *rd, *rs1, off)?,
                Instr::Store { op, rs1, rs2, .. } => self.store(&mut st, *op, *rs1, *rs2, off)?,
                _ => unreachable!("checked by structure()"),
            }
            return Ok(vec![(next, st)]);
        }
        // constant folding: all register operands constant
        if let Some((rd, r1, r2)) = comp_operands(&ins) {
            let a = st.regs[r1.0 as usize].as_const();
            let b = st.regs[r2.0 as usize].as_const();
            if let (Some(a), Some(b)) = (a, b)
                && !(rd == SP)
            {
                let (a, b) = (a.rem_euclid(TWO64) as u64, b.rem_euclid(TWO64) as u64);
                if let Some(v) = eval(&ins, a, b) {
                    // the signed representative (as the Lean checker's `lui` and `word32`)
                    self.set(&mut st, rd, Lin::konst(v as i64 as i128))?;
                    return Ok(vec![(next, st)]);
                }
            }
        }
        let line_ = self.line;
        let ovf_ = move || ovf(line_);
        match ins {
            Instr::IOp {
                op: IOp::Addi,
                rd,
                rs1,
                imm,
            } if rd == SP => {
                if rs1 != SP {
                    return self.err(
                        Rule::StackShape,
                        "sp is written only by 'addi sp, sp, ±F' (S3)",
                    );
                }
                self.frame_move(&mut st, imm)?;
                Ok(vec![(next, st)])
            }
            Instr::IOp { op, rd, rs1, imm } => {
                let e = self.reg(&st, rs1);
                let v = match op {
                    IOp::Addi => self.add_sub(
                        &st,
                        Operand::Register(rs1),
                        Operand::Immediate(imm as i128),
                        false,
                    )?,
                    IOp::Xori if imm == -1 => Lin::konst(-1).sub(&e).ok_or_else(ovf_)?,
                    IOp::Andi => self.and_const(&mut st, &e, imm as i128)?,
                    IOp::Ori => self.bitop(&mut st, BitOp::Or, &e, &Lin::konst(imm as i128))?,
                    IOp::Xori => self.bitop(&mut st, BitOp::Xor, &e, &Lin::konst(imm as i128))?,
                    IOp::Sltiu => {
                        let u = self.urep(&mut st, &e)?;
                        self.set_less(&mut st, &u, &Lin::konst((imm as i128).rem_euclid(TWO64)))?
                    }
                    IOp::Slti => {
                        let s = self.srep(&mut st, &e)?;
                        self.set_less(&mut st, &s, &Lin::konst(imm as i128))?
                    }
                };
                self.set(&mut st, rd, v)?;
                Ok(vec![(next, st)])
            }
            Instr::Lui { rd, imm } => {
                let v = ((imm as u64) << 12) as u32 as i32 as i128;
                self.set(&mut st, rd, Lin::konst(v))?;
                Ok(vec![(next, st)])
            }
            Instr::Addiw { rd, rs1, imm } => {
                let e = self.reg(&st, rs1).add_const(imm as i128).ok_or_else(ovf_)?;
                let v = self.word32(&mut st, &e)?;
                self.set(&mut st, rd, v)?;
                Ok(vec![(next, st)])
            }
            Instr::Shift { op, rd, rs1, sh } => {
                let e = self.reg(&st, rs1);
                let p = 1i128 << sh;
                let v = match op {
                    ShOp::Slli => e.scale(p).ok_or_else(ovf_)?,
                    ShOp::Srli => {
                        let u = self.urep(&mut st, &e)?;
                        self.divq(&mut st, &u, p)?
                    }
                    ShOp::Srai => {
                        let s = self.srep(&mut st, &e)?;
                        if sh == 63 && s.as_const().is_none() {
                            self.sign_mask(&mut st, &s)?
                        } else {
                            self.divq(&mut st, &s, p)?
                        }
                    }
                    ShOp::SlliUw => {
                        let z = self.zext32(&mut st, &e)?;
                        z.scale(p).ok_or_else(ovf_)?
                    }
                    ShOp::Rori => self.unknown_word(&mut st, "x"),
                };
                self.set(&mut st, rd, v)?;
                Ok(vec![(next, st)])
            }
            Instr::ShiftW { op, rd, rs1, sh } => {
                let e = self.reg(&st, rs1);
                let v = match op {
                    ShWOp::Slliw => {
                        let m = e.scale(1i128 << sh).ok_or_else(ovf_)?;
                        self.word32(&mut st, &m)?
                    }
                    // srliw by c ≥ 1: the low word shifted right, < 2^31, so sign extension
                    // keeps it: zext32(e) = 2^c·x + r
                    ShWOp::Srliw if sh >= 1 => {
                        let z = self.zext32(&mut st, &e)?;
                        self.divq(&mut st, &z, 1i128 << sh)?
                    }
                    // sraiw: the low word's signed value divided by 2^sh, rounded down
                    ShWOp::Sraiw => {
                        let w = self.word32(&mut st, &e)?;
                        self.divq(&mut st, &w, 1i128 << sh)?
                    }
                    _ => self.unknown_word(&mut st, "x"),
                };
                self.set(&mut st, rd, v)?;
                Ok(vec![(next, st)])
            }
            Instr::ROp { op, rd, rs1, rs2 } => {
                let (a, b) = (self.reg(&st, rs1), self.reg(&st, rs2));
                let v = match op {
                    ROp::Add | ROp::Sub => self.add_sub(
                        &st,
                        Operand::Register(rs1),
                        Operand::Register(rs2),
                        op == ROp::Sub,
                    )?,
                    ROp::Sh1add | ROp::Sh2add | ROp::Sh3add => {
                        let k = match op {
                            ROp::Sh1add => 2,
                            ROp::Sh2add => 4,
                            _ => 8,
                        };
                        a.scale(k).and_then(|x| x.add(&b)).ok_or_else(ovf_)?
                    }
                    ROp::Mul => {
                        match crate::transfer::affine_product(&a, &b).map_err(|_| ovf_())? {
                            Some(value) => value,
                            None => self.mul_bounded(&mut st, &a, &b)?,
                        }
                    }
                    ROp::And => match (a.as_const(), b.as_const()) {
                        (Some(c), _) => self.and_const(&mut st, &b, signed64(c))?,
                        (_, Some(c)) => self.and_const(&mut st, &a, signed64(c))?,
                        _ => self.bitop(&mut st, BitOp::And, &a, &b)?,
                    },
                    ROp::Or => self.bitop(&mut st, BitOp::Or, &a, &b)?,
                    ROp::Xor => self.bitop(&mut st, BitOp::Xor, &a, &b)?,
                    ROp::Sltu => {
                        let (ua, ub) = (self.urep(&mut st, &a)?, self.urep(&mut st, &b)?);
                        self.set_less(&mut st, &ua, &ub)?
                    }
                    ROp::Slt => {
                        let (sa, sb) = (self.srep(&mut st, &a)?, self.srep(&mut st, &b)?);
                        self.set_less(&mut st, &sa, &sb)?
                    }
                    ROp::Minu | ROp::Maxu | ROp::Min | ROp::Max => {
                        let unsigned = matches!(op, ROp::Minu | ROp::Maxu);
                        let (ra, rb) = if unsigned {
                            (self.urep(&mut st, &a)?, self.urep(&mut st, &b)?)
                        } else {
                            (self.srep(&mut st, &a)?, self.srep(&mut st, &b)?)
                        };
                        let x = Lin::var(self.fresh("m"));
                        let min = matches!(op, ROp::Minu | ROp::Min);
                        let (f1, f2) = if min {
                            (Formula::le(&x, &ra), Formula::le(&x, &rb))
                        } else {
                            (Formula::le(&ra, &x), Formula::le(&rb, &x))
                        };
                        self.add_fact(&mut st, f1.ok_or_else(ovf_)?);
                        self.add_fact(&mut st, f2.ok_or_else(ovf_)?);
                        let eitheror = Formula::or(vec![
                            Formula::eq(&x, &ra).ok_or_else(ovf_)?,
                            Formula::eq(&x, &rb).ok_or_else(ovf_)?,
                        ]);
                        self.add_fact(&mut st, eitheror);
                        x
                    }
                    ROp::Remu | ROp::Divu => {
                        // Without a provably positive divisor the result is a fresh word and the
                        // representatives' facts are dropped, as in the Lean checker
                        // (`Fn.arith2Div` falls through to `anyWord`).
                        let before = st.clone();
                        let ua = self.urep(&mut st, &a)?;
                        match b.as_const().map(|c| c.rem_euclid(TWO64)) {
                            Some(c) if c > 0 => {
                                if op == ROp::Remu {
                                    self.divr(&mut st, &ua, c)?
                                } else {
                                    self.divq(&mut st, &ua, c)?
                                }
                            }
                            _ => {
                                let ub = self.urep(&mut st, &b)?;
                                let pos = Formula::lt(&Lin::konst(0), &ub).ok_or_else(ovf_)?;
                                let what = if op == ROp::Remu {
                                    "remu divisor > 0"
                                } else {
                                    "divu divisor > 0"
                                };
                                if !self.prove(&st, &pos, what) {
                                    st = before;
                                    return {
                                        let x = self.unknown_word(&mut st, "x");
                                        self.set(&mut st, rd, x)?;
                                        Ok(vec![(next, st)])
                                    };
                                }
                                let x = self.unknown_word(&mut st, "x");
                                if op == ROp::Remu {
                                    self.add_fact(&mut st, Formula::lt(&x, &ub).ok_or_else(ovf_)?);
                                }
                                self.add_fact(&mut st, Formula::le(&x, &ua).ok_or_else(ovf_)?);
                                x
                            }
                        }
                    }
                    _ => self.unknown_word(&mut st, "x"),
                };
                self.set(&mut st, rd, v)?;
                Ok(vec![(next, st)])
            }
            Instr::RWOp { op, rd, rs1, rs2 } => {
                let (a, b) = (self.reg(&st, rs1), self.reg(&st, rs2));
                let v = match op {
                    RWOp::Addw | RWOp::Subw => {
                        let s = self.add_sub(
                            &st,
                            Operand::Register(rs1),
                            Operand::Register(rs2),
                            op == RWOp::Subw,
                        )?;
                        self.word32(&mut st, &s)?
                    }
                    // srlw by a constant amount c (mod 32) ≥ 1: as srliw
                    RWOp::Srlw if b.as_const().is_some_and(|c| c.rem_euclid(32) >= 1) => {
                        let c = b.as_const().unwrap().rem_euclid(32);
                        let z = self.zext32(&mut st, &a)?;
                        self.divq(&mut st, &z, 1i128 << c)?
                    }
                    RWOp::Mulw => {
                        match crate::transfer::affine_product(&a, &b).map_err(|_| ovf_())? {
                            Some(value) => self.word32(&mut st, &value)?,
                            None => self.mulw_bounded(&mut st, &a, &b)?,
                        }
                    }
                    RWOp::AddUw | RWOp::Sh1addUw | RWOp::Sh2addUw | RWOp::Sh3addUw => {
                        let k = match op {
                            RWOp::AddUw => 1,
                            RWOp::Sh1addUw => 2,
                            RWOp::Sh2addUw => 4,
                            _ => 8,
                        };
                        let z = self.zext32(&mut st, &a)?;
                        z.scale(k).and_then(|x| x.add(&b)).ok_or_else(ovf_)?
                    }
                    _ => self.unknown_word(&mut st, "x"),
                };
                self.set(&mut st, rd, v)?;
                Ok(vec![(next, st)])
            }
            Instr::UOp { op, rd, rs1 } => {
                let e = self.reg(&st, rs1);
                let v = match op {
                    UOp::ZextH => self.divr(&mut st, &e, 1 << 16)?,
                    UOp::Clz | UOp::Ctz | UOp::Cpop => {
                        let x = self.unknown_word(&mut st, "x");
                        self.add_fact(&mut st, Formula::le(&x, &Lin::konst(64)).unwrap());
                        x
                    }
                    UOp::Clzw | UOp::Ctzw | UOp::Cpopw => {
                        let x = self.unknown_word(&mut st, "x");
                        self.add_fact(&mut st, Formula::le(&x, &Lin::konst(32)).unwrap());
                        x
                    }
                    _ => self.unknown_word(&mut st, "x"),
                };
                self.set(&mut st, rd, v)?;
                Ok(vec![(next, st)])
            }
            Instr::Load { op, rd, rs1, off } => {
                self.load(&mut st, op, rd, rs1, Lin::konst(off as i128))?;
                Ok(vec![(next, st)])
            }
            Instr::Store { op, rs1, rs2, off } => {
                self.store(&mut st, op, rs1, rs2, Lin::konst(off as i128))?;
                Ok(vec![(next, st)])
            }
            Instr::Branch {
                op,
                rs1,
                rs2,
                target,
            } => {
                let Target::Local(t) = target else {
                    unreachable!()
                };
                let (a, b) = (self.reg(&st, rs1), self.reg(&st, rs2));
                let (taken, not) = match op {
                    BrOp::Beq | BrOp::Bne => {
                        let equal = Formula::eq64(&a, &b).ok_or_else(ovf_)?;
                        crate::transfer::branch_guards(equal, op == BrOp::Beq)
                    }
                    BrOp::Bltu | BrOp::Bgeu | BrOp::Blt | BrOp::Bge => {
                        let signed = matches!(op, BrOp::Blt | BrOp::Bge);
                        let lhs = self.representative(&mut st, &a, signed)?;
                        let rhs = self.representative(&mut st, &b, signed)?;
                        let lt = Formula::lt(&lhs, &rhs).ok_or_else(ovf_)?;
                        let ge = Formula::le(&rhs, &lhs).ok_or_else(ovf_)?;
                        if matches!(op, BrOp::Blt | BrOp::Bltu) {
                            (lt, ge)
                        } else {
                            (ge, lt)
                        }
                    }
                };
                Ok(branch(
                    &st,
                    [(t, Some(taken)), (next, Some(not))],
                    &[],
                    |st, mut facts| {
                        let f = facts.pop().expect("RV64 branch supplies one guard");
                        // An edge whose condition the facts refute is never taken. Ask
                        // Ψ ⊢ ¬f, so unrelated facts are left out.
                        if self.prove(st, &Formula::negate(f.clone()), "edge reachable?") {
                            return None;
                        }
                        let mut point = st.clone();
                        self.add_fact(&mut point, f);
                        Some(point)
                    },
                ))
            }
            Instr::Jal { rd, target } => match target {
                Target::Local(t) => Ok(vec![(t, st)]),
                Target::Symbol(f) => {
                    if rd == ZERO {
                        self.tail_call(&st, &f, ix)?;
                        Ok(vec![])
                    } else {
                        let s = self.call(&st, &f, ix, RA)?;
                        Ok(self.returns_to(&f, next, s))
                    }
                }
            },
            Instr::CallPair { rd, tmp, target } => {
                let Target::Symbol(f) = target else {
                    unreachable!()
                };
                if rd == ZERO {
                    // tmp is clobbered before the jump; the callee sees it as int
                    let mut s = st.clone();
                    let v = self.fresh(tmp.name());
                    self.set(&mut s, tmp, Lin::var(v))?;
                    self.tail_call(&s, &f, ix)?;
                    Ok(vec![])
                } else {
                    let s = self.call(&st, &f, ix, tmp)?;
                    Ok(self.returns_to(&f, next, s))
                }
            }
            Instr::Jalr { .. } => unreachable!("returns are routed by the body checker"),
            Instr::Ecall => {
                let a7 = self.reg(&st, A7);
                let Some(num) = a7.as_const() else {
                    return self.err(
                        Rule::Syscall,
                        format!("ecall needs a7 to be a constant, it is {}", self.show(&a7)),
                    );
                };
                match num {
                    93 | 94 if !self.me.exits => self.err(
                        Rule::Syscall,
                        format!("ecall {num} ends the process: the signature needs 'exits'"),
                    ),
                    93 | 94 => Ok(vec![]),
                    63 | 64 => {
                        let Some(sg) = sig::syscall_sig(num, &mut self.ck.names) else {
                            unreachable!()
                        };
                        let s = self.apply_call(&st, &sg, ix, None)?;
                        Ok(vec![(next, s)])
                    }
                    _ => self.err(
                        Rule::Syscall,
                        format!("syscall {num} is not one of 63, 64, 93, 94"),
                    ),
                }
            }
            Instr::Unimp => self.err(
                Rule::Profile,
                "unimp has no step: a safe function may not reach it",
            ),
            Instr::Auipc { .. } => {
                self.err(Rule::StaticData, "auipc: static data is not supported")
            }
            #[allow(unreachable_patterns)]
            _ => {
                let _ = me;
                self.err(Rule::Profile, "instruction not handled")
            }
        }
    }

    /// `and`/`or`/`xor`: exact on two values provably in {0, 1}; `or`/`xor` with a
    /// constant whose bits are provably disjoint from the other operand's is `+`; an `xor`
    /// result remembers its operands for the mask rule in `and_const`.
    fn bitop(&mut self, st: &mut State, op: BitOp, a: &Lin, b: &Lin) -> F<Lin> {
        let line_ = self.line;
        let ovf_ = move || ovf(line_);
        // constant operand (or both: folded earlier)
        let (x, c) = match (a.as_const(), b.as_const()) {
            (_, Some(c)) => (a.clone(), Some(c)),
            (Some(c), _) => (b.clone(), Some(c)),
            _ => (a.clone(), None),
        };
        if let (Some(c), BitOp::Or | BitOp::Xor) = (c, op) {
            let cu = c.rem_euclid(TWO64);
            if cu == 0 {
                return Ok(x);
            }
            // or with −2^k (all bits from k up): the low k bits of x, minus 2^k
            let neg = TWO64 - cu;
            if op == BitOp::Or && neg.count_ones() == 1 && neg < TWO64 / 2 && neg > 1 {
                let r = self.divr(st, &x, neg)?;
                return Ok(r.add_const(-neg).ok_or_else(ovf_)?);
            }
            // The general bitwise rule does not introduce an unsigned
            // representative for the operand. Keep this witness only if
            // the constant-folding rule actually uses it.
            let mut candidate = st.clone();
            let u = self.urep(&mut candidate, &x)?;
            let j = cu.trailing_zeros();
            if j > 0
                && self.prove(
                    &candidate,
                    &Formula::lt(&u, &Lin::konst(1i128 << j)).ok_or_else(ovf_)?,
                    "bits below the constant's",
                )
            {
                *st = candidate;
                return Ok(u.add_const(cu).ok_or_else(ovf_)?);
            }
            let top = 128 - cu.leading_zeros();
            if top < 64
                && self.prove(
                    &candidate,
                    &Formula::Dvd(1i128 << top, u.clone()),
                    "bits above the constant's",
                )
            {
                *st = candidate;
                return Ok(u.add_const(cu).ok_or_else(ovf_)?);
            }
        }
        if c.is_none() {
            let bit = |e: &Lin| {
                Formula::and(vec![
                    Formula::Ge(e.clone()),
                    Formula::le(e, &Lin::konst(1)).unwrap_or(Formula::False),
                ])
            };
            if self.prove(st, &bit(a), "0/1 operand") && self.prove(st, &bit(b), "0/1 operand") {
                let x = Lin::var(self.fresh("b"));
                let eqc =
                    |e: &Lin, v: i128| Formula::eq(e, &Lin::konst(v)).unwrap_or(Formula::False);
                let mut cases = Vec::new();
                for (p, q) in [(0, 0), (0, 1), (1, 0), (1, 1)] {
                    let r = match op {
                        BitOp::And => p & q,
                        BitOp::Or => p | q,
                        BitOp::Xor => p ^ q,
                    };
                    cases.push(Formula::and(vec![eqc(a, p), eqc(b, q), eqc(&x, r)]));
                }
                self.add_fact(st, Formula::or(cases));
                return Ok(x);
            }
        }
        if c.is_none() && op == BitOp::Or {
            // operands with disjoint bits: 2^k ∣ a and 0 ≤ b < 2^k give a or b = a + b,
            // as a big-endian word is assembled from shifted bytes
            let shifts: Vec<u32> = self.shift_ks.iter().copied().collect();
            for k in shifts {
                for (p, q) in [(a, b), (b, a)] {
                    let low = Formula::and(vec![
                        Formula::Dvd(1i128 << k, p.clone()),
                        Formula::Ge(q.clone()),
                        Formula::lt(q, &Lin::konst(1i128 << k)).ok_or_else(ovf_)?,
                    ]);
                    if self.prove(st, &low, "or of disjoint bits") {
                        self.or_add_bits.insert(k);
                        return Ok(a.add(b).ok_or_else(ovf_)?);
                    }
                }
            }
        }
        if c.is_none() && op == BitOp::And {
            // and with a mask m ∈ {−1, 0} (seqz/snez then addi −1): a branchless select,
            // 0 when m = 0 and the other operand (mod 2^64) when m = −1
            let mask = |e: &Lin| {
                Formula::and(vec![
                    Formula::le(&Lin::konst(-1), e).unwrap_or(Formula::False),
                    Formula::le(e, &Lin::konst(0)).unwrap_or(Formula::False),
                ])
            };
            for (m, e) in [(a, b), (b, a)] {
                if self.prove(st, &mask(m), "0/−1 mask operand") {
                    let x = self.unknown_word(st, "x");
                    let diff = x.sub(e).ok_or_else(ovf_)?;
                    let one = m.add_const(1).ok_or_else(ovf_)?;
                    self.add_fact(
                        st,
                        crate::transfer::cases(
                            (Formula::Eq(m.clone()), Formula::Eq(x.clone())),
                            (Formula::Eq(one), Formula::Dvd(TWO64, diff)),
                        ),
                    );
                    return Ok(x);
                }
            }
        }
        let x = self.unknown_word(st, "x");
        if op == BitOp::Xor
            && let Some(v) = x.as_var()
        {
            self.xor_defs.insert(v, (a.clone(), b.clone()));
            // a xor b = 0 ⇔ a ≡ b (mod 2^64)
            let d = a.sub(b).ok_or_else(|| ovf(self.line))?;
            let zero = Formula::Eq(x.clone());
            let f = crate::transfer::iff(zero, Formula::Dvd(TWO64, d));
            self.add_fact(st, f);
            // 2^k ∣ x ⇔ 2^k ∣ a − b for the masks the function uses: written into the exported
            // record only (export.rs), not into this checker's queries, which they slow down
            // (musl memccpy); the Lean checker's xor rule writes the same facts for these widths
            self.xor_bits.extend(self.mask_ks.iter().copied());
        }
        if op == BitOp::Or
            && let Some(v) = x.as_var()
        {
            // 2^k ∣ x ⇔ 2^k ∣ a ∧ 2^k ∣ b: like xor's, used where a mask tests x and
            // written into the record by the export
            self.or_defs.insert(v, (a.clone(), b.clone()));
            self.xor_bits.extend(self.mask_ks.iter().copied());
        }
        Ok(x)
    }

    /// `andi`-style rule for a constant mask `c` (signed 64-bit).
    fn and_const(&mut self, st: &mut State, e: &Lin, c: i128) -> F<Lin> {
        let line_ = self.line;
        let ovf_ = move || ovf(line_);
        if let Some(width) = u128::try_from(c)
            .ok()
            .and_then(crate::transfer::low_mask_width)
        {
            // c = 2^k − 1: x = e mod 2^k
            let r = self.divr(st, e, c + 1)?;
            // (a or b) mod 2^k = 0 ⇔ 2^k ∣ a ∧ 2^k ∣ b
            if let Some((a, b)) = e.as_var().and_then(|v| self.or_defs.get(&v)).cloned() {
                self.xor_bits.insert(width);
                let zero = Formula::Eq(r.clone());
                let both = Formula::and(vec![Formula::Dvd(c + 1, a), Formula::Dvd(c + 1, b)]);
                let f = crate::transfer::iff(zero, both);
                self.add_fact(st, f);
            }
            // (a xor b) mod 2^k = 0 ⇔ a ≡ b (mod 2^k)
            if let Some((a, b)) = e.as_var().and_then(|v| self.xor_defs.get(&v)).cloned() {
                self.xor_bits.insert(width);
                let d = a.sub(&b).ok_or_else(ovf_)?;
                let zero = Formula::Eq(r.clone());
                let f = crate::transfer::iff(zero, Formula::Dvd(c + 1, d));
                self.add_fact(st, f);
            }
            return Ok(r);
        }
        if c < 0 && (-c).count_ones() == 1 {
            // c = −2^k: x = u(e) − (u(e) mod 2^k)
            let u = self.urep(st, e)?;
            let q = self.divq(st, &u, -c)?;
            return Ok(q.scale(-c).ok_or_else(ovf_)?);
        }
        if c >= 0 && c.count_ones() == 1 {
            // a single bit 2^k: x ∈ {0, 2^k}, x = 2^k ⇔ bit k of e is set
            let q = self.divq(st, e, c)?; // 0 ≤ e − c·q < c
            let bit = self.divr(st, &q, 2)?; // 2 ∣ q − bit
            return Ok(bit.scale(c).ok_or_else(ovf_)?);
        }
        let x = self.unknown_word(st, "x");
        if c >= 0 {
            self.add_fact(st, Formula::le(&x, &Lin::konst(c)).unwrap());
        }
        Ok(x)
    }

    // ------------------------------------------------------------------ frame

    fn frame_move(&mut self, st: &mut State, imm: i64) -> F<()> {
        let me = self.me;
        let Some(fr) = me.frame.clone() else {
            return self.err(
                Rule::StackShape,
                "sp moves but the signature declares no 'frame' (I8)",
            );
        };
        // the frame is placed from the entry `sp` as the types name it (the Lean `framePush`
        // takes the current binding of `sp`)
        let s0 = self.sp_entry.clone();
        if imm as i128 == -fr.size && st.extra.depth == 0 {
            st.extra.depth = fr.size;
            st.regs[SP.0 as usize] = s0.add_const(-fr.size).unwrap();
            st.slots.wide.clear();
            self.frame_ids.clear();
            for (o, l) in &fr.addr {
                let c = self.new_cap(
                    Formula::True,
                    CapKind::Bytes {
                        base: s0.add_const(o - fr.size).unwrap(),
                        len: Lin::konst(*l),
                        mode: Mode::Rw,
                        heap: false,
                        fields: BTreeMap::new(),
                        u8s: BTreeMap::new(),
                        i32s: BTreeMap::new(),
                    },
                );
                self.frame_ids.push(c.id);
                st.caps.push(c);
            }
            Ok(())
        } else if imm as i128 == fr.size && st.extra.depth == fr.size {
            for id in self.frame_ids.clone() {
                match st.caps.iter().find(|c| c.id == id) {
                    Some(c) if c.guard == Formula::True => {}
                    _ => return self.err(Rule::Frame, "the epilogue needs every address-taken frame range back (it was given away)"),
                }
            }
            st.caps.retain(|c| !self.frame_ids.contains(&c.id));
            st.slots.wide.clear();
            st.extra.depth = 0;
            st.regs[SP.0 as usize] = s0;
            Ok(())
        } else {
            self.err(Rule::StackShape, format!("'addi sp, sp, {imm}' at depth {}: only -{} (prologue) and {} (epilogue) are allowed (S3)", st.extra.depth, fr.size, fr.size))
        }
    }

    fn slot_of(&self, st: &State, rs1: Reg, off: i128) -> Option<i128> {
        if rs1 != SP || st.extra.depth == 0 {
            return None;
        }
        let fr = self.me.frame.as_ref()?;
        fr.slots.contains(&off).then_some(off)
    }

    // ------------------------------------------------------------------ memory

    /// The capability covering `[a, a + w)`, with `w ∣ a`; its index in `st.caps`.
    /// The capability covering the access, and the address expression used: first `a`
    /// itself, then its unsigned representative u(a), which is the actual address
    /// (the proof's Lemma 1) when `a` is only known modulo 2^64.
    fn find_cap(&mut self, st: &mut State, a: &Lin, w: i128, write: bool) -> F<(usize, Lin)> {
        let first = self.find_cap_at(st, a, w, write);
        match first {
            Ok(i) => Ok((i, a.clone())),
            Err(Fail::Err(e)) if e.rule == Rule::MemBounds && !e.msg.contains("aligned") => {
                let u = self.urep(st, a)?;
                if u == *a {
                    return Err(Fail::Err(e));
                }
                match self.find_cap_at(st, &u, w, write) {
                    Ok(i) => Ok((i, u)),
                    Err(_) => Err(Fail::Err(e)),
                }
            }
            Err(e) => Err(e),
        }
    }

    fn find_cap_at(&mut self, st: &mut State, a: &Lin, w: i128, write: bool) -> F<usize> {
        let line_ = self.line;
        let ovf_ = move || ovf(line_);
        // try capabilities sharing variables with the address first
        let mut order: Vec<usize> = (0..st.caps.len()).collect();
        let av: BTreeSet<Var> = a.vars().collect();
        order.sort_by_key(|i| match &st.caps[*i].kind {
            CapKind::Bytes { base, .. } => !base.vars().any(|v| av.contains(&v)),
            _ => true,
        });
        let access = Access {
            address: a,
            width: w,
        };
        let mut ro_hit = false;
        for i in order {
            let c = st.caps[i].clone();
            let CapKind::Bytes {
                base, len, mode, ..
            } = &c.kind
            else {
                continue;
            };
            let covered = access
                .covered(
                    (base, len),
                    &c.guard,
                    AccessProof::BoundsThenGuard,
                    |condition, goal| {
                        let why = match condition {
                            AccessRequirement::Bounds => "access within capability",
                            AccessRequirement::Guard => "capability guard",
                        };
                        self.prove(st, goal, why)
                    },
                )
                .ok_or_else(ovf_)?;
            if !covered {
                continue;
            }
            if c.guard != Formula::True {
                st.caps[i].guard = Formula::True;
            }
            if write && *mode == Mode::Ro {
                ro_hit = true;
                continue;
            }
            if w > 1 && !self.prove(st, &Formula::Dvd(w, a.clone()), "alignment") {
                let msg = format!(
                    "access of {w} bytes at {} is not provably {w}-aligned{}",
                    self.show(a),
                    self.fail_detail(st)
                );
                return self.err(Rule::MemBounds, msg);
            }
            return Ok(i);
        }
        if ro_hit {
            return self.err(
                Rule::MemWrite,
                format!(
                    "store to {}: the capability covering it is read-only",
                    self.show(a)
                ),
            );
        }
        let msg = format!(
            "no capability provably covers the {w}-byte access at {}{}",
            self.show(a),
            self.fail_detail(st)
        );
        self.err(Rule::MemBounds, msg)
    }

    fn load(&mut self, st: &mut State, op: LdOp, rd: Reg, rs1: Reg, off: Lin) -> F<()> {
        if rd == SP {
            return self.err(Rule::StackShape, "load into sp (S3)");
        }
        if let Some(k) = off.as_const().and_then(|o| self.slot_of(st, rs1, o)) {
            if op != LdOp::Ld {
                return self.err(Rule::Frame, "a save slot is accessed only with ld/sd");
            }
            let v = match st.slots.wide.get(&k) {
                Some(e) => e.clone(),
                None => self.unknown_word(st, "x"),
            };
            return self.set(st, rd, v);
        }
        let w = op.width() as i128;
        let (a, _) = crate::transfer::address(
            self.reg(st, rs1),
            &off,
            crate::transfer::Indexing::Offset,
            || Err(ovf(self.line)),
        )?;
        let (i, a) = self.find_cap(st, &a, w, false)?;
        if op == LdOp::Lbu
            && let Some(e) = Self::byte_field(st, &a)
        {
            return self.set(st, rd, e);
        }
        // a 4-byte field (`i32(e)`) at a constant offset of the capability: `e`
        if op == LdOp::Lw
            && let CapKind::Bytes { base, i32s, .. } = &st.caps[i].kind
            && let Some(e) = a
                .sub(base)
                .and_then(|d| d.as_const())
                .and_then(|k| i32s.get(&k).cloned())
        {
            return self.set(st, rd, e);
        }
        if op != LdOp::Lbu
            && op != LdOp::Ld
            && let Some(v) = self.const_load(st, &a, w, op.signed())
        {
            return self.set(st, rd, Lin::konst(v));
        }
        if w == 8
            && let CapKind::Bytes { base, fields, .. } = st.caps[i].kind.clone()
        {
            let d = a.sub(&base).ok_or_else(|| ovf(self.line))?;
            let k = match d.as_const() {
                Some(k) => Some(k),
                None => {
                    let mut hit = None;
                    for k in fields.keys() {
                        if self.prove_eq(st, &d, &Lin::konst(*k), "field offset") {
                            hit = Some(*k);
                            break;
                        }
                    }
                    hit
                }
            };
            if let Some(k) = k
                && let Some(e) = fields.get(&k)
            {
                return self.set(st, rd, e.clone());
            }
        }
        let x = Lin::var(self.fresh("x"));
        use crate::transfer::{LoadExtension, load_limits};
        let extension = if op.signed() {
            LoadExtension::Signed
        } else {
            LoadExtension::Zero
        };
        let (lo, hi) = load_limits(8, w, extension);
        for fact in Formula::bounds(&x, lo, hi).unwrap() {
            self.add_fact(st, fact);
        }
        if op == LdOp::Lbu
            && let CapKind::Bytes {
                base,
                mode: Mode::Ro,
                u8s,
                ..
            } = &mut st.caps[i].kind
            && let Some(d) = a.sub(base).and_then(|d| d.as_const())
        {
            // The byte of a read-only capability does not change while it is held: the
            // loaded value becomes a byte field.
            u8s.insert(d, x.clone());
        }
        self.set(st, rd, x)
    }

    /// The value of a byte field at the address `a`, from any held capability: `a` lies a
    /// constant distance from its base (syntactically, as the Lean checker finds it).
    fn byte_field(st: &State, a: &Lin) -> Option<Lin> {
        st.caps.iter().find_map(|c| {
            let CapKind::Bytes { base, u8s, .. } = &c.kind else {
                return None;
            };
            u8s.get(&a.sub(base)?.as_const()?).cloned()
        })
    }

    /// The value of a `w`-byte little-endian load at `a` when every byte is a constant byte
    /// field (as `byte_field` finds it), sign-extended for a signed load.
    fn const_bytes(st: &State, a: &Lin, w: i128, signed: bool) -> Option<i128> {
        let mut v = 0i128;
        for j in (0..w).rev() {
            let b = Self::byte_field(st, &a.add_const(j)?)?.as_const()?;
            if !(0..256).contains(&b) {
                return None;
            }
            v = v * 256 + b;
        }
        if signed && v >= 1i128 << (8 * w - 1) {
            v -= 1i128 << (8 * w);
        }
        Some(v)
    }

    /// `const_bytes` at `a`, or, failing that, at `base + k` for the first byte field `k` of an
    /// unguarded capability that Ψ proves equal to `a` (an offset with loop variables).
    fn const_load(&mut self, st: &State, a: &Lin, w: i128, signed: bool) -> Option<i128> {
        if let Some(v) = Self::const_bytes(st, a, w, signed) {
            return Some(v);
        }
        let starts: Vec<Lin> = st
            .caps
            .iter()
            .filter(|c| c.guard == Formula::True)
            .flat_map(|c| match &c.kind {
                CapKind::Bytes { base, u8s, .. } => {
                    u8s.keys().filter_map(|k| base.add_const(*k)).collect()
                }
                _ => vec![],
            })
            .collect();
        for s in starts {
            if Self::const_bytes(st, &s, w, signed).is_some()
                && self.prove_eq(st, a, &s, "constant field offset")
            {
                return Self::const_bytes(st, &s, w, signed);
            }
        }
        None
    }

    fn store(&mut self, st: &mut State, op: StOp, rs1: Reg, rs2: Reg, off: Lin) -> F<()> {
        let val = self.reg(st, rs2);
        if let Some(k) = off.as_const().and_then(|o| self.slot_of(st, rs1, o)) {
            if op != StOp::Sd {
                return self.err(Rule::Frame, "a save slot is accessed only with ld/sd");
            }
            st.slots.wide.insert(k, val);
            return Ok(());
        }
        let w = op.width() as i128;
        let (a, _) = crate::transfer::address(
            self.reg(st, rs1),
            &off,
            crate::transfer::Indexing::Offset,
            || Err(ovf(self.line)),
        )?;
        let (i, a) = self.find_cap(st, &a, w, true)?;
        // A store goes through a writable capability, which has no byte fields.
        let CapKind::Bytes {
            base,
            mut fields,
            mode,
            heap,
            len,
            ..
        } = st.caps[i].kind.clone()
        else {
            unreachable!()
        };
        let d = a.sub(&base).ok_or_else(|| ovf(self.line))?;
        match (w, d.as_const()) {
            (8, Some(k)) => {
                fields.retain(|f, _| *f == k || (f - k).abs() >= 8);
                fields.insert(k, val);
            }
            _ if !fields.is_empty() => {
                let end = a.add_const(w).ok_or_else(|| ovf(self.line))?;
                fields = crate::transfer::fields_unaffected(
                    &base,
                    &fields,
                    std::iter::once((&a, &end)),
                    |goal| self.prove(st, goal, "store misses field"),
                )
                .ok_or_else(|| ovf(self.line))?;
            }
            _ => {}
        }
        st.caps[i].kind = CapKind::Bytes {
            base,
            len,
            mode,
            heap,
            fields,
            u8s: BTreeMap::new(),
            i32s: BTreeMap::new(),
        };
        Ok(())
    }

    // ------------------------------------------------------------------ calls

    /// The edge to a call's return point, absent for a callee that never returns.
    fn returns_to(&self, callee: &str, next: usize, st: State) -> Vec<(usize, State)> {
        if self.ck.sigs.get(callee).is_some_and(Sig::no_return) {
            vec![]
        } else {
            vec![(next, st)]
        }
    }

    fn call(&mut self, st: &State, f: &str, ix: usize, link: Reg) -> F<State> {
        let Some(sg) = self.ck.sigs.get(f).cloned() else {
            return self.missing_signature(f, format!("no signature for '{f}'"));
        };
        self.reachable_calls.insert(f.to_owned());
        let _ = link;
        self.apply_call(st, &sg, ix, None)
    }

    fn tail_call(&mut self, st: &State, f: &str, ix: usize) -> F<()> {
        let Some(sg) = self.ck.sigs.get(f).cloned() else {
            return self.missing_signature(f, format!("no signature for '{f}'"));
        };
        self.reachable_calls.insert(f.to_owned());
        if st.extra.depth != 0 {
            return self.err(
                Rule::StackShape,
                "tail call with the frame still allocated (S3)",
            );
        }
        let x_ra = Lin::var(self.x_ra);
        let ra = self.reg(st, RA);
        if !self.prove_eq64(st, &ra, &x_ra, "ra at tail call") {
            return self.err(
                Rule::RetPreserved,
                format!("tail call: ra is {}, not the entry ra", self.show(&ra)),
            );
        }
        let post = self.apply_call(st, &sg, ix, None)?;
        self.ret(&post, Some(&sg), ix)
    }

    /// The call rule (note, 呼出し, steps 1–5) for signature `sg`; returns the state after
    /// the callee returns.
    fn apply_call(&mut self, st: &State, sg: &Sig, ix: usize, _tail: Option<()>) -> F<State> {
        let me = self.me;
        let line_ = self.line;
        let ovf_ = move || ovf(line_);
        let what = if sg.syscall {
            "syscall".to_string()
        } else {
            format!("call of '{}'", sg.name)
        };
        crate::program::check_partial_call(me, sg, self.line, &what)?;
        if sg.ins.iter().any(|(r, _)| *r == SP) {
            return self.err(
                Rule::Sig,
                format!("{what}: a callee typing 'in sp' is not supported"),
            );
        }
        let mut st = st.clone();
        // 1. instantiation
        let mut th: BTreeMap<Var, Lin> = BTreeMap::new();
        let eqs: Vec<(Lin, Lin)> = sg
            .ins
            .iter()
            .map(|(r, e)| (e.clone(), self.reg(&st, *r)))
            .collect();
        let hint_scope: Scope = sg
            .params
            .iter()
            .map(|v| (sg.src_names[v].clone(), *v))
            .collect();
        let hints = self.f.instrs[ix].hints.clone();
        self.solve_vars(&mut th, &sg.params, &eqs, &[], &hint_scope, &st)?;
        // from byte fields: a clause whose base is known and whose byte field is a
        // bare unknown variable takes the value of a held byte field at the same address
        for c in &sg.borrow {
            let CapKind::Bytes { base, u8s, .. } = &c.kind else {
                continue;
            };
            let Some(b) = base.subst_all(&th) else {
                continue;
            };
            if b.vars()
                .any(|v| sg.params.contains(&v) && !th.contains_key(&v))
            {
                continue;
            }
            for (k, e) in u8s {
                let Some(v) = e.as_var() else { continue };
                if th.contains_key(&v) || !sg.params.contains(&v) {
                    continue;
                }
                for hc in st.caps.clone() {
                    if let CapKind::Bytes {
                        base: hb, u8s: hf, ..
                    } = &hc.kind
                        && hc.guard == Formula::True
                        && let Some(d) = b.sub(hb).and_then(|d| d.as_const())
                        && let Some(have) = hf.get(&(d + k))
                    {
                        th.insert(v, have.clone());
                        break;
                    }
                }
            }
        }
        // from capabilities: a clause whose base is known and whose length is a bare
        // unknown variable takes the length of a held capability with that base
        for c in sg.entry_caps() {
            let CapKind::Bytes { base, len, .. } = &c.kind else {
                continue;
            };
            let Some(lv) = len.as_var() else { continue };
            if th.contains_key(&lv) || !sg.params.contains(&lv) {
                continue;
            }
            let Some(b) = base.subst_all(&th) else {
                continue;
            };
            if b.vars()
                .any(|v| sg.params.contains(&v) && !th.contains_key(&v))
            {
                continue;
            }
            for hc in st.caps.clone() {
                if let CapKind::Bytes {
                    base: hb, len: hl, ..
                } = &hc.kind
                    && self.prove_eq(&st, hb, &b, "capability base for instantiation")
                {
                    th.insert(lv, hl.clone());
                    break;
                }
            }
        }
        self.solve_vars(&mut th, &sg.params, &eqs, &hints, &hint_scope, &st)?;
        // 3. capability matching (fields may instantiate variables)
        let matched = self.match_caps(&mut st, sg, &mut th, &what)?;
        for v in &sg.params {
            if !th.contains_key(v) {
                let n = sg.src_names[v].clone();
                return self.err(
                    Rule::CallInst,
                    format!(
                        "{what}: cannot instantiate '{n}'; write '#: with {n} := …' before the call"
                    ),
                );
            }
        }
        if self.ck.record {
            for v in &sg.params {
                self.insts.push((
                    self.line,
                    what.clone(),
                    format!("{} := {}", self.ck.names.name(*v), self.show(&th[v])),
                ));
            }
        }
        // 2. arguments and constraints
        use crate::program::{CallSite, ContractGoal, check_register_contract};
        check_register_contract(
            &sg.ins,
            &sg.pre,
            &th,
            |r| Some(&st.regs[r.0 as usize]),
            |goal| match goal {
                ContractGoal::Register(have, want) => self.prove_eq64(&st, have, want, "argument"),
                ContractGoal::Condition(goal) => self.prove(&st, goal, "callee precondition"),
            },
        )
        .map_err(|failure| {
            failure.diagnostic(
                CallSite {
                    target: crate::target::Target::Riscv64,
                    names: &self.ck.names,
                    description: &what,
                    line: self.line,
                    syscall: sg.syscall,
                },
                || self.fail_detail(&st),
                ovf_,
            )
        })?;
        // the borrowed ranges' checks need θ complete: redo the range part now
        for m in &matched {
            self.check_match_range(&st, sg, m, &th, &what)?;
        }
        self.check_rw_disjoint(&st, sg, &matched, &th, &what)?;
        // 4. stack
        if st.extra.depth + sg.stack > me.stack {
            return self.err(
                Rule::CallStack,
                format!(
                    "{what}: frame {} + callee stack {} > stack {}",
                    st.extra.depth, sg.stack, me.stack
                ),
            );
        }
        let mut write_loans = BTreeMap::<u32, Vec<_>>::new();
        for m in matched.iter().filter(|m| !m.take) {
            if let CapKind::Bytes {
                base,
                len,
                mode: Mode::Rw,
                ..
            } = &sg.borrow[m.clause].kind
            {
                let (start, _, end) =
                    crate::transfer::instantiated_range(base, len, &th).ok_or_else(ovf_)?;
                write_loans.entry(m.cap_id).or_default().push((start, end));
            }
        }
        let mut fields_after_writes = BTreeMap::new();
        for cap in &st.caps {
            let CapKind::Bytes { base, fields, .. } = &cap.kind else {
                continue;
            };
            let Some(loans) = write_loans.get(&cap.id) else {
                continue;
            };
            let retained = crate::transfer::fields_unaffected(
                base,
                fields,
                loans.iter().map(|(start, end)| (start, end)),
                |goal| self.prove(&st, goal, "write loan misses field"),
            )
            .ok_or_else(ovf_)?;
            fields_after_writes.insert(cap.id, retained);
        }

        // 5. the state after the call
        let mut regs = st.regs;
        let (regs, th2) = crate::program::call_registers(
            self,
            sg,
            th,
            |ck, _, v| ck.fresh(&sg.src_names[&v]),
            |ck| {
                for r in Reg::all().skip(1) {
                    if !r.is_preserved() && (!sg.syscall || r == A0) {
                        regs[r.0 as usize] = Lin::var(ck.fresh(r.name()));
                    }
                }
                regs
            },
            |regs, r, value| regs[r.0 as usize] = value,
            ovf_,
        )?;
        st.regs = regs;
        // Apply field invalidation before installing the callee's postconditions.
        crate::program::remove_taken(
            &mut st.caps,
            matched.iter().filter(|m| m.take).map(|m| m.cap_id),
        );
        crate::program::restore_borrowed_fields(&mut st.caps, sg, &th2, fields_after_writes)
            .ok_or_else(ovf_)?;
        for cap in crate::program::given_capabilities(sg, &th2) {
            let cap = cap.ok_or_else(ovf_)?;
            let c = self.new_cap(cap.guard, cap.kind);
            st.caps.push(c);
        }
        for p in &sg.post {
            let f = p.map_lin(&mut |x| x.subst_all(&th2)).ok_or_else(ovf_)?;
            self.add_fact(&mut st, f);
        }
        Ok(st)
    }

    /// Step 3 of the call rule: assigns a held capability to each `borrow`/`take` clause.
    fn match_caps(
        &mut self,
        st: &mut State,
        sg: &Sig,
        th: &mut BTreeMap<Var, Lin>,
        what: &str,
    ) -> F<Vec<Match>> {
        let mut out: Vec<Match> = Vec::new();
        for (index, clause) in sg.entry_caps().enumerate() {
            let take = index >= sg.borrow.len();
            let ci = if take { index - sg.borrow.len() } else { index };
            if clause.guard != Formula::True {
                return self.err(
                    Rule::CallCap,
                    format!("{what}: guarded borrow/take clauses are not supported"),
                );
            }
            let exclusive_used = |out: &Vec<Match>, id: u32| {
                out.iter().any(|m| m.cap_id == id && (m.take || m.token))
            };
            let mut found = None;
            match &clause.kind {
                CapKind::Token(t) => {
                    for c in &st.caps {
                        if matches!(&c.kind, CapKind::Token(u) if u == t)
                            && c.guard == Formula::True
                            && !out.iter().any(|m| m.cap_id == c.id)
                        {
                            found = Some(Match {
                                clause: ci,
                                take,
                                token: true,
                                cap_id: c.id,
                            });
                            break;
                        }
                    }
                    if found.is_none() {
                        return self.err(Rule::CallCap, format!("{what}: no token {t} held"));
                    }
                }
                CapKind::Bytes {
                    base,
                    len,
                    mode,
                    heap,
                    fields,
                    u8s,
                    i32s,
                } => {
                    if !i32s.is_empty() {
                        return self.err(
                            Rule::CallCap,
                            format!("{what}: 'i32' fields in a callee's clause are not supported"),
                        );
                    }
                    let Some(b) = base.subst_all(th) else {
                        return Err(ovf(self.line).into());
                    };
                    let Some(n) = len.subst_all(th) else {
                        return Err(ovf(self.line).into());
                    };
                    let known = !b
                        .vars()
                        .chain(n.vars())
                        .any(|v| sg.params.contains(&v) && !th.contains_key(&v));
                    if !known {
                        let base_known = !b
                            .vars()
                            .any(|v| sg.params.contains(&v) && !th.contains_key(&v));
                        if base_known {
                            let msg = format!(
                                "{what}: no held capability starts at {} (needed for the clause's length){}",
                                self.show(&b),
                                self.fail_detail(st)
                            );
                            return self.err(Rule::CallCap, msg);
                        }
                        let msg = format!(
                            "{what}: cannot instantiate the range {} |-> bytes[{}] of a clause; write '#: with …'",
                            self.show(base),
                            self.show(len)
                        );
                        return self.err(Rule::CallInst, msg);
                    }
                    for i in 0..st.caps.len() {
                        let c = st.caps[i].clone();
                        let CapKind::Bytes {
                            base: hb,
                            len: hl,
                            mode: hm,
                            heap: hh,
                            fields: hf,
                            u8s: hu8,
                            ..
                        } = &c.kind
                        else {
                            continue;
                        };
                        if exclusive_used(&out, c.id) {
                            continue;
                        }
                        if take && out.iter().any(|m| m.cap_id == c.id) {
                            continue;
                        }
                        if !hm.permits(*mode) {
                            continue;
                        }
                        if (take || *heap) && (hm != mode || hh != heap) {
                            continue;
                        }
                        let fits = if take || *heap {
                            self.prove_eq(st, hb, &b, "take: same base")
                                && self.prove_eq(st, hl, &n, "take: same length")
                        } else {
                            let end = b.add(&n).ok_or_else(|| ovf(self.line))?;
                            let held_end = hb.add(hl).ok_or_else(|| ovf(self.line))?;
                            let g =
                                crate::transfer::loan_bounds(&b, &n, &end, hb, &held_end, false)
                                    .ok_or_else(|| ovf(self.line))?;
                            self.prove(st, &g, "lent range inside capability")
                        };
                        if !fits {
                            continue;
                        }
                        if c.guard != Formula::True {
                            if !self.prove(st, &c.guard, "capability guard") {
                                continue;
                            }
                            st.caps[i].guard = Formula::True;
                        }
                        // fields: the matched capability has them at the same address
                        let d = b.sub(hb).ok_or_else(|| ovf(self.line))?;
                        let mut ok = true;
                        if !fields.is_empty() {
                            let Some(d) = d.as_const() else {
                                continue;
                            };
                            for (k, e) in fields {
                                let Some(have) = hf.get(&(d + k)).cloned() else {
                                    ok = false;
                                    break;
                                };
                                // instantiate a bare field variable
                                if let Some(v) = e.as_var()
                                    && sg.params.contains(&v)
                                    && !th.contains_key(&v)
                                {
                                    th.insert(v, have.clone());
                                }
                            }
                        }
                        // byte fields likewise
                        if ok && !u8s.is_empty() {
                            let Some(d) = d.as_const() else {
                                continue;
                            };
                            for (k, e) in u8s {
                                let Some(have) = hu8.get(&(d + k)).cloned() else {
                                    ok = false;
                                    break;
                                };
                                if let Some(v) = e.as_var()
                                    && sg.params.contains(&v)
                                    && !th.contains_key(&v)
                                {
                                    th.insert(v, have.clone());
                                }
                            }
                        }
                        if !ok {
                            continue;
                        }
                        found = Some(Match {
                            clause: ci,
                            take,
                            token: false,
                            cap_id: c.id,
                        });
                        break;
                    }
                    if found.is_none() {
                        let msg = format!(
                            "{what}: no held capability matches the {} clause {} |-> bytes[{}] {}{}",
                            if take { "take" } else { "borrow" },
                            self.show(&b),
                            self.show(&n),
                            if *mode == Mode::Rw { "rw" } else { "ro" },
                            self.fail_detail(st)
                        );
                        return self.err(Rule::CallCap, msg);
                    }
                }
            }
            out.push(found.unwrap());
        }
        Ok(out)
    }

    /// The parts of matching that need θ complete: length ≥ 0 and field values.
    fn check_match_range(
        &mut self,
        st: &State,
        sg: &Sig,
        m: &Match,
        th: &BTreeMap<Var, Lin>,
        what: &str,
    ) -> F<()> {
        let clause = if m.take {
            &sg.take[m.clause]
        } else {
            &sg.borrow[m.clause]
        };
        let CapKind::Bytes {
            base,
            len,
            fields,
            u8s,
            i32s,
            ..
        } = &clause.kind
        else {
            return Ok(());
        };
        if !i32s.is_empty() {
            return self.err(
                Rule::CallCap,
                format!("{what}: 'i32' fields in a callee's clause are not supported"),
            );
        }
        let line_ = self.line;
        let ovf_ = move || ovf(line_);
        let n = len.subst_all(th).ok_or_else(ovf_)?;
        if !self.prove(st, &Formula::Ge(n.clone()), "lent length ≥ 0") {
            return self.err(
                Rule::CallCap,
                format!(
                    "{what}: the lent length {} is not provably ≥ 0",
                    self.show(&n)
                ),
            );
        }
        // every field the clause names, on entry and on exit, lies inside the lent range
        // (D2's k + 8 ≤ n for the callee's capability; Lemma 8)
        let mut offs: BTreeSet<(i128, i128)> = fields.keys().map(|&k| (k, 8)).collect();
        offs.extend(clause.exit_fields().keys().map(|&k| (k, 8)));
        offs.extend(u8s.keys().map(|&k| (k, 1)));
        for (k, w) in offs {
            let g = Formula::le(&Lin::konst(k + w), &n).ok_or_else(ovf_)?;
            if !self.prove(st, &g, "field inside the lent range") {
                return self.err(
                    Rule::CallCap,
                    format!(
                        "{what}: field {k} does not provably lie inside the lent length {}",
                        self.show(&n)
                    ),
                );
            }
        }
        if fields.is_empty() && u8s.is_empty() {
            return Ok(());
        }
        let b = base.subst_all(th).ok_or_else(ovf_)?;
        let c = st.caps.iter().find(|c| c.id == m.cap_id).cloned().unwrap();
        let CapKind::Bytes {
            base: hb,
            fields: hf,
            u8s: hu8,
            ..
        } = &c.kind
        else {
            return Ok(());
        };
        let d = b.sub(hb).ok_or_else(ovf_)?.as_const().unwrap_or(0);
        // A byte field is an exact integer: the values are equal, not only mod 2^64.
        for (k, e) in u8s {
            let want = e.subst_all(th).ok_or_else(ovf_)?;
            let Some(have) = hu8.get(&(d + k)).cloned() else {
                return self.err(
                    Rule::CallCap,
                    format!("{what}: no u8 field at {k} of the lent capability"),
                );
            };
            if !self.prove_eq(st, &have, &want, "u8 field of a lent capability") {
                return self.err(
                    Rule::CallCap,
                    format!(
                        "{what}: u8 field {k} is {} but the signature needs {}",
                        self.show(&have),
                        self.show(&want)
                    ),
                );
            }
        }
        for (k, e) in fields {
            let want = e.subst_all(th).ok_or_else(ovf_)?;
            let have = hf.get(&(d + k)).cloned().unwrap_or_default();
            if !self.prove_eq64(st, &have, &want, "field of a lent capability") {
                return self.err(
                    Rule::CallCap,
                    format!(
                        "{what}: field {k} is {} but the signature needs {}",
                        self.show(&have),
                        self.show(&want)
                    ),
                );
            }
        }
        Ok(())
    }

    /// A `rw` loan does not overlap any other loan of the same call from the same
    /// capability (loans from different capabilities are disjoint).
    fn check_rw_disjoint(
        &mut self,
        st: &State,
        sg: &Sig,
        ms: &[Match],
        th: &BTreeMap<Var, Lin>,
        what: &str,
    ) -> F<()> {
        let line_ = self.line;
        let ovf_ = move || ovf(line_);
        let range = |m: &Match| -> Option<(Lin, Lin, Mode)> {
            let c = if m.take {
                &sg.take[m.clause]
            } else {
                &sg.borrow[m.clause]
            };
            match &c.kind {
                CapKind::Bytes {
                    base, len, mode, ..
                } => Some((base.subst_all(th)?, len.subst_all(th)?, *mode)),
                CapKind::Token(_) => None,
            }
        };
        for (first, second) in crate::transfer::same_origin_pairs(ms, false, |m| m.cap_id) {
            if first.token || second.token || first.take || second.take {
                return self.err(
                    Rule::CallCap,
                    format!(
                        "{what}: one capability matched to two clauses, one of them take or a token"
                    ),
                );
            }
            let (Some((b1, n1, m1)), Some((b2, n2, m2))) = (range(first), range(second)) else {
                return Err(ovf(self.line).into());
            };
            if !crate::transfer::prove_loan_separation((&b1, &n1, m1), (&b2, &n2, m2), |goal| {
                self.prove(st, goal, "rw loans disjoint")
            })
            .ok_or_else(ovf_)?
            {
                let msg = format!(
                    "{what}: a rw loan overlaps another loan from the same capability{}",
                    self.fail_detail(st)
                );
                return self.err(Rule::CallCap, msg);
            }
        }
        Ok(())
    }

    // ------------------------------------------------------------------ return

    /// The return rule (note, 戻り; the proof's Lemma 10). `tail`: the callee whose
    /// post-state `st` is (its `ra` is not ours to check again).
    fn ret(&mut self, st: &State, tail: Option<&Sig>, ix: usize) -> F<()> {
        let me = self.me;
        let line_ = self.line;
        let ovf_ = move || ovf(line_);
        if st.extra.depth != 0 {
            return self.err(
                Rule::StackShape,
                "return with the frame still allocated (S3)",
            );
        }
        if tail.is_none() {
            let x_ra = Lin::var(self.x_ra);
            let ra = self.reg(st, RA);
            if !self.prove_eq64(st, &ra, &x_ra, "ra preserved") {
                return self.err(
                    Rule::RetPreserved,
                    format!(
                        "ra is {}, not the entry ra{}",
                        self.show(&ra),
                        self.fail_detail(st)
                    ),
                );
            }
        }
        let s0 = Lin::var(self.sigma0);
        if !self.prove_eq64(st, &self.reg(st, SP), &s0, "sp preserved") {
            return self.err(Rule::RetPreserved, "sp is not the entry sp");
        }
        if let Some((r, value)) = crate::program::changed_preserved(
            self.entry_preserved.clone(),
            |r| Some(&st.regs[r.0 as usize]),
            |have, want| self.prove_eq64(st, have, want, "callee-saved preserved"),
        ) {
            let have = value.expect("RV64 register bindings are dense");
            return self.err(
                Rule::RetPreserved,
                format!("{r} is {}, not its entry value", self.show(have)),
            );
        }
        // existential results
        let mut th: BTreeMap<Var, Lin> = me.params.iter().map(|v| (*v, Lin::var(*v))).collect();
        let mut eqs: Vec<(Lin, Lin)> = me
            .outs
            .iter()
            .map(|(r, e)| (e.clone(), self.reg(st, *r)))
            .collect();
        for (id, clause) in self.borrow_ids.iter().zip(&me.borrow) {
            if let Some(CapKind::Bytes { fields, .. }) = st
                .caps
                .iter()
                .find(|cap| cap.id == *id)
                .map(|cap| &cap.kind)
            {
                eqs.extend(
                    clause
                        .exit_fields()
                        .into_iter()
                        .filter_map(|(offset, expected)| {
                            fields.get(&offset).map(|actual| (expected, actual.clone()))
                        }),
                );
            }
        }
        let hint_scope: Scope = me
            .out_vars
            .iter()
            .map(|v| (me.src_names[v].clone(), *v))
            .collect();
        let hints = self.f.instrs[ix].hints.clone();
        self.solve_vars(&mut th, &me.out_vars, &eqs, &hints, &hint_scope, st)?;
        // from given capabilities: an unknown bare base/length takes a held one's
        for g in &me.give {
            let CapKind::Bytes { base, len, .. } = &g.kind else {
                continue;
            };
            for c in &st.caps {
                let CapKind::Bytes {
                    base: hb, len: hl, ..
                } = &c.kind
                else {
                    continue;
                };
                let Some(b) = base.subst_all(&th) else {
                    continue;
                };
                if let Some(v) = b
                    .as_var()
                    .filter(|v| me.out_vars.contains(v) && !th.contains_key(v))
                {
                    th.insert(v, hb.clone());
                }
                if let Some(v) = len
                    .as_var()
                    .filter(|v| me.out_vars.contains(v) && !th.contains_key(v))
                    && base.subst_all(&th).as_ref() == Some(hb)
                {
                    th.insert(v, hl.clone());
                }
            }
        }
        for v in &me.out_vars {
            if !th.contains_key(v) {
                let n = me.src_names[v].clone();
                return self.err(Rule::RetOut, format!("cannot instantiate the result variable '{n}'; write '#: with {n} := …' before the return"));
            }
        }
        use crate::program::{ContractFailure, ContractGoal, check_register_contract};
        if let Err(failure) = check_register_contract(
            &me.outs,
            &me.post,
            &th,
            |r| Some(&st.regs[r.0 as usize]),
            |goal| match goal {
                ContractGoal::Register(have, want) => {
                    self.prove_eq64(st, have, want, "result register")
                }
                ContractGoal::Condition(goal) => self.prove(st, goal, "postcondition"),
            },
        ) {
            let message = match failure {
                ContractFailure::Register(BindingMismatch::Overflow)
                | ContractFailure::Condition(None) => {
                    return Err(ovf_().into());
                }
                ContractFailure::Register(BindingMismatch::Value {
                    key,
                    actual,
                    expected,
                }) => {
                    let have = actual.expect("RV64 register bindings are dense");
                    format!(
                        "{key} is {} but 'out' needs {}{}",
                        self.show(have),
                        self.show(&expected),
                        self.fail_detail(st)
                    )
                }
                ContractFailure::Condition(Some(goal)) => format!(
                    "the exit constraint {} does not follow{}",
                    self.showf(&goal),
                    self.fail_detail(st),
                ),
            };
            return self.err(Rule::RetOut, message);
        }
        // borrowed capabilities come back, by identity, with their exit fields
        let mut used: BTreeSet<u32> = BTreeSet::new();
        for (ci, id) in self.borrow_ids.clone().into_iter().enumerate() {
            let clause = &me.borrow[ci];
            let Some(c) = st.caps.iter().find(|c| c.id == id).cloned() else {
                return self.err(Rule::RetBorrow, format!("the borrowed capability of clause {} is not held at the return (it was consumed){}", ci + 1, self.fail_detail(st)));
            };
            if c.guard != Formula::True && c.guard != clause.guard {
                return self.err(
                    Rule::RetBorrow,
                    format!(
                        "borrow clause {}: the capability is only conditionally held",
                        ci + 1
                    ),
                );
            }
            if let CapKind::Bytes { fields, .. } = &c.kind {
                match check_bindings(fields, &clause.exit_fields(), &th, |have, want| {
                    self.prove_eq64(st, have, want, "exit field")
                }) {
                    Ok(()) => {}
                    Err(BindingMismatch::Overflow) => return Err(ovf_().into()),
                    Err(BindingMismatch::Value { key, expected, .. }) => {
                        return self.err(
                            Rule::RetBorrow,
                            format!(
                                "borrow clause {}: field {key} is not int({}) at the return",
                                ci + 1,
                                self.show(&expected),
                            ),
                        );
                    }
                }
            }
            used.insert(id);
        }
        // given capabilities: one held capability each, one-to-one
        let gives = match tail {
            None => me.give.clone(),
            Some(_) => me.give.clone(),
        };
        for (gi, g) in gives.iter().enumerate() {
            let guard = g
                .guard
                .map_lin(&mut |x| x.subst_all(&th))
                .ok_or_else(ovf_)?;
            if guard != Formula::True
                && self.prove(st, &Formula::negate(guard.clone()), "give guard false")
            {
                continue;
            }
            let kind = g.kind.subst(&th).ok_or_else(ovf_)?;
            let mut found = None;
            for c in st.caps.clone() {
                if used.contains(&c.id) {
                    continue;
                }
                let ok = match (&kind, &c.kind) {
                    (CapKind::Token(a), CapKind::Token(b)) => a == b,
                    (
                        CapKind::Bytes {
                            base,
                            len,
                            mode,
                            heap,
                            fields,
                            u8s,
                            i32s,
                        },
                        CapKind::Bytes {
                            base: hb,
                            len: hl,
                            mode: hm,
                            heap: hh,
                            fields: hf,
                            ..
                        },
                    ) => {
                        // A given capability is writable, so it has no byte fields.
                        u8s.is_empty()
                            && i32s.is_empty()
                            && mode == hm
                            && heap == hh
                            && self.prove_eq(st, base, hb, "give: same base")
                            && self.prove_eq(st, len, hl, "give: same length")
                            && fields
                                .iter()
                                .all(|(k, e)| hf.get(k).is_some_and(|h| h == e))
                    }
                    _ => false,
                };
                if !ok {
                    continue;
                }
                if c.guard != Formula::True {
                    let imp = Formula::or(vec![Formula::negate(guard.clone()), c.guard.clone()]);
                    if !self.prove(st, &imp, "give: guard") {
                        continue;
                    }
                }
                found = Some(c.id);
                break;
            }
            match found {
                Some(id) => {
                    used.insert(id);
                }
                None => {
                    return self.err(
                        Rule::RetGive,
                        format!(
                            "give clause {}: no held capability matches it{}",
                            gi + 1,
                            self.fail_detail(st)
                        ),
                    );
                }
            }
        }
        Ok(())
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum BitOp {
    And,
    Or,
    Xor,
}

struct Match {
    clause: usize,
    take: bool,
    token: bool,
    cap_id: u32,
}

fn signed64(c: i128) -> i128 {
    let u = c.rem_euclid(TWO64);
    if u >= TWO64 / 2 { u - TWO64 } else { u }
}

/// (rd, rs1, rs2) of a computational instruction, for constant folding.
fn comp_operands(i: &Instr) -> Option<(Reg, Reg, Reg)> {
    Some(match i {
        Instr::IOp { rd, rs1, .. }
        | Instr::Addiw { rd, rs1, .. }
        | Instr::Shift { rd, rs1, .. }
        | Instr::ShiftW { rd, rs1, .. }
        | Instr::UOp { rd, rs1, .. } => (*rd, *rs1, ZERO),
        Instr::ROp { rd, rs1, rs2, .. } | Instr::RWOp { rd, rs1, rs2, .. } => (*rd, *rs1, *rs2),
        _ => return None,
    })
}
