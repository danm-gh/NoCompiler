//! Thumb-2 (ARMv7E-M) assembly analysis and annotation candidate emission.
//!
//! All emitted annotations are untrusted hints validated by `nocompiler safe check --target thumb`
//! (and with `--prove`, by the Lean `Armv7em` kernel checker).
use crate::{
    abi::{Arg, Layout},
    arch::Cfg,
    contract_ir::{Access, Expr, Input, Summary},
    flow::State as EntryState,
    heap,
    loops::Slice,
    memory::{Region, Regions, Requirements},
    target::Target,
};
use nocompiler_typed::{
    isa::Reg,
    lin::{Lin, Names, Var},
    thumb::parse::{AddrMode, Cond, Func, Instr, ShiftKind},
};
use serde_json::json;
use std::collections::{BTreeMap, BTreeSet, VecDeque};

const SP_NUM: u8 = 13;
const LR_NUM: u8 = 14;

fn is_preserved(reg: u8) -> bool {
    (4..=11).contains(&reg) || reg == SP_NUM
}

fn reg_name(reg: u8) -> &'static str {
    Target::Thumb.reg_name(Reg(reg))
}

/// Direct calls `(callee_symbol, is_tail_call)` in a Thumb-2 function.
pub fn calls(func: &Func) -> Vec<(&str, bool)> {
    func.instrs
        .iter()
        .filter_map(|p| match &p.instr {
            Instr::Bl { target } => Some((target.as_str(), false)),
            Instr::B { target } if !func.labels.contains_key(target) => {
                Some((target.as_str(), true))
            }
            _ => None,
        })
        .collect()
}

/// Indirect branches/calls (`bx rN` with `rN != lr`) for call-scope diagnostics.
pub fn indirect_calls(func: &Func) -> Vec<(usize, &'static str, i64)> {
    func.instrs
        .iter()
        .filter_map(|p| match p.instr {
            Instr::Bx { rm, .. } if rm != LR_NUM => Some((p.line, reg_name(rm), 0)),
            _ => None,
        })
        .collect()
}

fn successors(func: &Func, index: usize) -> Vec<usize> {
    let n = func.instrs.len();
    let next = (index + 1 < n).then_some(index + 1);
    let label = |name: &str| func.labels.get(name).copied().filter(|&t| t < n);
    match &func.instrs[index].instr {
        Instr::Bx { cond: None, .. } | Instr::Pop { pop_pc: true, .. } => vec![],
        Instr::Bx { cond: Some(_), .. } => next.into_iter().collect(),
        Instr::B { target } => label(target).into_iter().collect(),
        Instr::BCond { target, .. } | Instr::Cbz { target, .. } => {
            let mut out = Vec::new();
            if let Some(t) = label(target) {
                out.push(t);
            }
            if let Some(f) = next
                && !out.contains(&f)
            {
                out.push(f);
            }
            out
        }
        _ => next.into_iter().collect(),
    }
}

fn build_cfg(func: &Func) -> Cfg {
    let n = func.instrs.len();
    let succ: Vec<Vec<usize>> = (0..n).map(|i| successors(func, i)).collect();
    Cfg::new(n, succ)
}

fn addr_sp_delta(mode: &AddrMode) -> i128 {
    match *mode {
        AddrMode::PreIndex { rn: SP_NUM, imm } | AddrMode::PostIndex { rn: SP_NUM, imm } => {
            i128::from(imm)
        }
        _ => 0,
    }
}

fn instr_sp_delta(instr: &Instr) -> Option<i128> {
    match instr {
        Instr::SubImm {
            rd: SP_NUM,
            rn: SP_NUM,
            imm,
            ..
        } => Some(-i128::from(*imm)),
        Instr::AddImm {
            rd: SP_NUM,
            rn: SP_NUM,
            imm,
            ..
        } => Some(i128::from(*imm)),
        Instr::Push { regs } => Some(-4 * i128::try_from(regs.len()).ok()?),
        Instr::Pop { regs, pop_pc } => {
            let count = regs.len() + usize::from(*pop_pc);
            Some(4 * i128::try_from(count).ok()?)
        }
        Instr::Load { mode, .. }
        | Instr::Store { mode, .. }
        | Instr::Ldrd { mode, .. }
        | Instr::Strd { mode, .. } => Some(addr_sp_delta(mode)),
        Instr::MovImm { rd: SP_NUM, .. }
        | Instr::MovReg { rd: SP_NUM, .. }
        | Instr::Movw { rd: SP_NUM, .. }
        | Instr::Movt { rd: SP_NUM, .. }
        | Instr::AddImm { rd: SP_NUM, .. }
        | Instr::SubImm { rd: SP_NUM, .. }
        | Instr::AddReg { rd: SP_NUM, .. }
        | Instr::SubReg { rd: SP_NUM, .. }
        | Instr::RsbImm { rd: SP_NUM, .. }
        | Instr::PureOp { rd: SP_NUM, .. } => None,
        _ => Some(0),
    }
}

/// Maximum stack allocation depth of one Thumb-2 function (in bytes, 8-byte aligned).
fn local_stack_size(func: &Func) -> i128 {
    let n = func.instrs.len();
    if n == 0 {
        return 0;
    }
    let cfg = build_cfg(func);
    let mut depths: Vec<Option<i128>> = vec![None; n];
    depths[0] = Some(0);
    let mut queue = VecDeque::from([0usize]);
    let mut max_depth = 0i128;
    while let Some(i) = queue.pop_front() {
        let Some(cur) = depths[i] else { continue };
        let Some(delta) = instr_sp_delta(&func.instrs[i].instr) else {
            continue;
        };
        let next_depth = cur - delta;
        if next_depth > max_depth {
            max_depth = next_depth;
        }
        for &s in &cfg.successors[i] {
            if depths[s].is_none() {
                depths[s] = Some(next_depth);
                queue.push_back(s);
            }
        }
    }
    if max_depth <= 0 {
        0
    } else {
        (max_depth + 7) / 8 * 8
    }
}

/// Compute `stack N` clauses for Thumb-2 functions, propagating callee budgets.
pub fn stack(funcs: &[Func], mut budgets: BTreeMap<String, i128>) -> BTreeMap<String, String> {
    let local: BTreeMap<String, i128> = funcs
        .iter()
        .map(|f| (f.name.clone(), local_stack_size(f)))
        .collect();
    loop {
        let ready: Vec<_> = funcs
            .iter()
            .filter(|f| {
                !budgets.contains_key(&f.name)
                    && calls(f).iter().all(|(c, _)| budgets.contains_key(*c))
            })
            .map(|f| {
                let size = local[&f.name];
                let total = calls(f)
                    .into_iter()
                    .filter_map(|(c, tail)| budgets[c].checked_add(if tail { 0 } else { size }))
                    .fold(size, i128::max);
                (f.name.clone(), total)
            })
            .collect();
        if ready.is_empty() {
            break;
        }
        budgets.extend(ready);
    }
    local
        .into_iter()
        .map(|(name, size)| {
            let total = budgets.get(&name).copied().unwrap_or(size);
            (name, format!("stack {total}"))
        })
        .collect()
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct Flags {
    sub: bool,
    a: Lin,
    b: Lin,
}

#[derive(Clone, Default, PartialEq, Eq)]
struct ThumbState {
    regs: BTreeMap<u8, Lin>,
    flags: Option<Flags>,
}

impl ThumbState {
    fn reg(&self, r: u8) -> Option<Lin> {
        self.regs.get(&r).cloned()
    }

    fn set(&mut self, r: u8, value: Option<Lin>) {
        if let Some(val) = value {
            self.regs.insert(r, val);
        } else {
            self.regs.remove(&r);
        }
    }

    fn apply_writeback(&mut self, mode: &AddrMode) {
        if let AddrMode::PreIndex { rn, imm } | AddrMode::PostIndex { rn, imm } = *mode {
            let next = self.reg(rn).and_then(|v| v.add_const(i128::from(imm)));
            self.set(rn, next);
        }
    }

    fn effective_address(&self, mode: &AddrMode) -> Option<Lin> {
        match *mode {
            AddrMode::Offset { rn, imm } | AddrMode::PreIndex { rn, imm } => {
                self.reg(rn)?.add_const(i128::from(imm))
            }
            AddrMode::PostIndex { rn, .. } => self.reg(rn),
            AddrMode::RegOffset { rn, rm, shift } if shift < 32 => {
                let b = self.reg(rn)?;
                let idx = self.reg(rm)?.scale(1i128 << shift)?;
                b.add(&idx)
            }
            AddrMode::RegOffset { .. } => None,
        }
    }

    fn after_call(&mut self) {
        self.regs.retain(|&r, _| is_preserved(r));
        self.flags = None;
    }

    fn step(&mut self, instr: &Instr) {
        match instr {
            Instr::MovImm { rd, imm, set_flags } => {
                let v = Lin::konst(i128::from(*imm));
                if *set_flags {
                    self.flags = Some(Flags {
                        sub: true,
                        a: v.clone(),
                        b: Lin::default(),
                    });
                }
                self.set(*rd, Some(v));
            }
            Instr::MovReg { rd, rm, set_flags } => {
                let v = self.reg(*rm);
                if *set_flags {
                    self.flags = v.as_ref().map(|a| Flags {
                        sub: true,
                        a: a.clone(),
                        b: Lin::default(),
                    });
                }
                self.set(*rd, v);
            }
            Instr::Movw { rd, imm } => {
                self.set(*rd, Some(Lin::konst(i128::from(*imm))));
            }
            Instr::Movt { rd, .. } => {
                self.set(*rd, None);
            }
            Instr::AddImm {
                rd,
                rn,
                imm,
                set_flags,
            } => {
                let out = self.reg(*rn).and_then(|v| v.add_const(i128::from(*imm)));
                if *set_flags {
                    self.flags = out.as_ref().map(|a| Flags {
                        sub: true,
                        a: a.clone(),
                        b: Lin::default(),
                    });
                }
                self.set(*rd, out);
            }
            Instr::SubImm {
                rd,
                rn,
                imm,
                set_flags,
            } => {
                let lhs = self.reg(*rn);
                let out = lhs.as_ref().and_then(|v| v.add_const(-i128::from(*imm)));
                if *set_flags {
                    self.flags = lhs.map(|a| Flags {
                        sub: true,
                        a,
                        b: Lin::konst(i128::from(*imm)),
                    });
                }
                self.set(*rd, out);
            }
            Instr::AddReg {
                rd,
                rn,
                rm,
                shift,
                set_flags,
            } => {
                let rhs = match shift {
                    None => self.reg(*rm),
                    Some((ShiftKind::Lsl, sh)) if *sh < 32 => {
                        self.reg(*rm).and_then(|v| v.scale(1i128 << *sh))
                    }
                    _ => None,
                };
                let out = self.reg(*rn).zip(rhs).and_then(|(a, b)| a.add(&b));
                if *set_flags {
                    self.flags = None;
                }
                self.set(*rd, out);
            }
            Instr::SubReg {
                rd,
                rn,
                rm,
                shift,
                set_flags,
            } => {
                let lhs = self.reg(*rn);
                let rhs = match shift {
                    None => self.reg(*rm),
                    Some((ShiftKind::Lsl, sh)) if *sh < 32 => {
                        self.reg(*rm).and_then(|v| v.scale(1i128 << *sh))
                    }
                    _ => None,
                };
                let out = lhs.as_ref().zip(rhs.as_ref()).and_then(|(a, b)| a.sub(b));
                if *set_flags {
                    self.flags = lhs.zip(rhs).map(|(a, b)| Flags { sub: true, a, b });
                }
                self.set(*rd, out);
            }
            Instr::RsbImm {
                rd,
                rn,
                imm,
                set_flags,
            } => {
                let out = self
                    .reg(*rn)
                    .and_then(|v| Lin::konst(i128::from(*imm)).sub(&v));
                if *set_flags {
                    self.flags = None;
                }
                self.set(*rd, out);
            }
            Instr::CmpImm { rn, imm } => {
                self.flags = self.reg(*rn).map(|a| Flags {
                    sub: true,
                    a,
                    b: Lin::konst(i128::from(*imm)),
                });
            }
            Instr::CmpReg { rn, rm } => {
                self.flags =
                    self.reg(*rn)
                        .zip(self.reg(*rm))
                        .map(|(a, b)| Flags { sub: true, a, b });
            }
            Instr::CmnImm { .. } | Instr::CmnReg { .. } | Instr::TestFlags => {
                self.flags = None;
            }
            Instr::PureOp {
                rd,
                set_flags,
                lsl_imm,
                ..
            } => {
                let out =
                    lsl_imm.and_then(|(rn, sh)| self.reg(rn).and_then(|v| v.scale(1i128 << sh)));
                if *set_flags {
                    self.flags = None;
                }
                self.set(*rd, out);
            }
            Instr::Load { rt, mode, .. } => {
                self.apply_writeback(mode);
                self.set(*rt, None);
            }
            Instr::Store { mode, .. } | Instr::Strd { mode, .. } => {
                self.apply_writeback(mode);
            }
            Instr::Ldrd { rt, rt2, mode } => {
                self.apply_writeback(mode);
                self.set(*rt, None);
                self.set(*rt2, None);
            }
            Instr::Push { regs } => {
                let delta = -4 * i128::from(regs.len() as u64);
                let next = self.reg(SP_NUM).and_then(|v| v.add_const(delta));
                self.set(SP_NUM, next);
            }
            Instr::Pop { regs, pop_pc } => {
                let count = regs.len() + usize::from(*pop_pc);
                let delta = 4 * i128::from(count as u64);
                let next = self.reg(SP_NUM).and_then(|v| v.add_const(delta));
                self.set(SP_NUM, next);
                for &r in regs {
                    self.set(r, None);
                }
            }
            Instr::Bl { .. } => self.after_call(),
            Instr::Nop
            | Instr::B { .. }
            | Instr::BCond { .. }
            | Instr::Cbz { .. }
            | Instr::Bx { .. }
            | Instr::It { .. } => {}
        }
    }

    fn join(&self, other: &Self) -> Self {
        let regs = self
            .regs
            .iter()
            .filter(|&(&r, v)| other.regs.get(&r) == Some(v))
            .map(|(&r, v)| (r, v.clone()))
            .collect();
        let flags = if self.flags == other.flags {
            self.flags.clone()
        } else {
            None
        };
        Self { regs, flags }
    }
}

fn mem_access(instr: &Instr) -> Option<(&AddrMode, i128, i128, bool)> {
    // Lean's Armv7em lowering (`Lower.Memory`) checks natural alignment (`size.bytes`) on
    // single loads/stores and 4-byte alignment on `ldrd`/`strd`.
    match instr {
        Instr::Load {
            width, align, mode, ..
        } => Some((
            mode,
            i128::from(*width),
            i128::from(*align).max(i128::from(*width)),
            false,
        )),
        Instr::Store {
            width, align, mode, ..
        } => Some((
            mode,
            i128::from(*width),
            i128::from(*align).max(i128::from(*width)),
            true,
        )),
        Instr::Ldrd { mode, .. } => Some((mode, 8, 4, false)),
        Instr::Strd { mode, .. } => Some((mode, 8, 4, true)),
        _ => None,
    }
}

fn analyze_forward(func: &Func, start: ThumbState) -> Vec<Option<ThumbState>> {
    let n = func.instrs.len();
    if n == 0 {
        return vec![];
    }
    let cfg = build_cfg(func);
    let mut states: Vec<Option<ThumbState>> = vec![None; n];
    states[0] = Some(start);
    let mut queue = VecDeque::from([0usize]);
    let mut queued = vec![false; n];
    queued[0] = true;
    while let Some(i) = queue.pop_front() {
        queued[i] = false;
        let Some(mut post) = states[i].clone() else {
            continue;
        };
        post.step(&func.instrs[i].instr);
        for &s in &cfg.successors[i] {
            let changed = match &mut states[s] {
                None => {
                    states[s] = Some(post.clone());
                    true
                }
                Some(existing) => {
                    let joined = existing.join(&post);
                    if joined != *existing {
                        *existing = joined;
                        true
                    } else {
                        false
                    }
                }
            };
            if changed && !queued[s] {
                queue.push_back(s);
                queued[s] = true;
            }
        }
    }
    states
}

/// Infer fixed-offset raw-pointer regions from Thumb-2 loads/stores.
pub fn requirements(
    funcs: &[Func],
    pointers: &BTreeMap<String, BTreeMap<Reg, Var>>,
) -> Requirements {
    let mut pending: BTreeMap<_, _> = funcs
        .iter()
        .filter(|f| pointers.get(&f.name).is_some_and(|p| !p.is_empty()))
        .map(|f| (f.name.clone(), f))
        .collect();
    let mut all = Requirements::new();
    loop {
        let ready: Vec<_> = pending
            .values()
            .copied()
            .filter(|f| calls(f).iter().all(|(c, _)| !pending.contains_key(*c)))
            .collect();
        if ready.is_empty() {
            break;
        }
        for f in ready {
            let vars = &pointers[&f.name];
            let mut start = ThumbState::default();
            for (&reg, &var) in vars {
                start.regs.insert(reg.0, Lin::var(var));
            }
            let states = analyze_forward(f, start);
            let mut regions = Regions::new();
            let mut record = |addr: Lin, bytes: i128, align: i128, write: bool| {
                let Some((&var, &1)) = addr.terms.first_key_value() else {
                    return;
                };
                if addr.terms.len() != 1 || addr.konst < 0 {
                    return;
                }
                let Some((&reg, _)) = vars.iter().find(|&(_, &v)| v == var) else {
                    return;
                };
                if align > 1 && addr.konst % align != 0 {
                    return;
                }
                let Some(end) = addr
                    .konst
                    .checked_add(bytes)
                    .filter(|&e| e <= i128::from(i32::MAX))
                else {
                    return;
                };
                let entry = regions.entry(reg).or_insert(Region {
                    bytes: 0,
                    alignment: 1,
                    writable: false,
                });
                entry.bytes = entry.bytes.max(end);
                entry.alignment = entry.alignment.max(align);
                entry.writable |= write;
            };
            for (point, state) in f.instrs.iter().zip(states.iter()) {
                let Some(state) = state else { continue };
                if let Some((mode, bytes, align, write)) = mem_access(&point.instr)
                    && let Some(ea) = state.effective_address(mode)
                {
                    record(ea, bytes, align, write);
                }
                let callee = match &point.instr {
                    Instr::Bl { target } => Some(target.as_str()),
                    Instr::B { target } if !f.labels.contains_key(target) => Some(target.as_str()),
                    _ => None,
                };
                if let Some(callee) = callee
                    && let Some(callee_regions) = all.get(callee)
                {
                    for (&reg, region) in callee_regions {
                        if let Some(ea) = state.regs.get(&reg.0).cloned() {
                            record(ea, region.bytes, region.alignment, region.writable);
                        }
                    }
                }
            }
            all.insert(f.name.clone(), regions);
            pending.remove(&f.name);
        }
    }
    all
}

/// Lift Thumb-2 affine memory accesses relative to pointer + unsigned integer arguments.
pub fn symbolic_requirements(
    funcs: &[Func],
    layouts: &BTreeMap<String, Layout>,
) -> BTreeMap<String, Summary> {
    let mut summaries = BTreeMap::new();
    let mut pending: BTreeMap<_, _> = funcs
        .iter()
        .filter(|f| layouts[&f.name].is_unsafe && layouts[&f.name].has_raw_pointer())
        .map(|f| (f.name.as_str(), f))
        .collect();
    loop {
        let ready: Vec<_> = pending
            .values()
            .copied()
            .filter(|f| calls(f).iter().all(|(c, _)| !pending.contains_key(*c)))
            .collect();
        if ready.is_empty() {
            return summaries;
        }
        for f in ready {
            let layout = &layouts[&f.name];
            let mut start = ThumbState::default();
            let mut bases = BTreeMap::new();
            let mut scalars = BTreeMap::new();
            for (index, arg, reg) in layout.registers_for(Target::Thumb) {
                let id = Var(u32::from(reg));
                if *arg == Arg::Ptr {
                    start.regs.insert(reg, Lin::var(id));
                    bases.insert(id, index);
                } else if arg.is_nonnegative_int_for(Target::Thumb) {
                    start.regs.insert(reg, Lin::var(id));
                    scalars.insert(id, Input::Value(index));
                } else if let Arg::Slice { .. } = arg {
                    let len_id = Var(u32::from(reg + 1));
                    start.regs.insert(reg + 1, Lin::var(len_id));
                    scalars.insert(len_id, Input::Length(index));
                }
            }
            let mut accesses = BTreeSet::new();
            if !bases.is_empty() {
                for (point, state) in f.instrs.iter().zip(analyze_forward(f, start)) {
                    let Some(state) = state else { continue };
                    let Some((mode, width, align, write)) = mem_access(&point.instr) else {
                        continue;
                    };
                    let Some(ea) = state.effective_address(mode) else {
                        continue;
                    };
                    if ea.konst < 0 {
                        continue;
                    }
                    let mut root = None;
                    let mut offset = Expr::constant(ea.konst);
                    let mut ok = true;
                    for (&id, &coef) in &ea.terms {
                        if let Some(&index) = bases.get(&id) {
                            if coef != 1 || root.replace(index).is_some() {
                                ok = false;
                                break;
                            }
                        } else if let Some(&input) = scalars.get(&id) {
                            if coef <= 0 {
                                ok = false;
                                break;
                            }
                            let Some(next) = offset.add(&Expr::input(input), coef) else {
                                ok = false;
                                break;
                            };
                            offset = next;
                        } else {
                            ok = false;
                            break;
                        }
                    }
                    if ok
                        && let Some(argument) = root
                        && let Ok(alignment) = u64::try_from(align)
                    {
                        accesses.insert(Access {
                            argument,
                            offset,
                            bytes: Expr::constant(width),
                            alignment,
                            write,
                        });
                    }
                }
            }
            summaries.insert(
                f.name.clone(),
                Summary {
                    accesses,
                    ..Summary::default()
                },
            );
            pending.remove(f.name.as_str());
        }
    }
}

/// Discover Rust global-allocator symbols and Thumb-2 forwarding shims.
pub fn discover_allocators<'a>(
    funcs: &[Func],
    shims: &[Func],
    linked: impl Iterator<Item = &'a String>,
    stack: u64,
) -> heap::Specs {
    let references: BTreeSet<_> = funcs.iter().flat_map(calls).map(|(c, _)| c).collect();
    let mut specs = heap::Specs::new();
    for name in linked {
        if references.contains(name.as_str())
            && let Some(op) = heap::operation(name)
        {
            specs.insert(
                name.clone(),
                json!({"operation": op, "stack": if op.contains("no_alloc_shim") { 0 } else { stack }}),
            );
        }
    }
    let mut ambiguous = BTreeSet::new();
    for shim in shims {
        let Some(op) = heap::operation(&shim.name) else {
            continue;
        };
        let count: u8 = match op {
            "rust_alloc" | "rust_alloc_zeroed" => 2,
            "rust_dealloc" => 3,
            "rust_realloc" => 4,
            _ => continue,
        };
        let Some((last, moves)) = shim.instrs.split_last() else {
            continue;
        };
        let Instr::B { target: callee } = &last.instr else {
            continue;
        };
        if shim.labels.contains_key(callee)
            || !references.contains(callee.as_str())
            || funcs.iter().any(|f| f.name == *callee)
        {
            continue;
        }
        let mut values: BTreeMap<u8, u8> = (0..count).map(|i| (i, i)).collect();
        let mut changed = vec![];
        let mut valid = true;
        for p in moves {
            let mv = match p.instr {
                Instr::MovReg { rd, rm, .. } => Some((rd, rm)),
                Instr::AddImm { rd, rn, imm: 0, .. } => Some((rd, rn)),
                _ => None,
            };
            if let Some((rd, rs)) = mv
                && rd < 4
                && let Some(&value) = values.get(&rs)
            {
                values.insert(rd, value);
                changed.push(rd);
            } else {
                valid = false;
                break;
            }
        }
        if !valid {
            continue;
        }
        let mut regs = BTreeMap::new();
        for reg in changed.into_iter().rev().chain(values.keys().copied()) {
            regs.entry(reg_name(values[&reg])).or_insert(reg_name(reg));
        }
        if regs.len() != usize::from(count) {
            continue;
        }
        let spec = json!({"operation": op, "stack": stack, "registers": regs, "forwarding_shim": shim.name});
        if let Some(previous) = specs.get(callee.as_str())
            && (previous["operation"] != spec["operation"]
                || previous["registers"] != spec["registers"])
        {
            ambiguous.insert(callee.as_str());
        }
        specs.insert(callee.clone(), spec);
    }
    specs.retain(|name, _| !ambiguous.contains(name.as_str()));
    specs
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum GuardKind {
    Nonzero,
    Ordered { strict: bool },
}

fn continuing_guard(
    func: &Func,
    instr: &Instr,
    state: &ThumbState,
    index: usize,
    successor: usize,
) -> Option<(GuardKind, Lin)> {
    match instr {
        Instr::Cbz { nz, rn, target } => {
            let tgt = *func.labels.get(target)?;
            if tgt == index + 1 {
                return None;
            }
            let taken = tgt == successor;
            if taken == *nz {
                Some((GuardKind::Nonzero, state.reg(*rn)?))
            } else {
                None
            }
        }
        Instr::BCond { cond, target } => {
            let tgt = *func.labels.get(target)?;
            if tgt == index + 1 {
                return None;
            }
            let flags = state.flags.as_ref()?;
            if !flags.sub {
                return None;
            }
            let taken = tgt == successor;
            let eff = if taken { *cond } else { cond.invert() };
            match eff {
                Cond::Ne => Some((GuardKind::Nonzero, flags.a.sub(&flags.b)?)),
                Cond::Cc | Cond::Lt => {
                    Some((GuardKind::Ordered { strict: true }, flags.a.sub(&flags.b)?))
                }
                Cond::Ls | Cond::Le => {
                    Some((GuardKind::Ordered { strict: false }, flags.a.sub(&flags.b)?))
                }
                Cond::Hi | Cond::Gt => {
                    Some((GuardKind::Ordered { strict: true }, flags.b.sub(&flags.a)?))
                }
                Cond::Cs | Cond::Ge => {
                    Some((GuardKind::Ordered { strict: false }, flags.b.sub(&flags.a)?))
                }
                _ => None,
            }
        }
        _ => None,
    }
}

fn substitute_header(expr: &Lin, state: &ThumbState) -> Option<Lin> {
    let mut out = Lin::konst(expr.konst);
    for (&var, &coef) in &expr.terms {
        let reg = u8::try_from(var.0).ok().filter(|&r| r < 15)?;
        let val = state.regs.get(&reg)?;
        out = out.add(&val.scale(coef)?)?;
    }
    Some(out)
}

fn state_at_header(
    func: &Func,
    cfg: &Cfg,
    entry: &ThumbState,
    head: usize,
    latches: &BTreeSet<usize>,
) -> Option<ThumbState> {
    let n = func.instrs.len();
    let mut states: Vec<Option<ThumbState>> = vec![None; n];
    states[0] = Some(entry.clone());
    let mut queue = VecDeque::from([0usize]);
    let mut queued = vec![false; n];
    queued[0] = true;
    while let Some(i) = queue.pop_front() {
        queued[i] = false;
        if i == head {
            continue;
        }
        let Some(mut post) = states[i].clone() else {
            continue;
        };
        post.step(&func.instrs[i].instr);
        for &s in &cfg.successors[i] {
            if s == head && latches.contains(&i) {
                continue;
            }
            let changed = match &mut states[s] {
                None => {
                    states[s] = Some(post.clone());
                    true
                }
                Some(existing) => {
                    let joined = existing.join(&post);
                    if joined != *existing {
                        *existing = joined;
                        true
                    } else {
                        false
                    }
                }
            };
            if changed && !queued[s] {
                queue.push_back(s);
                queued[s] = true;
            }
        }
    }
    states[head].clone()
}

fn body_states(
    func: &Func,
    cfg: &Cfg,
    head: usize,
    body: &BTreeSet<usize>,
    tracked_regs: &[u8],
) -> Vec<Option<ThumbState>> {
    let n = func.instrs.len();
    let mut start = ThumbState::default();
    for &r in tracked_regs {
        start.regs.insert(r, Lin::var(Var(u32::from(r))));
    }
    let mut states: Vec<Option<ThumbState>> = vec![None; n];
    states[head] = Some(start);
    let mut queue = VecDeque::from([head]);
    let mut queued = vec![false; n];
    queued[head] = true;
    while let Some(i) = queue.pop_front() {
        queued[i] = false;
        let Some(mut post) = states[i].clone() else {
            continue;
        };
        post.step(&func.instrs[i].instr);
        for &s in &cfg.successors[i] {
            if s == head || !body.contains(&s) {
                continue;
            }
            let changed = match &mut states[s] {
                None => {
                    states[s] = Some(post.clone());
                    true
                }
                Some(existing) => {
                    let joined = existing.join(&post);
                    if joined != *existing {
                        *existing = joined;
                        true
                    } else {
                        false
                    }
                }
            };
            if changed && !queued[s] {
                queue.push_back(s);
                queued[s] = true;
            }
        }
    }
    states
}

/// Generate `#: inv [...] ... where ... decreases ...` annotations for Thumb-2 loops.
pub fn annotate_loops(
    func: &Func,
    entry_state: &EntryState,
    names: &mut Names,
    _slices: &[Slice],
) -> BTreeMap<usize, String> {
    let mut result = BTreeMap::new();
    if func.instrs.is_empty() {
        return result;
    }
    let cfg = build_cfg(func);
    let loops = cfg.natural_loops();
    if loops.is_empty() {
        return result;
    }
    let mut entry = ThumbState::default();
    for (&reg, val) in &entry_state.regs {
        if reg.0 < SP_NUM {
            entry.regs.insert(reg.0, val.clone());
        }
    }
    let mut counter = 0usize;
    for (head, (latches, body)) in &loops {
        if latches.len() != 1 {
            continue;
        }
        let latch = *latches.iter().next().unwrap();
        let Some(entry_at_head) = state_at_header(func, &cfg, &entry, *head, latches) else {
            continue;
        };
        let tracked: Vec<u8> = entry_at_head.regs.keys().copied().collect();
        let states = body_states(func, &cfg, *head, body, &tracked);
        let Some(latch_pre) = states[latch].as_ref() else {
            continue;
        };
        let mut latch_post = latch_pre.clone();
        latch_post.step(&func.instrs[latch].instr);

        let mut guard_info: Option<(GuardKind, Lin, bool)> =
            continuing_guard(func, &func.instrs[latch].instr, latch_pre, latch, *head)
                .map(|(k, obs)| (k, obs, true));
        if guard_info.is_none()
            && let Some(head_pre) = states[*head].as_ref()
            && let [a, b] = cfg.successors[*head].as_slice()
        {
            let in_body = match (body.contains(a), body.contains(b)) {
                (true, false) => Some(*a),
                (false, true) => Some(*b),
                _ => None,
            };
            if let Some(cont) = in_body {
                guard_info =
                    continuing_guard(func, &func.instrs[*head].instr, head_pre, *head, cont)
                        .map(|(k, obs)| (k, obs, false));
            }
        }
        // Also support header-tested `cmp rN, #0; beq .Lexit` (two-instruction header guard).
        if guard_info.is_none()
            && head + 1 < func.instrs.len()
            && body.contains(&(head + 1))
            && let Some(next_pre) = states[head + 1].as_ref()
            && let [a, b] = cfg.successors[head + 1].as_slice()
        {
            let in_body = match (body.contains(a), body.contains(b)) {
                (true, false) => Some(*a),
                (false, true) => Some(*b),
                _ => None,
            };
            if let Some(cont) = in_body {
                guard_info =
                    continuing_guard(func, &func.instrs[head + 1].instr, next_pre, head + 1, cont)
                        .map(|(k, obs)| (k, obs, false));
            }
        }
        let Some((kind, observed, at_latch)) = guard_info else {
            continue;
        };
        let Some(initial) = substitute_header(&observed, &entry_at_head) else {
            continue;
        };
        let Some(next) = substitute_header(&observed, &latch_post) else {
            continue;
        };
        let Some(delta) = next.sub(&observed).and_then(|d| d.as_const()) else {
            continue;
        };
        if delta == 0 {
            continue;
        }
        let (trip, lower, unit) = match kind {
            GuardKind::Nonzero => {
                let scale = -delta;
                let Some(distance) = (if at_latch {
                    initial.add_const(scale)
                } else {
                    Some(initial.clone())
                }) else {
                    continue;
                };
                if distance.konst % scale != 0 || distance.terms.values().any(|&c| c % scale != 0) {
                    continue;
                }
                let trip = Lin {
                    konst: distance.konst / scale,
                    terms: distance
                        .terms
                        .into_iter()
                        .map(|(v, c)| (v, c / scale))
                        .collect(),
                };
                (trip, if at_latch { 1i128 } else { 0i128 }, 1i128)
            }
            GuardKind::Ordered { strict } => {
                if delta <= 0 {
                    continue;
                }
                let progress = delta;
                let extra = if at_latch { progress } else { 0 } + i128::from(!strict);
                let Some(trip) = initial.scale(-1).and_then(|v| v.add_const(extra)) else {
                    continue;
                };
                (trip, if at_latch { 1i128 } else { 0i128 }, progress)
            }
        };

        let k_name = format!("k{counter}");
        counter += 1;
        let k_var = names.fresh(&k_name);
        let Some(shift) = trip.sub(&Lin::var(k_var)) else {
            continue;
        };
        let mut binders = vec![k_name.clone()];
        let mut bindings = Vec::new();
        let mut has_progress = false;
        for (&reg, start) in &entry_at_head.regs {
            if start.vars().any(|v| v == crate::flow::ENTRY_SP) {
                continue;
            }
            if let Some(post_val) = latch_post.regs.get(&reg)
                && let Some(step) = post_val
                    .sub(&Lin::var(Var(u32::from(reg))))
                    .and_then(|d| d.as_const())
            {
                if step == 0 {
                    bindings.push(format!("{}: int({})", reg_name(reg), start.display(names)));
                } else if step % unit == 0
                    && let Some(val) = shift.scale(step / unit).and_then(|d| start.add(&d))
                {
                    bindings.push(format!("{}: int({})", reg_name(reg), val.display(names)));
                    has_progress = true;
                }
            } else if !is_preserved(reg) {
                // Thumb's checker requires every operand of `add`/`sub` to have a binding.
                let fresh = format!("v{counter}_{reg}");
                names.fresh(&fresh);
                binders.push(fresh.clone());
                bindings.push(format!("{}: int({fresh})", reg_name(reg)));
            }
        }
        if !has_progress {
            continue;
        }
        let upper = trip.display(names);
        let annotation = format!(
            "#: inv [{}] {} where {lower} <= {k_name} <= {upper} decreases {k_name}\n",
            binders.join(", "),
            bindings.join(", ")
        );
        result.insert(func.instrs[*head].line, annotation);
    }
    result
}

/// Match LLVM IR affine expressions to live Thumb-2 registers at each instruction.
pub fn affine_locations(
    func: &Func,
    entry_state: &EntryState,
    values: &BTreeMap<String, Expr>,
) -> Vec<serde_json::Value> {
    let mut by_expression = BTreeMap::<Lin, Vec<&str>>::new();
    for (name, expr) in values {
        let lowered =
            expr.terms
                .iter()
                .try_fold(Lin::konst(expr.constant), |sum, (&input, &coef)| {
                    let Input::Value(index) = input else {
                        return None;
                    };
                    let reg = Reg(u8::try_from(index).ok()?);
                    sum.add(&entry_state.reg(reg)?.scale(coef)?)
                });
        if let Some(lowered) = lowered {
            by_expression.entry(lowered).or_default().push(name);
        }
    }
    let mut start = ThumbState::default();
    for (&reg, val) in &entry_state.regs {
        if reg.0 < SP_NUM {
            start.regs.insert(reg.0, val.clone());
        }
    }
    let mut result = Vec::new();
    for (index, state) in analyze_forward(func, start).into_iter().enumerate() {
        let Some(state) = state else { continue };
        for (&reg, expr) in &state.regs {
            if let Some(vals) = by_expression.get(expr) {
                result
                    .push(json!({"instruction": index, "register": reg_name(reg), "values": vals}));
            }
        }
    }
    result
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn thumb_stack_and_raw_pointer_requirements() {
        let asm = "\
.syntax unified
.thumb
.text
.globl get2
.thumb_func
.type get2,%function
get2:
    ldr r0, [r0, #4]
    bx lr
.size get2, .-get2
.globl call_get2
.thumb_func
.type call_get2,%function
call_get2:
    push {r7, lr}
    bl get2
    adds r0, #1
    pop {r7, pc}
.size call_get2, .-call_get2
";
        let prog = nocompiler_typed::thumb::parse::parse(asm).unwrap();
        let stacks = stack(&prog.funcs, BTreeMap::new());
        assert_eq!(stacks["get2"], "stack 0");
        assert_eq!(stacks["call_get2"], "stack 8");

        let raw = BTreeMap::from([
            ("get2".to_owned(), BTreeMap::from([(Reg(0), Var(0))])),
            ("call_get2".to_owned(), BTreeMap::from([(Reg(0), Var(0))])),
        ]);
        let reqs = requirements(&prog.funcs, &raw);
        assert_eq!(reqs["get2"][&Reg(0)].bytes, 8);
        assert_eq!(reqs["get2"][&Reg(0)].alignment, 4);
        assert!(!reqs["get2"][&Reg(0)].writable);
        assert_eq!(reqs["call_get2"][&Reg(0)].bytes, 8);
    }

    #[test]
    fn thumb_countdown_loop_and_contracts_pass_checker() {
        let raw_asm = "\
.syntax unified
.thumb
.text
.globl countdown
.thumb_func
.type countdown,%function
countdown:
.Lhead:
    cmp r0, #0
    beq .Lexit
    subs r0, #1
    b .Lhead
.Lexit:
    bx lr
.size countdown, .-countdown
.globl get2
.thumb_func
.type get2,%function
get2:
    ldr r0, [r0, #4]
    bx lr
.size get2, .-get2
.globl too_small
.thumb_func
.type too_small,%function
too_small:
    ldr r0, [r0, #4]
    bx lr
.size too_small, .-too_small
";
        let selected = BTreeSet::from([
            "countdown".to_owned(),
            "get2".to_owned(),
            "too_small".to_owned(),
        ]);
        let (body, found) = crate::select(raw_asm, &selected, Target::Thumb);
        assert_eq!(found, selected);
        let parsed = nocompiler_typed::thumb::parse::parse(&body).unwrap();
        let stacks = stack(&parsed.funcs, BTreeMap::new());
        let raw = BTreeMap::from([("get2".to_owned(), BTreeMap::from([(Reg(0), Var(0))]))]);
        let reqs = requirements(&parsed.funcs, &raw);

        let cd_layout = Layout {
            output: crate::abi::Ret::Int(crate::abi::Int::U32),
            args: vec![Arg::Int(crate::abi::Int::U32)],
            is_unsafe: true,
        };
        let mut cd_c = crate::contracts::build(
            "countdown",
            &cd_layout,
            None,
            None,
            (None, None),
            &BTreeMap::new(),
            false,
            Target::Thumb,
        )
        .unwrap();
        let cd_func = parsed.funcs.iter().find(|f| f.name == "countdown").unwrap();
        let cd_invs = annotate_loops(cd_func, &cd_c.state, &mut cd_c.names, &cd_c.slices);
        assert_eq!(cd_invs.len(), 1);

        let get2_layout = Layout {
            output: crate::abi::Ret::Int(crate::abi::Int::U32),
            args: vec![Arg::Ptr],
            is_unsafe: true,
        };
        let get2_c = crate::contracts::build(
            "get2",
            &get2_layout,
            reqs.get("get2"),
            None,
            (None, None),
            &BTreeMap::new(),
            false,
            Target::Thumb,
        )
        .unwrap();

        let mut small_src = crate::contracts::SourceContract::default();
        small_src.add_llvm_regions(&BTreeMap::from([(
            0usize,
            crate::llvm_ir::PointerRegion {
                bytes: 4,
                alignment: 4,
                read_only: true,
            },
        )]));
        let small_c = crate::contracts::build(
            "too_small",
            &get2_layout,
            None,
            Some(&small_src),
            (None, None),
            &BTreeMap::new(),
            false,
            Target::Thumb,
        )
        .unwrap();

        let dir = tempfile::tempdir().unwrap();
        let ok_file = dir.path().join("ok.s");
        let mut ok_annotated = String::from(Target::Thumb.header_directive());
        ok_annotated.push_str(&format!("{} {}\n", cd_c.text, stacks["countdown"]));
        ok_annotated.push_str(&format!("{} {}\n", get2_c.text, stacks["get2"]));
        for (idx, line) in body.split_inclusive('\n').enumerate() {
            if let Some(inv) = cd_invs.get(&(idx + 1)) {
                ok_annotated.push_str(inv);
            }
            ok_annotated.push_str(line);
        }
        std::fs::write(&ok_file, &ok_annotated).unwrap();
        let ok_code = nocompiler_typed::cli::run(vec![
            "check".into(),
            "--target".into(),
            "thumb".into(),
            ok_file.to_string_lossy().into_owned(),
        ]);
        assert_eq!(
            ok_code,
            std::process::ExitCode::SUCCESS,
            "Thumb checker rejected:\n{ok_annotated}"
        );

        let bad_file = dir.path().join("bad.s");
        let mut bad_annotated = String::from(Target::Thumb.header_directive());
        bad_annotated.push_str(&format!("{} {}\n", small_c.text, stacks["too_small"]));
        bad_annotated.push_str(&body);
        std::fs::write(&bad_file, &bad_annotated).unwrap();
        let bad_code = nocompiler_typed::cli::run(vec![
            "check".into(),
            "--target".into(),
            "thumb".into(),
            bad_file.to_string_lossy().into_owned(),
        ]);
        assert_ne!(
            bad_code,
            std::process::ExitCode::SUCCESS,
            "Thumb checker unexpectedly accepted:\n{bad_annotated}"
        );
    }
}
