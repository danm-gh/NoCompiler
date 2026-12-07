//! AArch64 assembly analysis and annotation candidate emission.
//!
//! All emitted annotations are untrusted hints validated by `nocompiler safe check --target aarch64`
//! (and with `--prove`, by the Lean kernel).
use crate::{
    abi::{Arg, Layout},
    contract_ir::{Access, Expr, Input, Summary},
    flow::State as EntryState,
    heap,
    memory::{Region, Regions, Requirements},
    target::Target,
};
use nocompiler_typed::{
    a64::parse::{AddSubOp, Addr, Func, Ins, Label, ValOp, XReg},
    isa::Reg,
    lin::{Lin, Var},
};
use serde_json::json;
use std::collections::{BTreeMap, BTreeSet, VecDeque};

const SP_NUM: u8 = 31;

fn is_preserved(reg: u8) -> bool {
    (19..=29).contains(&reg) || reg == SP_NUM
}

fn reg_name(reg: u8) -> &'static str {
    Target::Aarch64.reg_name(Reg(reg))
}

fn xreg_num(reg: XReg) -> Option<u8> {
    reg.num()
}

/// Direct calls `(callee_symbol, is_tail_call)` in an AArch64 function.
pub fn calls(func: &Func) -> Vec<(&str, bool)> {
    func.instrs
        .iter()
        .filter_map(|p| match &p.ins {
            Ins::Bl { callee } => Some((callee.as_str(), false)),
            Ins::TailCall { callee } => Some((callee.as_str(), true)),
            Ins::B {
                target: Label::Name(callee),
            } => Some((callee.as_str(), true)),
            _ => None,
        })
        .collect()
}

/// Indirect calls (`blr xn`) for call-scope diagnostics.
pub fn indirect_calls(func: &Func) -> Vec<(usize, &'static str, i64)> {
    func.instrs
        .iter()
        .filter_map(|p| match p.ins {
            Ins::Blr { rn } => {
                let name = xreg_num(rn).map(reg_name).unwrap_or("xzr");
                Some((p.line, name, 0))
            }
            _ => None,
        })
        .collect()
}

fn successors(func: &Func, index: usize) -> Vec<usize> {
    let n = func.instrs.len();
    let next = (index + 1 < n).then_some(index + 1);
    let local = |label: &Label| match *label {
        Label::Local(target) if target < n => Some(target),
        _ => None,
    };
    match &func.instrs[index].ins {
        Ins::Ret { .. } | Ins::TailCall { .. } => vec![],
        Ins::B { target } => local(target).into_iter().collect(),
        Ins::BCond { target, .. } | Ins::Cbz { target, .. } | Ins::Tbz { target, .. } => {
            let mut out = Vec::new();
            if let Some(t) = local(target) {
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

fn build_successors(func: &Func) -> Vec<Vec<usize>> {
    (0..func.instrs.len())
        .map(|i| successors(func, i))
        .collect()
}

fn addr_sp_delta(addr: &Addr) -> i128 {
    match *addr {
        Addr::Pre(XReg::Sp, off) | Addr::Post(XReg::Sp, off) => i128::from(off),
        _ => 0,
    }
}

fn ins_sp_delta(ins: &Ins) -> Option<i128> {
    match ins {
        Ins::AddSubImm {
            op,
            rd: XReg::Sp,
            rn: XReg::Sp,
            imm,
            sh,
            w32: false,
        } => {
            let amount = i128::from(*imm) << if *sh { 12 } else { 0 };
            Some(if op.is_sub() { -amount } else { amount })
        }
        Ins::AddSubImm { rd: XReg::Sp, .. }
        | Ins::AddSubReg { rd: XReg::Sp, .. }
        | Ins::Mov { rd: XReg::Sp, .. }
        | Ins::Val { rd: XReg::Sp, .. }
        | Ins::Dp { rd: XReg::Sp, .. }
        | Ins::Sel { rd: XReg::Sp, .. } => None,
        Ins::Ldr { addr, .. }
        | Ins::Str { addr, .. }
        | Ins::Pair { addr, .. }
        | Ins::SimdMem { addr, .. } => Some(addr_sp_delta(addr)),
        _ => Some(0),
    }
}

/// Maximum stack allocation depth of one AArch64 function (in bytes, 16-byte aligned).
fn local_stack_size(func: &Func) -> i128 {
    let n = func.instrs.len();
    if n == 0 {
        return 0;
    }
    let succs = build_successors(func);
    let mut depths: Vec<Option<i128>> = vec![None; n];
    depths[0] = Some(0);
    let mut queue = VecDeque::from([0usize]);
    let mut max_depth = 0i128;
    while let Some(i) = queue.pop_front() {
        let Some(cur) = depths[i] else { continue };
        let Some(delta) = ins_sp_delta(&func.instrs[i].ins) else {
            continue;
        };
        let next_depth = cur - delta;
        if next_depth > max_depth {
            max_depth = next_depth;
        }
        for &s in &succs[i] {
            if depths[s].is_none() {
                depths[s] = Some(next_depth);
                queue.push_back(s);
            }
        }
    }
    if max_depth <= 0 {
        0
    } else {
        (max_depth + 15) / 16 * 16
    }
}

/// Compute `stack N` clauses for AArch64 functions, propagating callee budgets.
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

#[derive(Clone, Default, PartialEq, Eq)]
struct A64State {
    regs: BTreeMap<u8, Lin>,
}

impl A64State {
    fn reg(&self, reg: XReg) -> Option<Lin> {
        match reg {
            XReg::Zr => Some(Lin::default()),
            XReg::X(n) => self.regs.get(&n).cloned(),
            XReg::Sp => self.regs.get(&SP_NUM).cloned(),
        }
    }

    fn set(&mut self, reg: XReg, value: Option<Lin>) {
        if let Some(num) = xreg_num(reg) {
            if let Some(val) = value {
                self.regs.insert(num, val);
            } else {
                self.regs.remove(&num);
            }
        }
    }

    fn after_call(&mut self) {
        self.regs.retain(|&r, _| is_preserved(r));
    }

    fn step(&mut self, ins: &Ins) {
        match ins {
            Ins::Mov { rd, rm, w32: false } => {
                let v = self.reg(*rm);
                self.set(*rd, v);
            }
            Ins::Mov { rd, .. } => {
                self.set(*rd, None);
            }
            Ins::AddSubImm {
                op,
                rd,
                rn,
                imm,
                sh,
                w32,
            } => {
                let amount = i128::from(*imm) << if *sh { 12 } else { 0 };
                let lhs = self.reg(*rn);
                let out = if *w32 {
                    None
                } else {
                    lhs.as_ref().and_then(|v| {
                        if op.is_sub() {
                            v.add_const(-amount)
                        } else {
                            v.add_const(amount)
                        }
                    })
                };
                self.set(*rd, out);
            }
            Ins::AddSubReg {
                op,
                rd,
                rn,
                rm,
                lsl,
                w32,
            } => {
                let lhs = self.reg(*rn);
                let rhs = self.reg(*rm).and_then(|v| v.scale(1i128 << *lsl));
                let out = if *w32 {
                    None
                } else {
                    lhs.as_ref()
                        .zip(rhs.as_ref())
                        .and_then(|(a, b)| if op.is_sub() { a.sub(b) } else { a.add(b) })
                };
                self.set(*rd, out);
            }
            Ins::Val { rd, op } => {
                let out = match *op {
                    ValOp::Const(c) => Some(Lin::konst(i128::from(c))),
                    ValOp::Bitfield {
                        rn,
                        signed: false,
                        w32: false,
                        immr,
                        imms,
                    } if immr > 0 && imms + 1 == immr => {
                        let shift = 64 - immr;
                        self.reg(rn).and_then(|v| v.scale(1i128 << shift))
                    }
                    _ => None,
                };
                self.set(*rd, out);
            }
            Ins::Ldr { rt, addr, .. } => {
                self.apply_writeback(addr);
                self.set(*rt, None);
            }
            Ins::Str { addr, .. } | Ins::SimdMem { addr, .. } => {
                self.apply_writeback(addr);
            }
            Ins::Pair {
                load,
                rt1,
                rt2,
                addr,
                ..
            } => {
                self.apply_writeback(addr);
                if *load {
                    self.set(*rt1, None);
                    self.set(*rt2, None);
                }
            }
            Ins::Adr { rd, .. }
            | Ins::AddLo12 { rd, .. }
            | Ins::Sel { rd, .. }
            | Ins::Dp { rd, .. } => {
                self.set(*rd, None);
            }
            Ins::Simd { gpr: Some(rd), .. } => {
                self.set(*rd, None);
            }
            Ins::Bl { .. } | Ins::Blr { .. } | Ins::Svc { .. } => {
                self.after_call();
            }
            Ins::CondCmp
            | Ins::Simd { gpr: None, .. }
            | Ins::Nop
            | Ins::B { .. }
            | Ins::BCond { .. }
            | Ins::Cbz { .. }
            | Ins::Tbz { .. }
            | Ins::Ret { .. }
            | Ins::TailCall { .. }
            | Ins::Other { .. } => {}
        }
    }

    fn apply_writeback(&mut self, addr: &Addr) {
        if let Addr::Pre(base, off) | Addr::Post(base, off) = *addr {
            let next = self.reg(base).and_then(|v| v.add_const(i128::from(off)));
            self.set(base, next);
        }
    }

    fn effective_address(&self, addr: &Addr) -> Option<Lin> {
        match *addr {
            Addr::Offset(base, off) | Addr::Pre(base, off) => {
                self.reg(base)?.add_const(i128::from(off))
            }
            Addr::Post(base, _) => self.reg(base),
            Addr::Reg(base, index, shift) => {
                let b = self.reg(base)?;
                let idx = self.reg(index)?.scale(1i128 << shift)?;
                b.add(&idx)
            }
            Addr::RegW(..) | Addr::RegExt | Addr::Lo12(..) => None,
        }
    }

    fn join(&self, other: &Self) -> Self {
        let regs = self
            .regs
            .iter()
            .filter(|&(&r, v)| other.regs.get(&r) == Some(v))
            .map(|(&r, v)| (r, v.clone()))
            .collect();
        Self { regs }
    }
}

fn mem_access(ins: &Ins) -> Option<(&Addr, i128, i128, bool)> {
    match ins {
        Ins::Ldr { addr, bytes, .. } => Some((addr, i128::from(*bytes), i128::from(*bytes), false)),
        Ins::Str { addr, bytes, .. } => Some((addr, i128::from(*bytes), i128::from(*bytes), true)),
        Ins::Pair {
            load, addr, w32, ..
        } => {
            let elem = if *w32 { 4 } else { 8 };
            Some((addr, elem * 2, elem, !*load))
        }
        Ins::SimdMem {
            load,
            vts,
            bytes,
            addr,
            ..
        } => {
            let elem = i128::from(*bytes);
            let total = elem.checked_mul(i128::try_from(vts.len()).ok()?)?;
            Some((addr, total, elem, !*load))
        }
        _ => None,
    }
}

fn analyze_forward(
    func: &Func,
    start: A64State,
    pruned: &BTreeSet<(usize, usize)>,
) -> Vec<Option<A64State>> {
    let n = func.instrs.len();
    if n == 0 {
        return vec![];
    }
    let succs = build_successors(func);
    let mut states: Vec<Option<A64State>> = vec![None; n];
    states[0] = Some(start);
    let mut queue = VecDeque::from([0usize]);
    let mut queued = vec![false; n];
    queued[0] = true;
    while let Some(i) = queue.pop_front() {
        queued[i] = false;
        let Some(mut post) = states[i].clone() else {
            continue;
        };
        post.step(&func.instrs[i].ins);
        for &s in &succs[i] {
            if pruned.contains(&(i, s)) {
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

/// Infer fixed-offset raw-pointer regions from AArch64 loads/stores.
pub fn requirements(
    funcs: &[Func],
    pointers: &BTreeMap<String, BTreeMap<Reg, Var>>,
    pruned_edges: &BTreeMap<String, BTreeSet<(usize, usize)>>,
) -> Requirements {
    let empty_pruned = BTreeSet::new();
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
            let mut start = A64State::default();
            for (&reg, &var) in vars {
                start.regs.insert(reg.0, Lin::var(var));
            }
            let pruned = pruned_edges.get(&f.name).unwrap_or(&empty_pruned);
            let states = analyze_forward(f, start, pruned);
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
                    .filter(|&e| e <= i128::from(i64::MAX))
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
                if let Some((addr, bytes, align, write)) = mem_access(&point.ins)
                    && let Some(ea) = state.effective_address(addr)
                {
                    record(ea, bytes, align, write);
                }
                let callee = match &point.ins {
                    Ins::Bl { callee } | Ins::TailCall { callee } => Some(callee.as_str()),
                    Ins::B {
                        target: Label::Name(callee),
                    } => Some(callee.as_str()),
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

/// Lift AArch64 affine memory accesses relative to pointer + unsigned integer arguments.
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
            let mut start = A64State::default();
            let mut bases = BTreeMap::new();
            let mut scalars = BTreeMap::new();
            for (index, arg, reg) in layout.registers_for(Target::Aarch64) {
                let id = Var(u32::from(reg));
                if *arg == Arg::Ptr {
                    start.regs.insert(reg, Lin::var(id));
                    bases.insert(id, index);
                } else if arg.is_nonnegative_int_for(Target::Aarch64) {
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
                for (point, state) in
                    f.instrs
                        .iter()
                        .zip(analyze_forward(f, start, &BTreeSet::new()))
                {
                    let Some(state) = state else { continue };
                    let Some((addr, width, align, write)) = mem_access(&point.ins) else {
                        continue;
                    };
                    let Some(ea) = state.effective_address(addr) else {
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

/// Discover Rust global-allocator symbols and AArch64 forwarding shims.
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
        let callee = match &last.ins {
            Ins::TailCall { callee } => callee.as_str(),
            Ins::B {
                target: Label::Name(callee),
            } => callee.as_str(),
            _ => continue,
        };
        if !references.contains(callee) || funcs.iter().any(|f| f.name == callee) {
            continue;
        }
        let mut values: BTreeMap<u8, u8> = (0..count).map(|i| (i, i)).collect();
        let mut changed = vec![];
        let mut valid = true;
        for p in moves {
            let mv = match p.ins {
                Ins::Mov {
                    rd: XReg::X(rd),
                    rm: XReg::X(rm),
                    w32: false,
                } => Some((rd, rm)),
                Ins::AddSubImm {
                    op: AddSubOp::Add,
                    rd: XReg::X(rd),
                    rn: XReg::X(rn),
                    imm: 0,
                    w32: false,
                    ..
                } => Some((rd, rn)),
                _ => None,
            };
            if let Some((rd, rs)) = mv
                && rd < 8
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
        if let Some(previous) = specs.get(callee)
            && (previous["operation"] != spec["operation"]
                || previous["registers"] != spec["registers"])
        {
            ambiguous.insert(callee);
        }
        specs.insert(callee.to_owned(), spec);
    }
    specs.retain(|name, _| !ambiguous.contains(name.as_str()));
    specs
}

/// Match LLVM IR affine expressions to live AArch64 registers at each instruction.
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
    let mut start = A64State::default();
    for (&reg, val) in &entry_state.regs {
        if reg.0 < 31 {
            start.regs.insert(reg.0, val.clone());
        }
    }
    let mut result = Vec::new();
    for (index, state) in analyze_forward(func, start, &BTreeSet::new())
        .into_iter()
        .enumerate()
    {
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
    use crate::{
        abi::{FieldKind, Permission},
        machine::MachineFunc,
    };
    use nocompiler_typed::lin::Names;

    #[test]
    fn a64_copy_loop_gets_valid_invariant_and_stack() {
        let asm = "\
.globl copy_arr
.type copy_arr,@function
copy_arr:
    cbz x2, .LBB0_2
.LBB0_1:
    ldr x8, [x1], #8
    subs x2, x2, #1
    str x8, [x0], #8
    b.ne .LBB0_1
.LBB0_2:
    ret
.size copy_arr, .-copy_arr
";
        let prog = nocompiler_typed::a64::parse::parse(asm).unwrap();
        let func = &prog.funcs[0];
        assert_eq!(local_stack_size(func), 0);

        let mut names = Names::default();
        let p0 = names.fresh("p0");
        let p1 = names.fresh("p1");
        let x2 = names.fresh("x2");
        let mut entry = EntryState::default();
        entry.regs.insert(Reg(0), Lin::var(p0));
        entry.regs.insert(Reg(1), Lin::var(p1));
        entry.regs.insert(Reg(2), Lin::var(x2));
        let annots = crate::loops::annotate_with(
            &MachineFunc::from_a64(func),
            &entry,
            &mut names,
            &[],
            None,
        );
        assert_eq!(annots.len(), 1);
        let inv = annots.values().next().unwrap();
        assert!(inv.contains("x0: int("), "{inv}");
        assert!(inv.contains("x1: int("), "{inv}");
        assert!(inv.contains("x2: int("), "{inv}");
        assert!(inv.contains("decreases "), "{inv}");
    }

    #[test]
    fn a64_stack_and_raw_pointer_requirements() {
        let asm = "\
.globl get2
.type get2,@function
get2:
    ldr x0, [x0, #8]
    ret
.size get2, .-get2
.globl caller
.type caller,@function
caller:
    stp x29, x30, [sp, #-16]!
    mov x29, sp
    bl get2
    ldp x29, x30, [sp], #16
    ret
.size caller, .-caller
";
        let prog = nocompiler_typed::a64::parse::parse(asm).unwrap();
        let stacks = stack(&prog.funcs, BTreeMap::new());
        assert_eq!(stacks["get2"], "stack 0");
        assert_eq!(stacks["caller"], "stack 16");

        let raw = BTreeMap::from([
            ("get2".to_owned(), BTreeMap::from([(Reg(0), Var(0))])),
            ("caller".to_owned(), BTreeMap::from([(Reg(0), Var(0))])),
        ]);
        let reqs = requirements(&prog.funcs, &raw, &BTreeMap::new());
        assert_eq!(reqs["get2"][&Reg(0)].bytes, 16);
        assert_eq!(reqs["get2"][&Reg(0)].alignment, 8);
        assert!(!reqs["get2"][&Reg(0)].writable);
        assert_eq!(reqs["caller"][&Reg(0)].bytes, 16);
    }

    #[test]
    fn a64_generated_annotations_pass_and_reject_in_a64_checker() {
        let raw_asm = "\
\t.text
\t.globl\tsum_arr
\t.p2align\t2
\t.type\tsum_arr,@function
sum_arr:
.Lfunc_begin0:
\t.cfi_startproc
\t.loc\t1 4 5 prologue_end
\tmov\tx8, xzr
\tcbz\tx1, .LBB0_2
.LBB0_1:
\t.loc\t1 4 41 is_stmt 0
\tldr\tx9, [x0], #8
\tsubs\tx1, x1, #1
\tadd\tx8, x9, x8
\tb.ne\t.LBB0_1
.LBB0_2:
\tmov\tx0, x8
\tret
.Lfunc_end0:
\t.size\tsum_arr, .Lfunc_end0-sum_arr
\t.cfi_endproc
\t.globl\ttoo_small
\t.p2align\t2
\t.type\ttoo_small,@function
too_small:
\t.loc\t1 10 1
\tldr\tx0, [x0, #8]
\tret
.Lfunc_end1:
\t.size\ttoo_small, .Lfunc_end1-too_small
";
        let selected = BTreeSet::from(["sum_arr".to_owned(), "too_small".to_owned()]);
        let (body, found) = crate::select(raw_asm, &selected, Target::Aarch64);
        assert_eq!(found, selected);
        let parsed = nocompiler_typed::a64::parse::parse(&body).unwrap();
        let stacks = stack(&parsed.funcs, BTreeMap::new());
        assert_eq!(stacks["sum_arr"], "stack 0");
        assert_eq!(stacks["too_small"], "stack 0");

        let sum_layout = Layout {
            output: crate::abi::Ret::Int(crate::abi::Int::I64),
            args: vec![Arg::Ptr, Arg::Int(crate::abi::Int::U64)],
            is_unsafe: true,
        };
        let mut sum_src = crate::contracts::SourceContract::default();
        sum_src.add_llvm_loop_regions(&BTreeMap::from([(
            0usize,
            crate::llvm_regions::Region {
                count_argument: 1,
                extra: 0,
                stride: 8,
                alignment: 8,
                write: false,
            },
        )]));
        let mut sum_contract = crate::contracts::build(
            "sum_arr",
            &sum_layout,
            None,
            Some(&sum_src),
            (None, None),
            &BTreeMap::new(),
            false,
            Target::Aarch64,
        )
        .unwrap();
        let sum_func = parsed.funcs.iter().find(|f| f.name == "sum_arr").unwrap();
        let sum_invs = crate::loops::annotate_with(
            &MachineFunc::from_a64(sum_func),
            &sum_contract.state,
            &mut sum_contract.names,
            &sum_contract.slices,
            None,
        );

        let small_layout = Layout {
            output: crate::abi::Ret::Int(crate::abi::Int::I64),
            args: vec![Arg::Ptr],
            is_unsafe: true,
        };
        let mut small_src = crate::contracts::SourceContract::default();
        small_src.add_llvm_regions(&BTreeMap::from([(
            0usize,
            crate::llvm_ir::PointerRegion {
                bytes: 8,
                alignment: 8,
                read_only: true,
            },
        )]));
        let small_contract = crate::contracts::build(
            "too_small",
            &small_layout,
            None,
            Some(&small_src),
            (None, None),
            &BTreeMap::new(),
            false,
            Target::Aarch64,
        )
        .unwrap();

        let mut annotated = String::from(Target::Aarch64.header_directive());
        annotated.push_str(&format!("{} {}\n", sum_contract.text, stacks["sum_arr"]));
        annotated.push_str(&format!(
            "{} {}\n",
            small_contract.text, stacks["too_small"]
        ));
        for (idx, line) in body.split_inclusive('\n').enumerate() {
            if let Some(inv) = sum_invs.get(&(idx + 1)) {
                annotated.push_str(inv);
            }
            annotated.push_str(line);
        }

        let prog = nocompiler_typed::a64::parse::parse(&annotated).unwrap();
        let rep = nocompiler_typed::a64::check::check_program_loops(&prog, None, true);
        let sum_res = rep.funcs.iter().find(|f| f.name == "sum_arr").unwrap();
        assert!(
            sum_res.error.is_none(),
            "sum_arr rejected: {:?}\n{annotated}",
            sum_res.error
        );
        let small_res = rep.funcs.iter().find(|f| f.name == "too_small").unwrap();
        assert_eq!(
            small_res.error.as_ref().map(|e| e.rule),
            Some(nocompiler_typed::diagnostic::Rule::MemBounds),
            "expected mem-bounds rejection for too_small"
        );
    }

    #[test]
    fn a64_rust_word_ops_and_slice_contracts_pass_checker() {
        let asm = "\
\t.section\t.text._RNvC_8word_ops11write_first,\"ax\",@progbits
\t.globl\t_RNvC_8word_ops11write_first
\t.p2align\t2
\t.type\t_RNvC_8word_ops11write_first,@function
_RNvC_8word_ops11write_first:
\tstr\tx1, [x0]
\tret
.Lfunc_end0:
\t.size\t_RNvC_8word_ops11write_first, .Lfunc_end0-_RNvC_8word_ops11write_first
\t.section\t.text._RNvC_8word_ops9read_word,\"ax\",@progbits
\t.globl\t_RNvC_8word_ops9read_word
\t.p2align\t2
\t.type\t_RNvC_8word_ops9read_word,@function
_RNvC_8word_ops9read_word:
\tldr\tx0, [x0]
\tret
.Lfunc_end1:
\t.size\t_RNvC_8word_ops9read_word, .Lfunc_end1-_RNvC_8word_ops9read_word
\t.section\t.text.slice_sum,\"ax\",@progbits
\t.globl\tslice_sum
\t.p2align\t2
\t.type\tslice_sum,@function
slice_sum:
\tmov\tx8, xzr
\tcbz\tx1, .LBB2_2
.LBB2_1:
\tldr\tx9, [x0], #8
\tsubs\tx1, x1, #1
\tadd\tx8, x9, x8
\tb.ne\t.LBB2_1
.LBB2_2:
\tmov\tx0, x8
\tret
.Lfunc_end2:
\t.size\tslice_sum, .Lfunc_end2-slice_sum
";
        let wf = "_RNvC_8word_ops11write_first";
        let rw = "_RNvC_8word_ops9read_word";
        let selected = BTreeSet::from([wf.to_owned(), rw.to_owned(), "slice_sum".to_owned()]);
        let (body, found) = crate::select(asm, &selected, Target::Aarch64);
        assert_eq!(found, selected);
        let parsed = nocompiler_typed::a64::parse::parse(&body).unwrap();
        let stacks = stack(&parsed.funcs, BTreeMap::new());

        let wf_layout = Layout {
            output: crate::abi::Ret::Void,
            args: vec![
                Arg::Ref {
                    size: 32,
                    align: 8,
                    permission: Permission::ReadWrite,
                    aggregate: None,
                },
                Arg::Int(crate::abi::Int::U64),
            ],
            is_unsafe: false,
        };
        let rw_layout = Layout {
            output: crate::abi::Ret::Int(crate::abi::Int::U64),
            args: vec![Arg::Ref {
                size: 8,
                align: 8,
                permission: Permission::ReadOnly,
                aggregate: None,
            }],
            is_unsafe: false,
        };
        let sl_layout = Layout {
            output: crate::abi::Ret::Int(crate::abi::Int::U64),
            args: vec![Arg::Slice {
                element: 8,
                align: 8,
                permission: Permission::ReadOnly,
            }],
            is_unsafe: false,
        };
        let wf_c = crate::contracts::build(
            wf,
            &wf_layout,
            None,
            None,
            (None, None),
            &BTreeMap::new(),
            false,
            Target::Aarch64,
        )
        .unwrap();
        let rw_c = crate::contracts::build(
            rw,
            &rw_layout,
            None,
            None,
            (None, None),
            &BTreeMap::new(),
            false,
            Target::Aarch64,
        )
        .unwrap();
        let mut sl_c = crate::contracts::build(
            "slice_sum",
            &sl_layout,
            None,
            None,
            (None, None),
            &BTreeMap::new(),
            false,
            Target::Aarch64,
        )
        .unwrap();
        let sl_func = parsed.funcs.iter().find(|f| f.name == "slice_sum").unwrap();
        let sl_invs = crate::loops::annotate_with(
            &MachineFunc::from_a64(sl_func),
            &sl_c.state,
            &mut sl_c.names,
            &sl_c.slices,
            None,
        );

        let mut annotated = String::from(Target::Aarch64.header_directive());
        annotated.push_str(&format!("{} {}\n", wf_c.text, stacks[wf]));
        annotated.push_str(&format!("{} {}\n", rw_c.text, stacks[rw]));
        annotated.push_str(&format!("{} {}\n", sl_c.text, stacks["slice_sum"]));
        for (idx, line) in body.split_inclusive('\n').enumerate() {
            if let Some(inv) = sl_invs.get(&(idx + 1)) {
                annotated.push_str(inv);
            }
            annotated.push_str(line);
        }

        let prog = nocompiler_typed::a64::parse::parse(&annotated).unwrap();
        let rep = nocompiler_typed::a64::check::check_program_loops(&prog, None, true);
        assert!(
            rep.ok(),
            "AArch64 Rust functions rejected: {:?}\n{annotated}",
            rep.funcs
                .iter()
                .filter_map(|f| f.error.as_ref().map(|e| (&f.name, e)))
                .collect::<Vec<_>>()
        );
    }

    #[test]
    fn a64_allocator_shim_and_struct_invariant_discovery() {
        let asm = "\
.globl caller
.type caller,@function
caller:
    bl my_alloc
    ret
.size caller, .-caller
.globl _RNvCs0_7___rustc12___rust_alloc
.type _RNvCs0_7___rustc12___rust_alloc,@function
_RNvCs0_7___rustc12___rust_alloc:
    mov x2, x1
    mov x1, x0
    mov x0, x2
    b my_alloc
.size _RNvCs0_7___rustc12___rust_alloc, .-_RNvCs0_7___rustc12___rust_alloc
";
        let prog = nocompiler_typed::a64::parse::parse(asm).unwrap();
        let caller = &prog.funcs[0..1];
        let shim = &prog.funcs[1..2];
        let linked = BTreeMap::from([
            ("caller".to_owned(), (0u64, 8u64)),
            ("my_alloc".to_owned(), (8, 8)),
            ("_RNvCs0_7___rustc12___rust_alloc".to_owned(), (16, 16)),
        ]);
        let specs = discover_allocators(caller, shim, linked.keys(), 4096);
        assert_eq!(specs["my_alloc"]["operation"], "rust_alloc");
        assert_eq!(specs["my_alloc"]["registers"]["x0"], "x1");
        assert_eq!(specs["my_alloc"]["registers"]["x1"], "x0");
        let contracts = heap::contracts(
            &specs,
            &linked,
            &BTreeSet::from(["caller".to_owned()]),
            Target::Aarch64,
        )
        .unwrap();
        assert!(
            contracts.annotations["my_alloc"].contains("in x1: u64(n), x0: u64(a)"),
            "{}",
            contracts.annotations["my_alloc"]
        );

        let inv_asm = "\
.globl push_one
.type push_one,@function
push_one:
    ldr x8, [x0]
    cmp x8, #4
    b.hs .Ldone
    add x8, x8, #1
    str x8, [x0]
.Ldone:
    ret
.size push_one, .-push_one
";
        let inv_prog = nocompiler_typed::a64::parse::parse(inv_asm).unwrap();
        let layout = Layout {
            output: crate::abi::Ret::Void,
            is_unsafe: false,
            args: vec![Arg::Ref {
                size: 40,
                align: 8,
                permission: Permission::ReadWrite,
                aggregate: Some(crate::abi::Aggregate {
                    type_path: "Vec4".into(),
                    fields: vec![
                        crate::abi::Field {
                            path: "len".into(),
                            offset: 0,
                            kind: FieldKind::Word,
                        },
                        crate::abi::Field {
                            path: "data".into(),
                            offset: 8,
                            kind: FieldKind::Array(4),
                        },
                    ],
                }),
            }],
        };
        let mfs: Vec<_> = inv_prog.funcs.iter().map(MachineFunc::from_a64).collect();
        let disc = crate::contracts::discover(
            &mfs,
            &BTreeMap::from([("push_one".into(), layout)]),
            Target::Aarch64,
        );
        assert_eq!(disc["Vec4"]["fields"], json!({"len": "data"}));
    }
}
