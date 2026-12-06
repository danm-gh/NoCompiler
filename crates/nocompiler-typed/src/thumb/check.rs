//! Thumb-2 lowering and AAPCS32 obligations for the shared point checker.

use super::parse::{AddrMode, Cond, Func, Instr, Program, ShiftKind};
use crate::cfg::check_points;
use crate::check::{CheckError, Rule};
use crate::formula::Formula;
use crate::lin::{Lin, Names, Var};
use crate::point::{
    Point, check_bindings, check_facts, intersect_facts, intersect_slots, slots_after_write,
};
use crate::presburger;
use crate::sig::{self, CapKind, Scope, Sig};
use crate::syntax::{Annot, FnKind, Mode, SInv};
use crate::target::Target;
use crate::transfer::{Access, AddSub, Operand, branch};
use std::collections::{BTreeMap, BTreeSet};

const WORD: i128 = 1 << 32;
const SP: u8 = 13;
const LR: u8 = 14;
const PRESERVED: [u8; 9] = [4, 5, 6, 7, 8, 9, 10, 11, SP];

pub type Ty = Point<BTreeMap<u8, Lin>, Formula, BTreeMap<i128, Lin>, (), Extension>;

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Extension {
    pub flags: Option<Flags>,
    pub it: u8,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Flags {
    pub sub: bool,
    pub a: Lin,
    pub b: Lin,
}

pub struct Loop {
    pub head: usize,
    pub last: usize,
    pub variables: Vec<Var>,
    pub measure: Lin,
}

impl Loop {
    fn contains(&self, point: usize) -> bool {
        self.head <= point && point <= self.last
    }
}

struct Invariant {
    point: Ty,
    variables: Vec<Var>,
    measure: Option<Lin>,
    slots: Vec<(i128, Lin)>,
}

pub struct Function {
    pub name: String,
    pub sig: Sig,
    pub reg_var: Vec<(u8, Var)>,
    pub fresh: u32,
    pub types: Vec<Option<Ty>>,
    pub loops: Vec<Loop>,
    pub callees: Vec<String>,
    pub widths: Vec<u64>,
    pub uses_dsp: bool,
}

pub struct Report {
    pub functions: Vec<Function>,
    pub assumptions: Vec<Sig>,
    pub errors: Vec<(String, CheckError)>,
}

fn error(line: usize, rule: Rule, msg: impl Into<String>) -> CheckError {
    CheckError {
        line,
        rule,
        msg: msg.into(),
        callee: None,
    }
}

fn eq32(a: &Lin, b: &Lin) -> Formula {
    a.sub(b).map_or(Formula::False, |e| Formula::Dvd(WORD, e))
}

fn range(e: &Lin) -> Formula {
    Formula::unsigned_bounds(e, WORD).map_or(Formula::False, |bounds| Formula::and(bounds.into()))
}

fn write(point: &mut Ty, register: u8, value: Option<Lin>) {
    match value {
        Some(value) => {
            point.regs.insert(register, value);
        }
        None => {
            point.regs.remove(&register);
        }
    }
}

#[derive(Clone, Copy)]
struct Load {
    width: u8,
    align: u8,
    signed: bool,
}

const WORD_LOAD: Load = Load {
    width: 4,
    align: 4,
    signed: false,
};

struct Thumb<'a> {
    func: &'a Func,
    sig: &'a Sig,
    callees: &'a BTreeMap<String, Sig>,
    reg_var: &'a [(u8, Var)],
    sp: Lin,
    base_facts: Vec<Formula>,
    fresh: u32,
}

impl Thumb<'_> {
    fn entails(&self, state: &Ty, goal: &Formula) -> bool {
        let goal = goal.fold();
        presburger::entails(&state.facts, &goal, || {
            let mut facts = state.facts.clone();
            facts.extend_from_slice(&self.base_facts);
            facts
        })
    }

    fn edge(
        &self,
        source: &Ty,
        target: &Ty,
        from: usize,
        to: usize,
        loops: &[Loop],
    ) -> Result<(), CheckError> {
        let line = self.func.instrs[to].line;
        if source.extra.it != target.extra.it {
            return Err(error(line, Rule::Cfg, "IT state differs at the successor"));
        }
        let mut theta = BTreeMap::new();
        let mut infer = |need: &Lin, got: Option<&Lin>| {
            if let Some(v) = need.as_var()
                && !self.sig.params.contains(&v)
                && !self.reg_var.iter().any(|(_, kept)| *kept == v)
                && let Some(got) = got
            {
                theta.entry(v).or_insert_with(|| got.clone());
            }
        };
        for (r, value) in &target.regs {
            infer(value, source.regs.get(r));
        }
        for (slot, value) in &target.slots {
            infer(value, source.slots.get(slot));
        }
        if let (Some(got), Some(need)) = (&source.extra.flags, &target.extra.flags)
            && got.sub == need.sub
        {
            infer(&need.a, Some(&got.a));
            infer(&need.b, Some(&got.b));
        }
        let matches = |got: Option<&Lin>, need: &Lin| {
            got.zip(need.subst_all(&theta))
                .is_some_and(|(got, need)| self.entails(source, &eq32(got, &need)))
        };
        let equal = |got: &Lin, need: &Lin| self.entails(source, &eq32(got, need));
        let regs_ok = check_bindings(&source.regs, &target.regs, &theta, equal).is_ok();
        let slots_ok = check_bindings(&source.slots, &target.slots, &theta, equal).is_ok();
        let flags_ok = target.extra.flags.as_ref().is_none_or(|need| {
            source.extra.flags.as_ref().is_some_and(|got| {
                got.sub == need.sub
                    && matches(Some(&got.a), &need.a)
                    && matches(Some(&got.b), &need.b)
            })
        });
        let facts_ok = check_facts(&target.facts, &theta, |p| self.entails(source, p)).is_ok();
        if !(regs_ok && slots_ok && flags_ok && facts_ok) {
            return Err(error(
                line,
                Rule::LoopInv,
                "incoming state does not imply the successor type",
            ));
        }
        if from == usize::MAX {
            return Ok(());
        }
        if loops
            .iter()
            .any(|l| !l.contains(from) && l.contains(to) && to != l.head)
        {
            return Err(error(line, Rule::Cfg, "edge enters the middle of a loop"));
        }
        if from >= to {
            let header = loops
                .iter()
                .find(|l| l.head == to && l.contains(from))
                .ok_or_else(|| error(line, Rule::LoopInv, "back edge has no invariant"))?;
            let ok = header
                .measure
                .subst_all(&theta)
                .and_then(|after| Formula::lt(&after, &header.measure))
                .is_some_and(|f| self.entails(source, &f));
            if !ok || !self.entails(source, &Formula::Ge(header.measure.clone())) {
                return Err(error(
                    line,
                    Rule::LoopDecreases,
                    "loop measure must be nonnegative and decrease",
                ));
            }
        }
        for l in loops
            .iter()
            .filter(|l| l.contains(from) && l.contains(to) && (from < to || l.head < to))
        {
            let unchanged = l
                .measure
                .subst_all(&theta)
                .and_then(|after| Formula::eq(&after, &l.measure))
                .is_some_and(|f| self.entails(source, &f));
            if !unchanged {
                return Err(error(
                    line,
                    Rule::LoopDecreases,
                    "edge changes an enclosing loop measure",
                ));
            }
        }
        Ok(())
    }

    fn return_to_caller(
        &self,
        state: &Ty,
        lr: Option<&Lin>,
        line: usize,
    ) -> Result<(), CheckError> {
        if state.extra.it != 0 {
            return Err(error(
                line,
                Rule::Cfg,
                "return before the end of an IT block",
            ));
        }
        for &(r, v) in self.reg_var {
            let actual = if r == LR { lr } else { state.regs.get(&r) };
            if !actual.is_some_and(|actual| self.entails(state, &eq32(actual, &Lin::var(v)))) {
                return Err(error(
                    line,
                    Rule::RetPreserved,
                    format!("r{r} does not hold its entry value"),
                ));
            }
        }
        let subst = sig::bind_registers(&self.sig.out_vars, &self.sig.outs, |r| {
            state.regs.get(&r.0).cloned()
        });
        for (r, expr) in &self.sig.outs {
            let valid = state
                .regs
                .get(&r.0)
                .zip(expr.subst_all(&subst))
                .is_some_and(|(got, need)| self.entails(state, &eq32(got, &need)));
            if !valid {
                return Err(error(
                    line,
                    Rule::RetPreserved,
                    format!("r{} does not satisfy its output type", r.0),
                ));
            }
        }
        if self.sig.post.iter().any(|p| {
            !p.map_lin(&mut |e| e.subst_all(&subst))
                .is_some_and(|p| self.entails(state, &p))
        }) {
            return Err(error(
                line,
                Rule::RetPreserved,
                "postcondition does not follow",
            ));
        }
        Ok(())
    }

    fn local(&self, label: &str, line: usize) -> Result<usize, CheckError> {
        self.func
            .labels
            .get(label)
            .copied()
            .ok_or_else(|| error(line, Rule::Cfg, format!("branch to unknown label {label}")))
    }

    fn condition(&self, state: &Ty, cond: Cond) -> Option<Formula> {
        let fl = state.extra.flags.as_ref()?;
        if !fl.sub {
            return None;
        }
        let unsigned = self.entails(state, &range(&fl.a)) && self.entails(state, &range(&fl.b));
        let equality = || {
            if unsigned {
                Formula::eq(&fl.a, &fl.b).unwrap_or(Formula::False)
            } else {
                eq32(&fl.a, &fl.b)
            }
        };
        match cond {
            Cond::Eq => Some(equality()),
            Cond::Ne => Some(Formula::negate(equality())),
            Cond::Cs if unsigned => Formula::le(&fl.b, &fl.a),
            Cond::Cc if unsigned => Formula::lt(&fl.a, &fl.b),
            Cond::Hi if unsigned => Formula::lt(&fl.b, &fl.a),
            Cond::Ls if unsigned => Formula::le(&fl.a, &fl.b),
            _ => None,
        }
    }

    fn conditional(
        &self,
        state: &Ty,
        t: usize,
        f: usize,
        guard: Option<Formula>,
    ) -> Vec<(usize, Ty)> {
        let complement = guard.as_ref().map(|g| Formula::negate(g.clone()));
        branch(state, [(t, guard), (f, complement)], &[], |state, facts| {
            let mut point = state.clone();
            point.facts.splice(0..0, facts);
            Some(point)
        })
    }

    fn arithmetic(
        &self,
        state: &mut Ty,
        rd: Option<u8>,
        lhs: Operand<u8>,
        rhs: Operand<u8>,
        sub: bool,
        flags: bool,
    ) -> Result<(), CheckError> {
        let op = AddSub {
            lhs,
            rhs,
            subtract: sub,
        };
        let value = op
            .evaluate(|r| state.regs.get(&r).cloned())
            .map_err(|_| error(0, Rule::Syntax, "overflow in an integer expression"))?;
        if flags {
            state.extra.flags = value.as_ref().map(|a| Flags {
                sub,
                a: a.lhs.clone(),
                b: a.rhs.clone(),
            });
        }
        if let Some(rd) = rd {
            if value.is_none() && rd != SP {
                self.fresh_word(state, rd, WORD);
            } else {
                write(state, rd, value.map(|v| v.value));
            }
        }
        Ok(())
    }

    fn fresh_at(&self, state: &Ty) -> u32 {
        let mut vars = BTreeSet::new();
        for expr in state.regs.values().chain(state.slots.values()) {
            vars.extend(expr.vars());
        }
        for fact in &state.facts {
            fact.vars(&mut vars);
        }
        if let Some(flags) = &state.extra.flags {
            vars.extend(flags.a.vars());
            vars.extend(flags.b.vars());
        }
        self.fresh.max(vars.last().map_or(1, |v| v.0 + 1))
    }

    fn fresh_word(&self, state: &mut Ty, rd: u8, bound: i128) {
        let next = self.fresh_at(state);
        let value = Lin::var(Var(next));
        state
            .facts
            .splice(0..0, Formula::unsigned_bounds(&value, bound).unwrap());
        write(state, rd, Some(value));
    }

    fn address(&self, state: &Ty, mode: &AddrMode) -> Option<(Lin, Option<(u8, Lin)>)> {
        let reg = |r: &u8| state.regs.get(r);
        match mode {
            AddrMode::Offset { rn, imm } => Some((reg(rn)?.add_const(*imm as i128)?, None)),
            AddrMode::PreIndex { rn, imm } => {
                let addr = reg(rn)?.add_const(*imm as i128)?;
                Some((addr.clone(), Some((*rn, addr))))
            }
            AddrMode::PostIndex { rn, imm } => {
                let addr = reg(rn)?.clone();
                let after = addr.add_const(*imm as i128)?;
                Some((addr, Some((*rn, after))))
            }
            AddrMode::RegOffset { rn, rm, shift } => {
                Some((reg(rn)?.add(&reg(rm)?.scale(1i128 << shift)?)?, None))
            }
        }
    }

    fn stack_offset(&self, addr: &Lin, width: i128, align: i128) -> Option<i128> {
        let offset = addr.sub(&self.sp)?.as_const()?;
        (-self.sig.stack <= offset && offset.checked_add(width)? <= 0 && offset % align == 0)
            .then_some(offset)
    }

    fn covering_cap(&self, state: &Ty, addr: &Lin, width: i128, write: bool) -> bool {
        let access = Access {
            address: addr,
            width,
        };
        self.sig.borrow.iter().any(|cap| match &cap.kind {
            CapKind::Bytes {
                base, len, mode, ..
            } if !write || *mode == Mode::Rw => access
                .within(base, len)
                .is_some_and(|goal| self.entails(state, &goal)),
            _ => false,
        })
    }

    fn access(
        &self,
        state: &Ty,
        addr: &Lin,
        width: i128,
        align: i128,
        write: bool,
        line: usize,
    ) -> Result<bool, CheckError> {
        if !self.entails(state, &Formula::Dvd(align, addr.clone())) {
            return Err(error(
                line,
                Rule::MemBounds,
                "memory access is not naturally aligned",
            ));
        }
        let cap = self.covering_cap(state, addr, width, write);
        let stack_base = self.sp.add_const(-self.sig.stack);
        let access = Access {
            address: addr,
            width,
        };
        if cap
            || stack_base
                .and_then(|base| access.within(&base, &Lin::konst(self.sig.stack)))
                .is_some_and(|goal| self.entails(state, &goal))
        {
            Ok(cap)
        } else {
            Err(error(
                line,
                Rule::MemBounds,
                "memory access exceeds stack and capability bounds",
            ))
        }
    }

    fn load(
        &self,
        state: &mut Ty,
        rd: u8,
        addr: &Lin,
        op: Load,
        line: usize,
    ) -> Result<(), CheckError> {
        let Load {
            width,
            align,
            signed,
        } = op;
        if rd >= SP && rd != LR {
            return Err(error(
                line,
                Rule::StackShape,
                "load cannot directly write sp or pc",
            ));
        }
        self.access(state, addr, width.into(), align.into(), false, line)?;
        if let Some(value) = self
            .stack_offset(addr, 4, 4)
            .and_then(|off| state.slots.get(&off))
            .filter(|_| width == 4)
            .cloned()
        {
            write(state, rd, Some(value));
        } else {
            self.fresh_word(state, rd, if signed { WORD } else { 1i128 << (8 * width) });
        }
        Ok(())
    }

    fn store(
        &self,
        state: &mut Ty,
        value: Option<Lin>,
        addr: &Lin,
        width: u8,
        align: u8,
        line: usize,
    ) -> Result<(), CheckError> {
        if !self.access(state, addr, width.into(), align.into(), true, line)? {
            let offset = self.stack_offset(addr, width.into(), align.into());
            state.slots = slots_after_write(
                &state.slots,
                offset,
                width.into(),
                4,
                value.filter(|_| offset.is_some_and(|n| n % 4 == 0)),
            );
        }
        Ok(())
    }

    fn call(&self, source: &Ty, name: &str, line: usize) -> Result<Ty, CheckError> {
        let callee = self.callees.get(name).ok_or_else(|| {
            let mut err = error(
                line,
                Rule::CallSig,
                format!("no checked Thumb callee {name}"),
            );
            err.callee = Some(name.into());
            err
        })?;
        if source.extra.it != 0 {
            return Err(error(line, Rule::Cfg, "call before the end of an IT block"));
        }
        let current_sp = source
            .regs
            .get(&SP)
            .ok_or_else(|| error(line, Rule::StackShape, "call has unknown sp"))?;
        let in_frame = self.sp.add_const(-self.sig.stack).and_then(|base| {
            let start = current_sp.add_const(-callee.stack)?;
            Access {
                address: &start,
                width: callee.stack,
            }
            .within(&base, &Lin::konst(self.sig.stack))
        });
        if !self.entails(source, &Formula::Dvd(8, current_sp.clone()))
            || !in_frame.is_some_and(|f| self.entails(source, &f))
        {
            return Err(error(
                line,
                Rule::StackShape,
                "callee needs aligned sp and enough stack",
            ));
        }
        let mut subst = sig::bind_registers(&callee.params, &callee.ins, |r| {
            source.regs.get(&r.0).cloned()
        });
        let instantiate = |p: &Formula| p.map_lin(&mut |e| e.subst_all(&subst));
        if !callee.params.iter().all(|v| subst.contains_key(v))
            || !callee.ins.iter().all(|(r, expr)| {
                source
                    .regs
                    .get(&r.0)
                    .zip(expr.subst_all(&subst))
                    .is_some_and(|(got, need)| self.entails(source, &eq32(got, &need)))
            })
            || !callee
                .pre
                .iter()
                .all(|p| instantiate(p).is_some_and(|p| self.entails(source, &p)))
        {
            return Err(error(
                line,
                Rule::CallSig,
                "callee input contract does not follow",
            ));
        }
        let mut regions = Vec::new();
        for region in &callee.borrow {
            let Some(CapKind::Bytes {
                base, len, mode, ..
            }) = region.kind.subst(&subst)
            else {
                return Err(error(
                    line,
                    Rule::CallSig,
                    "callee capability substitution failed",
                ));
            };
            let end = base.add(&len).ok_or_else(|| {
                error(line, Rule::MemBounds, "callee capability endpoint overflow")
            })?;
            let fits_word = Formula::le(&end, &Lin::konst(WORD)).unwrap_or(Formula::False);
            let granted = self.sig.borrow.iter().any(|cap| match &cap.kind {
                CapKind::Bytes {
                    base: lo,
                    len: size,
                    mode: grant,
                    ..
                } if mode == Mode::Ro || *grant == Mode::Rw => Formula::le(lo, &base)
                    .zip(lo.add(size).and_then(|hi| Formula::le(&end, &hi)))
                    .is_some_and(|(lo, hi)| self.entails(source, &lo) && self.entails(source, &hi)),
                _ => false,
            });
            if !self.entails(source, &Formula::Ge(base.clone()))
                || !self.entails(source, &Formula::Ge(len))
                || !self.entails(source, &fits_word)
                || !granted
            {
                return Err(error(
                    line,
                    Rule::MemBounds,
                    "callee borrows an ungranted byte range",
                ));
            }
            regions.push((base, end, mode));
        }
        for (i, (base, end, mode)) in regions.iter().enumerate() {
            for (other_base, other_end, other_mode) in &regions[i + 1..] {
                if (*mode == Mode::Rw || *other_mode == Mode::Rw)
                    && !Formula::le(end, other_base).is_some_and(|f| self.entails(source, &f))
                    && !Formula::le(other_end, base).is_some_and(|f| self.entails(source, &f))
                {
                    return Err(error(
                        line,
                        Rule::MemBounds,
                        "callee borrow ranges may overlap",
                    ));
                }
            }
        }
        let fresh = self.fresh_at(source);
        subst.extend(
            callee
                .out_vars
                .iter()
                .enumerate()
                .map(|(i, v)| (*v, Lin::var(Var(fresh + i as u32)))),
        );
        let mut out = source.clone();
        out.regs.retain(|r, _| PRESERVED.contains(r));
        for (reg, expr) in &callee.outs {
            let expr = expr
                .subst_all(&subst)
                .ok_or_else(|| error(line, Rule::CallSig, "callee output substitution overflow"))?;
            out.regs.insert(reg.0, expr);
        }
        let post: Option<Vec<_>> = callee
            .post
            .iter()
            .map(|p| p.map_lin(&mut |e| e.subst_all(&subst)))
            .collect();
        out.facts.insert(
            0,
            Formula::and(post.ok_or_else(|| {
                error(
                    line,
                    Rule::CallSig,
                    "callee postcondition substitution overflow",
                )
            })?),
        );
        out.extra.flags = None;
        out.slots.retain(|off, _| {
            self.sp
                .add_const(*off)
                .and_then(|addr| Formula::le(current_sp, &addr))
                .is_some_and(|f| self.entails(source, &f))
        });
        Ok(out)
    }

    fn step(&self, k: usize, state: Ty) -> Result<Vec<(usize, Ty)>, CheckError> {
        let it = state.extra.it;
        if it == 0 {
            return self.step_body(k, state, false);
        }
        let advance = if it & 7 == 0 {
            0
        } else {
            (it & 0xe0) | ((it << 1) & 0x1f)
        };
        let cond = Cond::from_u8(it >> 4).ok_or_else(|| {
            error(
                self.func.instrs[k].line,
                Rule::Profile,
                "invalid IT condition",
            )
        })?;
        if matches!(self.func.instrs[k].instr, Instr::It { .. }) {
            return Err(error(
                self.func.instrs[k].line,
                Rule::Profile,
                "nested IT block",
            ));
        }
        let ins = &self.func.instrs[k].instr;
        if matches!(ins, Instr::Cbz { .. })
            || advance != 0
                && matches!(
                    ins,
                    Instr::B { .. }
                        | Instr::BCond { .. }
                        | Instr::Bx { .. }
                        | Instr::Bl { .. }
                        | Instr::Pop { pop_pc: true, .. }
                )
        {
            return Err(error(
                self.func.instrs[k].line,
                Rule::Profile,
                "branch is not valid at this IT position",
            ));
        }
        if let Instr::Bx {
            cond: Some(explicit),
            ..
        } = self.func.instrs[k].instr
            && explicit != cond
        {
            return Err(error(
                self.func.instrs[k].line,
                Rule::Profile,
                "branch condition disagrees with IT",
            ));
        }
        let guard = self.condition(&state, cond);
        let mut result = self.conditional(&state, k, k + 1, guard);
        let (next, mut skipped) = result.pop().unwrap();
        let (_, mut taken) = result.pop().unwrap();
        skipped.extra.it = advance;
        taken.extra.it = advance;
        let mut result = self.step_body(k, taken, true)?;
        for (_, point) in &mut result {
            point.extra.flags = None;
        }
        result.push((next, skipped));
        Ok(result)
    }

    fn step_body(
        &self,
        k: usize,
        mut state: Ty,
        predicated: bool,
    ) -> Result<Vec<(usize, Ty)>, CheckError> {
        use Operand::{Immediate, Register, ScaledRegister};
        let p = &self.func.instrs[k];
        let line = p.line;
        let next = k + 1;
        let old_sp = state.regs.get(&SP).cloned();
        match &p.instr {
            Instr::It { it_state, .. } => state.extra.it = *it_state,
            Instr::Load {
                rt,
                width,
                align,
                signed,
                mode,
            } => {
                let (addr, update) = self.address(&state, mode).ok_or_else(|| {
                    error(line, Rule::MemBounds, "load address has no symbolic value")
                })?;
                if update.as_ref().is_some_and(|(reg, _)| reg == rt) {
                    return Err(error(
                        line,
                        Rule::Profile,
                        "load destination aliases writeback base",
                    ));
                }
                self.load(
                    &mut state,
                    *rt,
                    &addr,
                    Load {
                        width: *width,
                        align: *align,
                        signed: *signed,
                    },
                    line,
                )?;
                if let Some((reg, value)) = update {
                    write(&mut state, reg, Some(value));
                }
            }
            Instr::Store {
                rt,
                width,
                align,
                mode,
            } => {
                let (addr, update) = self.address(&state, mode).ok_or_else(|| {
                    error(line, Rule::MemBounds, "store address has no symbolic value")
                })?;
                if update.as_ref().is_some_and(|(reg, _)| reg == rt) {
                    return Err(error(
                        line,
                        Rule::Profile,
                        "store source aliases writeback base",
                    ));
                }
                let value = state.regs.get(rt).cloned();
                self.store(&mut state, value, &addr, *width, *align, line)?;
                if let Some((reg, value)) = update {
                    write(&mut state, reg, Some(value));
                }
            }
            Instr::Ldrd { rt, rt2, mode } | Instr::Strd { rt, rt2, mode } => {
                let is_load = matches!(p.instr, Instr::Ldrd { .. });
                let (addr, update) = self.address(&state, mode).ok_or_else(|| {
                    error(
                        line,
                        Rule::MemBounds,
                        "paired access has no symbolic address",
                    )
                })?;
                if is_load && rt == rt2 || update.as_ref().is_some_and(|(r, _)| r == rt || r == rt2)
                {
                    return Err(error(
                        line,
                        Rule::Profile,
                        "aliased paired transfer registers",
                    ));
                }
                let second = addr
                    .add_const(4)
                    .ok_or_else(|| error(line, Rule::MemBounds, "paired address overflow"))?;
                for (&rd, addr) in [(rt, &addr), (rt2, &second)] {
                    if is_load {
                        self.load(&mut state, rd, addr, WORD_LOAD, line)?;
                    } else {
                        let value = state.regs.get(&rd).cloned();
                        self.store(&mut state, value, addr, 4, 4, line)?;
                    }
                }
                if let Some((reg, value)) = update {
                    write(&mut state, reg, Some(value));
                }
            }
            Instr::Push { regs } => {
                if regs.contains(&SP) {
                    return Err(error(line, Rule::Profile, "push cannot include sp"));
                }
                let sp = old_sp
                    .as_ref()
                    .and_then(|sp| sp.add_const(-4 * regs.len() as i128))
                    .ok_or_else(|| error(line, Rule::StackShape, "push has no known sp"))?;
                for (i, reg) in regs.iter().enumerate() {
                    let addr = sp
                        .add_const(4 * i as i128)
                        .ok_or_else(|| error(line, Rule::StackShape, "push address overflow"))?;
                    let value = state.regs.get(reg).cloned();
                    self.store(&mut state, value, &addr, 4, 4, line)?;
                }
                write(&mut state, SP, Some(sp));
            }
            Instr::Pop { regs, pop_pc } => {
                if regs.contains(&SP) || *pop_pc && regs.contains(&LR) {
                    return Err(error(line, Rule::Profile, "invalid pop register list"));
                }
                let sp = old_sp
                    .as_ref()
                    .ok_or_else(|| error(line, Rule::StackShape, "pop has no known sp"))?;
                for (i, reg) in regs.iter().enumerate() {
                    let addr = sp
                        .add_const(4 * i as i128)
                        .ok_or_else(|| error(line, Rule::StackShape, "pop address overflow"))?;
                    self.load(&mut state, *reg, &addr, WORD_LOAD, line)?;
                }
                if *pop_pc {
                    let addr = sp
                        .add_const(4 * regs.len() as i128)
                        .ok_or_else(|| error(line, Rule::StackShape, "pop address overflow"))?;
                    self.access(&state, &addr, 4, 4, false, line)?;
                    let link = self
                        .stack_offset(&addr, 4, 4)
                        .and_then(|off| state.slots.get(&off))
                        .cloned();
                    let sp = addr
                        .add_const(4)
                        .ok_or_else(|| error(line, Rule::StackShape, "pop sp overflow"))?;
                    write(&mut state, SP, Some(sp));
                    self.return_to_caller(&state, link.as_ref(), line)?;
                    return Ok(Vec::new());
                }
                let sp = sp
                    .add_const(4 * regs.len() as i128)
                    .ok_or_else(|| error(line, Rule::StackShape, "pop sp overflow"))?;
                write(&mut state, SP, Some(sp));
            }
            Instr::Nop => {}
            Instr::MovImm { rd, imm, set_flags } => {
                write(&mut state, *rd, Some(Lin::konst(*imm as i128)));
                if *set_flags {
                    state.extra.flags = None;
                }
            }
            Instr::MovReg { rd, rm, set_flags } => {
                let value = state.regs.get(rm).cloned();
                if value.is_none() && *rd != SP {
                    self.fresh_word(&mut state, *rd, WORD);
                } else {
                    write(&mut state, *rd, value);
                }
                if *set_flags {
                    state.extra.flags = None;
                }
            }
            Instr::Movw { rd, imm } => write(&mut state, *rd, Some(Lin::konst(*imm as i128))),
            Instr::Movt { rd, imm } => {
                let value = state
                    .regs
                    .get(rd)
                    .and_then(Lin::as_const)
                    .map(|lo| Lin::konst((lo & 0xffff) | ((*imm as i128) << 16)));
                write(&mut state, *rd, value);
            }
            Instr::AddImm {
                rd,
                rn,
                imm,
                set_flags,
            }
            | Instr::SubImm {
                rd,
                rn,
                imm,
                set_flags,
            } => {
                let sub = matches!(p.instr, Instr::SubImm { .. });
                self.arithmetic(
                    &mut state,
                    Some(*rd),
                    Register(*rn),
                    Immediate(*imm as i128),
                    sub,
                    *set_flags,
                )?;
            }
            Instr::AddReg {
                rd,
                rn,
                rm,
                shift,
                set_flags,
            }
            | Instr::SubReg {
                rd,
                rn,
                rm,
                shift,
                set_flags,
            } => {
                let sub = matches!(p.instr, Instr::SubReg { .. });
                let operand = match shift {
                    None => Register(*rm),
                    Some((ShiftKind::Lsl, shift)) => ScaledRegister(*rm, 1i128 << shift),
                    _ => {
                        return Err(error(
                            line,
                            Rule::Profile,
                            "unsupported shifted arithmetic operand",
                        ));
                    }
                };
                self.arithmetic(
                    &mut state,
                    Some(*rd),
                    Register(*rn),
                    operand,
                    sub,
                    *set_flags,
                )?;
            }
            Instr::RsbImm {
                rd,
                rn,
                imm,
                set_flags,
            } => {
                self.arithmetic(
                    &mut state,
                    Some(*rd),
                    Immediate(*imm as i128),
                    Register(*rn),
                    true,
                    *set_flags,
                )?;
            }
            Instr::CmpImm { rn, imm } | Instr::CmnImm { rn, imm } => {
                let sub = matches!(p.instr, Instr::CmpImm { .. });
                self.arithmetic(
                    &mut state,
                    None,
                    Register(*rn),
                    Immediate(*imm as i128),
                    sub,
                    true,
                )?;
            }
            Instr::CmpReg { rn, rm } | Instr::CmnReg { rn, rm } => {
                let sub = matches!(p.instr, Instr::CmpReg { .. });
                self.arithmetic(&mut state, None, Register(*rn), Register(*rm), sub, true)?;
            }
            Instr::PureOp {
                rd,
                set_flags,
                lsl_imm,
                ..
            } => {
                let value = lsl_imm
                    .as_ref()
                    .and_then(|(r, shift)| state.regs.get(r)?.scale(1i128 << shift));
                if value.is_none() && *rd != SP {
                    self.fresh_word(&mut state, *rd, WORD);
                } else {
                    write(&mut state, *rd, value);
                }
                if *set_flags {
                    state.extra.flags = None;
                }
            }
            Instr::TestFlags => state.extra.flags = None,
            Instr::B { target } => return Ok(vec![(self.local(target, line)?, state)]),
            Instr::BCond { cond, target } => {
                let target = self.local(target, line)?;
                return Ok(self.conditional(&state, target, next, self.condition(&state, *cond)));
            }
            Instr::Cbz { nz, rn, target } => {
                let target = self.local(target, line)?;
                let guard = state.regs.get(rn).map(|e| {
                    let z = Formula::Dvd(WORD, e.clone());
                    if *nz { Formula::negate(z) } else { z }
                });
                return Ok(self.conditional(&state, target, next, guard));
            }
            Instr::Bl { target } => {
                state = self.call(&state, target, line)?;
            }
            Instr::Bx { rm, cond } if *rm == LR && (cond.is_none() || predicated) => {
                self.return_to_caller(&state, state.regs.get(rm), line)?;
                return Ok(Vec::new());
            }
            _ => {
                return Err(error(
                    line,
                    Rule::Profile,
                    "instruction is outside the supported Thumb transfer",
                ));
            }
        }
        let Some(sp) = state.regs.get(&SP) else {
            return Err(error(line, Rule::StackShape, "sp lost its symbolic value"));
        };
        if Some(sp) != old_sp.as_ref() && !self.entails(&state, &Formula::Dvd(4, sp.clone())) {
            return Err(error(
                line,
                Rule::StackShape,
                "sp is not provably 4-byte aligned",
            ));
        }
        Ok(vec![(next, state)])
    }
}

fn join(mut states: Vec<Ty>, line: usize) -> Result<Option<Ty>, CheckError> {
    let Some(first) = states.pop() else {
        return Ok(None);
    };
    if states.iter().any(|point| point.extra.it != first.extra.it) {
        return Err(error(
            line,
            Rule::Cfg,
            "incoming points disagree about IT state",
        ));
    }
    let mut out = first.clone();
    out.regs
        .retain(|r, e| states.iter().all(|s| s.regs.get(r) == Some(e)));
    out.facts = intersect_facts(
        &first.facts,
        states.iter().map(|s| s.facts.as_slice()),
        |f| f,
    );
    out.slots = intersect_slots(&first.slots, states.iter().map(|s| &s.slots));
    if states.iter().any(|s| s.extra.flags != out.extra.flags) {
        out.extra.flags = None;
    }
    Ok(Some(out))
}

fn resolve_invariant(
    annotation: &SInv,
    sig: &Sig,
    reg_var: &[(u8, Var)],
    names: &mut Names,
    line: usize,
) -> Result<Invariant, CheckError> {
    let err = |message: String| error(line, Rule::LoopInv, message);
    let mut scope: Scope = sig
        .src_names
        .iter()
        .map(|(v, name)| (name.clone(), *v))
        .collect();
    let mut variables = Vec::new();
    for name in &annotation.vars {
        let var = names.fresh(name);
        variables.push(var);
        scope.insert(name.clone(), var);
    }
    let mut point = Ty::default();
    point
        .regs
        .extend(reg_var.iter().map(|(r, v)| (*r, Lin::var(*v))));
    let mut value = |reg: &crate::syntax::SRegTy| -> Result<Lin, CheckError> {
        if let Some(expr) = &reg.expr {
            sig::lin(expr, &scope).map_err(&err)
        } else {
            let var = names.fresh(Target::Thumb.reg_name(reg.reg));
            variables.push(var);
            Ok(Lin::var(var))
        }
    };
    for reg in &annotation.regs {
        let expr = value(reg)?;
        if let Some(kind) = reg.range {
            point.facts.push(sig::range_fact(kind, &expr));
        }
        point.regs.insert(reg.reg.0, expr);
    }
    let mut slots = Vec::new();
    for (offset, width, reg) in &annotation.slots {
        if *width != 4 || offset % 4 != 0 {
            return Err(err("Thumb annotations require aligned 4-byte slots".into()));
        }
        let expr = value(reg)?;
        if let Some(kind) = reg.range {
            point.facts.push(sig::range_fact(kind, &expr));
        }
        slots.push((*offset, expr));
    }
    for fact in &annotation.wher {
        point.facts.push(sig::formula(fact, &scope).map_err(&err)?);
    }
    let measure = annotation
        .decreases
        .as_ref()
        .map(|m| sig::lin(m, &scope).map_err(&err))
        .transpose()?;
    Ok(Invariant {
        point,
        variables,
        measure,
        slots,
    })
}

fn loops(func: &Func, invariants: &BTreeMap<usize, Invariant>) -> Result<Vec<Loop>, CheckError> {
    let mut ends: BTreeMap<usize, usize> = BTreeMap::new();
    for (k, p) in func.instrs.iter().enumerate() {
        let target = match &p.instr {
            Instr::B { target } | Instr::BCond { target, .. } | Instr::Cbz { target, .. } => target,
            _ => continue,
        };
        if let Some(&to) = func.labels.get(target)
            && to <= k
        {
            ends.insert(to, k);
        }
    }
    let loops: Vec<_> = ends
        .into_iter()
        .map(|(head, last)| {
            let inv = invariants
                .get(&head)
                .filter(|inv| inv.measure.is_some())
                .ok_or_else(|| {
                    error(
                        func.instrs[head].line,
                        Rule::LoopInv,
                        "loop requires an invariant and decreases clause",
                    )
                })?;
            Ok(Loop {
                head,
                last,
                variables: inv.variables.clone(),
                measure: inv.measure.clone().unwrap(),
            })
        })
        .collect::<Result<_, CheckError>>()?;
    for (i, l) in loops.iter().enumerate() {
        if loops[i + 1..]
            .iter()
            .any(|inner| l.contains(inner.head) && !l.contains(inner.last))
        {
            return Err(error(
                func.instrs[l.head].line,
                Rule::Cfg,
                "loop spans overlap",
            ));
        }
    }
    Ok(loops)
}

fn dependencies(func: &Func) -> Vec<String> {
    let mut names = Vec::new();
    for instruction in &func.instrs {
        if let Instr::Bl { target } = &instruction.instr
            && !names.contains(target)
        {
            names.push(target.clone());
        }
    }
    names
}

fn function(
    func: &Func,
    sig: Sig,
    names: &mut Names,
    callees: &BTreeMap<String, Sig>,
) -> Result<Function, CheckError> {
    if func.instrs.is_empty() {
        return Err(error(func.line, Rule::Cfg, "empty Thumb function"));
    }
    if sig.partial || !sig.take.is_empty() || !sig.give.is_empty() || sig.borrow.iter().any(|b|
        b.guard != Formula::True || b.out_fields.as_ref().is_some_and(|fs| !fs.is_empty()) ||
        !matches!(&b.kind, CapKind::Bytes { heap: false, fields, u8s, .. } if fields.is_empty() && u8s.is_empty()))
    {
        return Err(error(sig.line, Rule::Sig, "unsupported Thumb signature capabilities or partiality"));
    }
    let reg_var: Vec<_> = [LR]
        .into_iter()
        .chain(PRESERVED)
        .map(|r| (r, names.fresh(Target::Thumb.reg_name(crate::isa::Reg(r)))))
        .collect();
    let sp = Lin::var(reg_var.last().unwrap().1);
    let lr = Lin::var(reg_var[0].1);
    let mut base_facts = vec![
        Formula::le(&Lin::konst(sig.stack), &sp).unwrap(),
        range(&sp),
        range(&lr),
        Formula::Dvd(8, sp.clone()),
    ];
    for cap in &sig.borrow {
        if let CapKind::Bytes { base, len, .. } = &cap.kind {
            base_facts.push(Formula::Ge(base.clone()));
            base_facts.push(Formula::Ge(len.clone()));
            base_facts.push(
                Formula::le(&base.add(len).unwrap_or_default(), &Lin::konst(WORD))
                    .unwrap_or(Formula::False),
            );
        }
    }
    let mut entry = Ty {
        facts: sig.pre.clone(),
        ..Default::default()
    };
    entry
        .regs
        .extend(reg_var.iter().map(|(r, v)| (*r, Lin::var(*v))));
    for (r, value) in &sig.ins {
        if let Some(kept) = entry.regs.get(&r.0) {
            entry.facts.push(eq32(kept, value));
        } else {
            entry.regs.insert(r.0, value.clone());
        }
    }
    let mut invariants = BTreeMap::new();
    for (k, p) in func.instrs.iter().enumerate() {
        for (line, ann) in &p.annots {
            if let Annot::Inv(ann) = ann {
                if invariants.contains_key(&k) {
                    return Err(error(*line, Rule::LoopInv, "duplicate invariant at point"));
                }
                invariants.insert(k, resolve_invariant(ann, &sig, &reg_var, names, *line)?);
            }
        }
    }
    let loops = loops(func, &invariants)?;
    let mut ctx = Thumb {
        fresh: names.len() as u32,
        func,
        sig: &sig,
        callees,
        reg_var: &reg_var,
        sp,
        base_facts,
    };
    let n = func.instrs.len();
    let mut types = vec![None; n];
    let mut backwards = Vec::new();
    check_points(
        &mut ctx,
        0..n,
        n,
        (usize::MAX, entry),
        |ck, k, incoming| {
            let line = func.instrs[k].line;
            let Some(mut ty) = join(
                incoming.iter().map(|(_, state)| state.clone()).collect(),
                line,
            )?
            else {
                return Ok(Vec::new());
            };
            if let Some(inv) = invariants.get(&k) {
                ty = inv.point.clone();
                if !inv.slots.is_empty() {
                    let delta = ty
                        .regs
                        .get(&SP)
                        .and_then(|sp| sp.sub(&ck.sp)?.as_const())
                        .ok_or_else(|| {
                            error(
                                line,
                                Rule::LoopInv,
                                "invariant stack slots require a known sp offset",
                            )
                        })?;
                    for (off, value) in &inv.slots {
                        let entry_rel = delta.checked_add(*off).ok_or_else(|| {
                            error(line, Rule::LoopInv, "invariant slot offset overflow")
                        })?;
                        ty.slots.insert(entry_rel, value.clone());
                    }
                }
            }
            for (from, point) in &incoming {
                ck.edge(point, &ty, *from, k, &loops)?;
            }
            types[k] = Some(ty.clone());
            Ok(ck
                .step(k, ty)?
                .into_iter()
                .map(|(to, ty)| (to, (k, ty)))
                .collect())
        },
        |_, k, to, edge| {
            if to >= n {
                return Err(error(
                    func.instrs[k].line,
                    Rule::Cfg,
                    "control falls off the end of the function",
                ));
            }
            if to <= k {
                backwards.push((k, to, edge.1));
                Ok(None)
            } else {
                Ok(Some(edge))
            }
        },
    )?;
    for (from, to, source) in backwards {
        let target = types[to].as_ref().ok_or_else(|| {
            error(
                func.instrs[to].line,
                Rule::LoopInv,
                "back edge has no checked target",
            )
        })?;
        ctx.edge(&source, target, from, to, &loops)?;
    }
    Ok(Function {
        name: func.name.clone(),
        sig,
        reg_var,
        fresh: names.len() as u32,
        types,
        loops,
        callees: dependencies(func),
        widths: func
            .instrs
            .iter()
            .map(|i| i.instr.estimated_width())
            .collect(),
        uses_dsp: func.instrs.iter().any(|i| i.instr.is_dsp()),
    })
}

pub fn check_program(program: &Program) -> Report {
    let mut names = Names::default();
    let mut signatures = BTreeMap::new();
    let mut report = Report {
        functions: Vec::new(),
        assumptions: Vec::new(),
        errors: Vec::new(),
    };
    for (annot, line) in &program.sigs {
        match sig::resolve_for(annot, *line, &mut names, &BTreeMap::new(), Target::Thumb) {
            Ok(sig) => {
                let name = sig.name.clone();
                if signatures.insert(name.clone(), sig).is_some() {
                    report
                        .errors
                        .push((name, error(*line, Rule::Sig, "duplicate signature")));
                }
            }
            Err(msg) => report
                .errors
                .push((String::new(), error(*line, Rule::Sig, msg))),
        }
    }
    let functions: BTreeMap<_, _> = program.funcs.iter().map(|f| (f.name.as_str(), f)).collect();
    let names_in_order: Vec<_> = program.funcs.iter().map(|f| f.name.as_str()).collect();
    let (order, cyclic) = crate::cfg::callee_order(&names_in_order, |f| dependencies(functions[f]));
    for name in cyclic {
        report.errors.push((
            name.into(),
            error(
                functions[name].line,
                Rule::Cfg,
                "recursive Thumb call graph",
            ),
        ));
    }
    let mut checked = BTreeMap::new();
    for name in order {
        let func = functions[name];
        let Some(sig) = signatures.remove(name) else {
            report.errors.push((
                name.into(),
                error(func.line, Rule::Sig, "function has no signature"),
            ));
            continue;
        };
        if sig.kind != FnKind::Safe {
            report.assumptions.push(sig);
        } else {
            match function(func, sig, &mut names, &checked) {
                Ok(function) => {
                    checked.insert(name.into(), function.sig.clone());
                    report.functions.push(function);
                }
                Err(e) => report.errors.push((name.into(), e)),
            }
        }
    }
    report
        .assumptions
        .extend(signatures.into_values().filter(|s| s.kind != FnKind::Safe));
    report
}
