//! Forward typed abstract interpreter for ARMv7E-M / Thumb-2 safe functions.
//!
//! Tracks 32-bit modular register expressions (`int32(e)`), Presburger facts, 32-bit NZCV flags
//! (`Flags32`), static ITSTATE (`u8`), 4-byte aligned stack slots (`slots4`), and loop invariants
//! with termination measures. Every recorded point state exports directly to `NoCompiler.Armv7em.Fn`
//! for independent Lean kernel verification (`Armv7em.Fn.check_sound`).

use super::parse::{AddrMode, Cond, Func, Instr, Program, ShiftKind};
use crate::check::{CheckError, Rule};
use crate::formula::Formula;
use crate::lin::{Lin, Names, Var};
use crate::presburger::{Verdict, prove};
use crate::sig::{self, CapKind, Scope, Sig};
use crate::syntax::{Annot, FnKind, Mode, SInv};
use crate::target::Target;
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::time::Instant;

pub const TWO32: i128 = 1i128 << 32;
pub const PRESERVED: [u8; 9] = [4, 5, 6, 7, 8, 9, 10, 11, 13];

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Flags32 {
    pub sub: bool,
    pub a: Lin,
    pub b: Lin,
}

#[derive(Clone, Debug, Default)]
pub struct Ty {
    pub regs: Vec<(u8, Lin)>,
    pub facts: Vec<Formula>,
    pub flags: Option<Flags32>,
    pub it: u8,
    pub slots4: Vec<(i64, Lin)>,
}

impl Ty {
    pub fn reg(&self, r: u8) -> Option<&Lin> {
        self.regs.iter().find(|(k, _)| *k == r).map(|(_, e)| e)
    }

    pub fn set_reg(&mut self, r: u8, e: Lin) {
        self.regs.retain(|(k, _)| *k != r);
        self.regs.push((r, e));
    }

    pub fn drop_reg(&mut self, r: u8) {
        self.regs.retain(|(k, _)| *k != r);
    }

    pub fn add_fact(&mut self, f: Formula) {
        let f = f.fold();
        if f != Formula::True && !self.facts.contains(&f) {
            self.facts.push(f);
        }
    }

    pub fn set_slot4(&mut self, off: i64, e: Lin) {
        self.slots4.retain(|(c, _)| *c + 4 <= off || off + 4 <= *c);
        self.slots4.push((off, e));
    }

    pub fn kill_slots(&mut self, lo: i64, hi: i64) {
        self.slots4.retain(|(c, _)| *c + 4 <= lo || hi <= *c);
    }

    pub fn get_slot4(&self, off: i64) -> Option<&Lin> {
        self.slots4.iter().find(|(c, _)| *c == off).map(|(_, e)| e)
    }
}

#[derive(Clone, Debug)]
pub struct LoopInfo {
    pub head: usize,
    pub last: usize,
    pub vars: Vec<Var>,
    pub meas: Lin,
}

#[derive(Clone, Debug)]
pub struct FnResult {
    pub name: String,
    pub kind: FnKind,
    pub sig: Option<Sig>,
    pub reg_var: Vec<(u8, Var)>,
    pub fresh: u32,
    pub types: Vec<Option<Ty>>,
    pub loops: Vec<LoopInfo>,
    pub instr_widths: Vec<u64>,
    pub uses_dsp: bool,
    pub callees: Vec<String>,
    pub error: Option<CheckError>,
    pub nqueries: usize,
    pub micros: u128,
}

#[derive(Clone, Debug)]
pub struct Report {
    pub funcs: Vec<FnResult>,
    pub global: Vec<CheckError>,
    pub names: Names,
}

impl Report {
    pub fn ok(&self) -> bool {
        self.global.is_empty() && self.funcs.iter().all(|f| f.error.is_none())
    }
}

pub fn it_advance(it: u8) -> u8 {
    if (it & 7) == 0 {
        0
    } else {
        (it & 0xE0) | ((it << 1) & 0x1F)
    }
}

fn eq_mod32(a: &Lin, b: &Lin) -> Formula {
    Formula::Dvd(TWO32, a.sub(b).unwrap_or_default()).fold()
}

fn in_u32(e: &Lin) -> Formula {
    Formula::and(vec![
        Formula::Ge(e.clone()),
        Formula::lt(e, &Lin::konst(TWO32)).unwrap_or(Formula::False),
    ])
    .fold()
}

fn err(line: usize, rule: Rule, msg: impl Into<String>) -> CheckError {
    CheckError {
        callee: None,
        rule,
        line,
        msg: msg.into(),
    }
}

struct Ctx<'a> {
    sig: &'a Sig,
    reg_var: Vec<(u8, Var)>,
    sp_var: Var,
    lr_var: Var,
    names: &'a mut Names,
    nqueries: usize,
}

impl<'a> Ctx<'a> {
    fn base_facts(&self) -> Vec<Formula> {
        let mut out = Vec::new();
        let sp = Lin::var(self.sp_var);
        let lr = Lin::var(self.lr_var);
        out.push(Formula::le(&Lin::konst(self.sig.stack), &sp).unwrap());
        out.push(Formula::lt(&sp, &Lin::konst(TWO32)).unwrap());
        out.push(Formula::Dvd(8, sp));
        out.push(Formula::Ge(lr.clone()));
        out.push(Formula::lt(&lr, &Lin::konst(TWO32)).unwrap());
        for c in &self.sig.borrow {
            if let CapKind::Bytes { base, len, .. } = &c.kind {
                out.push(Formula::Ge(base.clone()));
                out.push(Formula::Ge(len.clone()));
                if let Some(end) = base.add(len) {
                    out.push(Formula::le(&end, &Lin::konst(TWO32)).unwrap());
                }
            }
        }
        out
    }

    fn hyps(&self, ty: &Ty) -> Vec<Formula> {
        let mut h = ty.facts.clone();
        h.extend(self.base_facts());
        h
    }

    fn entails(&mut self, ty: &Ty, goal: &Formula) -> bool {
        let g = goal.fold();
        if g == Formula::True {
            return true;
        }
        let h = self.hyps(ty);
        if h.contains(&g) {
            return true;
        }
        self.nqueries += 1;
        prove(&h, &g) == Verdict::Proved
    }

    fn infeasible(&mut self, ty: &Ty) -> bool {
        self.entails(ty, &Formula::False)
    }

    fn cap_covers(&mut self, ty: &Ty, addr: &Lin, width: u8, align: u8, write: bool) -> bool {
        let w = i128::from(width);
        let a_lin = Lin::konst(w);
        let Some(end) = addr.add(&a_lin) else {
            return false;
        };
        if !self.entails(ty, &Formula::Ge(addr.clone()))
            || !self.entails(ty, &Formula::le(&end, &Lin::konst(TWO32)).unwrap())
        {
            return false;
        }
        if align > 1 && !self.entails(ty, &Formula::Dvd(i128::from(align), addr.clone())) {
            return false;
        }
        for c in &self.sig.borrow {
            if let CapKind::Bytes {
                base, len, mode, ..
            } = &c.kind
            {
                if write && *mode != Mode::Rw {
                    continue;
                }
                let Some(cap_end) = base.add(len) else {
                    continue;
                };
                if self.entails(ty, &Formula::le(base, addr).unwrap())
                    && self.entails(ty, &Formula::le(&end, &cap_end).unwrap())
                {
                    return true;
                }
            }
        }
        false
    }

    /// If `addr = sp_0 + c` with `-stack ≤ c`, `c + width ≤ 0`, `align ∣ c`, return `Some(c)`.
    fn stack_offset(&mut self, _ty: &Ty, addr: &Lin, width: u8, align: u8) -> Option<i64> {
        let diff = addr.sub(&Lin::var(self.sp_var))?;
        let c = diff.as_const()?;
        let c64 = i64::try_from(c).ok()?;
        let w = i128::from(width);
        let al = i128::from(align);
        if c >= -self.sig.stack && c + w <= 0 && (al <= 1 || c.rem_euclid(al) == 0) {
            Some(c64)
        } else {
            None
        }
    }

    fn check_mem(
        &mut self,
        ty: &Ty,
        addr: &Lin,
        width: u8,
        align: u8,
        write: bool,
        line: usize,
    ) -> Result<Option<i64>, CheckError> {
        if self.cap_covers(ty, addr, width, align, write) {
            return Ok(None);
        }
        if let Some(off) = self.stack_offset(ty, addr, width, align) {
            return Ok(Some(off));
        }
        Err(err(
            line,
            Rule::MemBounds,
            format!(
                "{} of {width} bytes (align {align}) is not covered by a {} borrow or stack frame",
                if write { "store" } else { "load" },
                if write { "rw" } else { "readable" }
            ),
        ))
    }

    fn cond_fact(&mut self, ty: &Ty, cond: Cond, taken: bool) -> Option<Formula> {
        let fl = ty.flags.as_ref()?.clone();
        if !fl.sub {
            return None;
        }
        let c = if taken { cond } else { cond.invert() };
        let a_u32 = self.entails(ty, &in_u32(&fl.a));
        let b_u32 = self.entails(ty, &in_u32(&fl.b));
        match c {
            Cond::Eq => {
                if a_u32 && b_u32 {
                    Formula::eq(&fl.a, &fl.b)
                } else {
                    Some(eq_mod32(&fl.a, &fl.b))
                }
            }
            Cond::Ne => {
                if a_u32 && b_u32 {
                    Some(Formula::negate(Formula::eq(&fl.a, &fl.b)?))
                } else {
                    Some(Formula::negate(eq_mod32(&fl.a, &fl.b)))
                }
            }
            Cond::Cs if a_u32 && b_u32 => Formula::le(&fl.b, &fl.a),
            Cond::Cc if a_u32 && b_u32 => Formula::lt(&fl.a, &fl.b),
            Cond::Hi if a_u32 && b_u32 => Formula::lt(&fl.b, &fl.a),
            Cond::Ls if a_u32 && b_u32 => Formula::le(&fl.a, &fl.b),
            _ => None,
        }
    }

    fn check_return(&mut self, ty: &Ty, line: usize) -> Result<(), CheckError> {
        if !self.entails(ty, &Formula::True) {
            return Ok(());
        }
        if ty.it != 0 {
            return Err(err(line, Rule::Cfg, "return while inside an IT block"));
        }
        let Some(lr_e) = ty.reg(14) else {
            return Err(err(
                line,
                Rule::RetPreserved,
                "lr has no known value at return",
            ));
        };
        if !self.entails(ty, &eq_mod32(lr_e, &Lin::var(self.lr_var))) {
            return Err(err(
                line,
                Rule::RetPreserved,
                "lr does not hold entry return link",
            ));
        }
        for &r in &PRESERVED {
            let entry_v = self
                .reg_var
                .iter()
                .find(|(k, _)| *k == r)
                .map(|(_, v)| *v)
                .unwrap();
            let Some(cur) = ty.reg(r) else {
                return Err(err(
                    line,
                    Rule::RetPreserved,
                    format!(
                        "callee-saved register {} lost at return",
                        Target::Thumb.reg_name(crate::isa::Reg(r))
                    ),
                ));
            };
            if !self.entails(ty, &eq_mod32(cur, &Lin::var(entry_v))) {
                return Err(err(
                    line,
                    Rule::RetPreserved,
                    format!(
                        "callee-saved register {} was modified before return",
                        Target::Thumb.reg_name(crate::isa::Reg(r))
                    ),
                ));
            }
        }
        // Existential output witnesses (`out_vars`) matched directly from `out_regs` expressions.
        let mut subst: BTreeMap<Var, Lin> = BTreeMap::new();
        for (reg, expected) in &self.sig.outs {
            let Some(actual) = ty.reg(reg.0).cloned() else {
                return Err(err(
                    line,
                    Rule::RetPreserved,
                    format!(
                        "output register {} has no known value at return",
                        Target::Thumb.reg_name(*reg)
                    ),
                ));
            };
            if let Some(v) = expected.as_var()
                && self.sig.out_vars.contains(&v)
            {
                subst.entry(v).or_insert(actual);
            } else {
                let target = apply_subst_lin(expected, &subst);
                if !self.entails(ty, &eq_mod32(&actual, &target)) {
                    return Err(err(
                        line,
                        Rule::RetPreserved,
                        format!(
                            "output register {} does not satisfy signature at return",
                            Target::Thumb.reg_name(*reg)
                        ),
                    ));
                }
            }
        }
        for p in &self.sig.post {
            let goal = apply_subst_formula(p, &subst);
            if !self.entails(ty, &goal) {
                return Err(err(
                    line,
                    Rule::RetPreserved,
                    "postcondition not established at return",
                ));
            }
        }
        Ok(())
    }

    /// Infer substitution for `dst_vars` so `src` entails `dst`, and verify subtyping.
    fn check_sub(
        &mut self,
        src: &Ty,
        dst: &Ty,
        dst_vars: &[Var],
        line: usize,
    ) -> Result<BTreeMap<Var, Lin>, CheckError> {
        if src.it != dst.it {
            return Err(err(line, Rule::Cfg, "IT state mismatch at join/invariant"));
        }
        let mut subst: BTreeMap<Var, Lin> = BTreeMap::new();
        for (r, e_dst) in &dst.regs {
            if let Some(v) = e_dst.as_var()
                && dst_vars.contains(&v)
                && let Some(e_src) = src.reg(*r)
            {
                subst.entry(v).or_insert_with(|| e_src.clone());
            }
        }
        for (off, e_dst) in &dst.slots4 {
            if let Some(v) = e_dst.as_var()
                && dst_vars.contains(&v)
                && let Some(e_src) = src.get_slot4(*off)
            {
                subst.entry(v).or_insert_with(|| e_src.clone());
            }
        }
        for (r, e_dst) in &dst.regs {
            let Some(e_src) = src.reg(*r) else {
                return Err(err(
                    line,
                    Rule::LoopInv,
                    format!(
                        "register {} missing for invariant",
                        Target::Thumb.reg_name(crate::isa::Reg(*r))
                    ),
                ));
            };
            let target = apply_subst_lin(e_dst, &subst);
            if !self.entails(src, &eq_mod32(e_src, &target)) {
                return Err(err(
                    line,
                    Rule::LoopInv,
                    format!(
                        "register {} does not match invariant",
                        Target::Thumb.reg_name(crate::isa::Reg(*r))
                    ),
                ));
            }
        }
        for (off, e_dst) in &dst.slots4 {
            let Some(e_src) = src.get_slot4(*off) else {
                return Err(err(
                    line,
                    Rule::LoopInv,
                    format!("stack slot [sp{off:+}] missing for invariant"),
                ));
            };
            let target = apply_subst_lin(e_dst, &subst);
            if !self.entails(src, &eq_mod32(e_src, &target)) {
                return Err(err(
                    line,
                    Rule::LoopInv,
                    format!("stack slot [sp{off:+}] does not match invariant"),
                ));
            }
        }
        for f in &dst.facts {
            let goal = apply_subst_formula(f, &subst);
            if !self.entails(src, &goal) {
                return Err(err(
                    line,
                    Rule::LoopInv,
                    "invariant constraint does not hold",
                ));
            }
        }
        Ok(subst)
    }

    fn eval_addr(
        ty: &Ty,
        mode: &AddrMode,
        line: usize,
    ) -> Result<(Lin, Option<(u8, Lin)>), CheckError> {
        match mode {
            AddrMode::Offset { rn, imm } => {
                let base = ty.reg(*rn).ok_or_else(|| {
                    err(
                        line,
                        Rule::MemBounds,
                        format!(
                            "base register {} has unknown value",
                            Target::Thumb.reg_name(crate::isa::Reg(*rn))
                        ),
                    )
                })?;
                Ok((base.add_const(i128::from(*imm)).unwrap(), None))
            }
            AddrMode::PreIndex { rn, imm } => {
                let base = ty.reg(*rn).ok_or_else(|| {
                    err(
                        line,
                        Rule::MemBounds,
                        format!(
                            "base register {} has unknown value",
                            Target::Thumb.reg_name(crate::isa::Reg(*rn))
                        ),
                    )
                })?;
                let ea = base.add_const(i128::from(*imm)).unwrap();
                Ok((ea.clone(), Some((*rn, ea))))
            }
            AddrMode::PostIndex { rn, imm } => {
                let base = ty.reg(*rn).ok_or_else(|| {
                    err(
                        line,
                        Rule::MemBounds,
                        format!(
                            "base register {} has unknown value",
                            Target::Thumb.reg_name(crate::isa::Reg(*rn))
                        ),
                    )
                })?;
                let wb = base.add_const(i128::from(*imm)).unwrap();
                Ok((base.clone(), Some((*rn, wb))))
            }
            AddrMode::RegOffset { rn, rm, shift } => {
                let base = ty.reg(*rn).ok_or_else(|| {
                    err(
                        line,
                        Rule::MemBounds,
                        format!(
                            "base register {} has unknown value",
                            Target::Thumb.reg_name(crate::isa::Reg(*rn))
                        ),
                    )
                })?;
                let idx = ty.reg(*rm).ok_or_else(|| {
                    err(
                        line,
                        Rule::MemBounds,
                        format!(
                            "index register {} has unknown value",
                            Target::Thumb.reg_name(crate::isa::Reg(*rm))
                        ),
                    )
                })?;
                let scaled = idx.scale(1i128 << *shift).unwrap();
                Ok((base.add(&scaled).unwrap(), None))
            }
        }
    }

    fn step_taken(
        &mut self,
        pc: usize,
        func: &Func,
        ty: &Ty,
        in_it: bool,
    ) -> Result<Vec<(Option<usize>, Ty)>, CheckError> {
        let pin = &func.instrs[pc];
        let line = pin.line;
        let next_pc = pc + 1;
        let mut st = ty.clone();
        if in_it {
            st.it = it_advance(st.it);
        }
        let target_pc = |name: &str| -> Result<usize, CheckError> {
            func.labels
                .get(name)
                .copied()
                .ok_or_else(|| err(line, Rule::Cfg, format!("unknown label '{name}'")))
        };

        match &pin.instr {
            Instr::Nop => Ok(vec![(Some(next_pc), st)]),
            Instr::It { it_state, .. } => {
                if in_it {
                    return Err(err(line, Rule::Cfg, "nested IT instruction is illegal"));
                }
                st.it = *it_state;
                Ok(vec![(Some(next_pc), st)])
            }
            Instr::MovImm { rd, imm, set_flags } => {
                let v = i128::from(*imm).rem_euclid(TWO32);
                st.set_reg(*rd, Lin::konst(v));
                if *set_flags && !in_it {
                    st.flags = None;
                }
                Ok(vec![(Some(next_pc), st)])
            }
            Instr::MovReg { rd, rm, set_flags } => {
                match ty.reg(*rm).cloned() {
                    Some(e) => st.set_reg(*rd, e),
                    None => st.drop_reg(*rd),
                }
                if *set_flags && !in_it {
                    st.flags = None;
                }
                Ok(vec![(Some(next_pc), st)])
            }
            Instr::Movw { rd, imm } => {
                st.set_reg(*rd, Lin::konst(i128::from(*imm)));
                Ok(vec![(Some(next_pc), st)])
            }
            Instr::Movt { rd, imm } => {
                if let Some(lo) = ty.reg(*rd).and_then(Lin::as_const) {
                    let combined = (lo & 0xFFFF) | (i128::from(*imm) << 16);
                    st.set_reg(*rd, Lin::konst(combined));
                } else {
                    st.drop_reg(*rd);
                }
                Ok(vec![(Some(next_pc), st)])
            }
            Instr::AddImm {
                rd,
                rn,
                imm,
                set_flags,
            } => {
                let rhs = Lin::konst(i128::from(*imm));
                if let Some(a) = ty.reg(*rn).cloned() {
                    st.set_reg(*rd, a.add(&rhs).unwrap());
                    if *set_flags && !in_it {
                        st.flags = Some(Flags32 {
                            sub: false,
                            a,
                            b: rhs,
                        });
                    }
                } else {
                    st.drop_reg(*rd);
                    if *set_flags && !in_it {
                        st.flags = None;
                    }
                }
                Ok(vec![(Some(next_pc), st)])
            }
            Instr::SubImm {
                rd,
                rn,
                imm,
                set_flags,
            } => {
                let rhs = Lin::konst(i128::from(*imm));
                if let Some(a) = ty.reg(*rn).cloned() {
                    st.set_reg(*rd, a.sub(&rhs).unwrap());
                    if *set_flags && !in_it {
                        st.flags = Some(Flags32 {
                            sub: true,
                            a,
                            b: rhs,
                        });
                    }
                } else {
                    st.drop_reg(*rd);
                    if *set_flags && !in_it {
                        st.flags = None;
                    }
                }
                Ok(vec![(Some(next_pc), st)])
            }
            Instr::AddReg {
                rd,
                rn,
                rm,
                shift,
                set_flags,
            } => {
                let a = ty.reg(*rn).cloned();
                let b = ty.reg(*rm).cloned().and_then(|e| match shift {
                    None => Some(e),
                    Some((ShiftKind::Lsl, s)) => e.scale(1i128 << *s),
                    _ => None,
                });
                match (a, b) {
                    (Some(a), Some(b)) => {
                        st.set_reg(*rd, a.add(&b).unwrap());
                        if *set_flags && !in_it {
                            st.flags = Some(Flags32 { sub: false, a, b });
                        }
                    }
                    _ => {
                        let v = self.names.fresh("t");
                        st.set_reg(*rd, Lin::var(v));
                        if *set_flags && !in_it {
                            st.flags = None;
                        }
                    }
                }
                Ok(vec![(Some(next_pc), st)])
            }
            Instr::SubReg {
                rd,
                rn,
                rm,
                shift,
                set_flags,
            } => {
                let a = ty.reg(*rn).cloned();
                let b = ty.reg(*rm).cloned().and_then(|e| match shift {
                    None => Some(e),
                    Some((ShiftKind::Lsl, s)) => e.scale(1i128 << *s),
                    _ => None,
                });
                match (a, b) {
                    (Some(a), Some(b)) => {
                        st.set_reg(*rd, a.sub(&b).unwrap());
                        if *set_flags && !in_it {
                            st.flags = Some(Flags32 { sub: true, a, b });
                        }
                    }
                    _ => {
                        let v = self.names.fresh("t");
                        st.set_reg(*rd, Lin::var(v));
                        if *set_flags && !in_it {
                            st.flags = None;
                        }
                    }
                }
                Ok(vec![(Some(next_pc), st)])
            }
            Instr::RsbImm {
                rd,
                rn,
                imm,
                set_flags,
            } => {
                let lhs = Lin::konst(i128::from(*imm));
                if let Some(b) = ty.reg(*rn).cloned() {
                    st.set_reg(*rd, lhs.sub(&b).unwrap());
                    if *set_flags && !in_it {
                        st.flags = Some(Flags32 {
                            sub: true,
                            a: lhs,
                            b,
                        });
                    }
                } else {
                    st.drop_reg(*rd);
                    if *set_flags && !in_it {
                        st.flags = None;
                    }
                }
                Ok(vec![(Some(next_pc), st)])
            }
            Instr::CmpImm { rn, imm } => {
                if let Some(a) = ty.reg(*rn).cloned() {
                    st.flags = Some(Flags32 {
                        sub: true,
                        a,
                        b: Lin::konst(i128::from(*imm)),
                    });
                } else {
                    st.flags = None;
                }
                Ok(vec![(Some(next_pc), st)])
            }
            Instr::CmpReg { rn, rm } => {
                if let (Some(a), Some(b)) = (ty.reg(*rn).cloned(), ty.reg(*rm).cloned()) {
                    st.flags = Some(Flags32 { sub: true, a, b });
                } else {
                    st.flags = None;
                }
                Ok(vec![(Some(next_pc), st)])
            }
            Instr::CmnImm { rn, imm } => {
                if let Some(a) = ty.reg(*rn).cloned() {
                    st.flags = Some(Flags32 {
                        sub: false,
                        a,
                        b: Lin::konst(i128::from(*imm)),
                    });
                } else {
                    st.flags = None;
                }
                Ok(vec![(Some(next_pc), st)])
            }
            Instr::CmnReg { rn, rm } => {
                if let (Some(a), Some(b)) = (ty.reg(*rn).cloned(), ty.reg(*rm).cloned()) {
                    st.flags = Some(Flags32 { sub: false, a, b });
                } else {
                    st.flags = None;
                }
                Ok(vec![(Some(next_pc), st)])
            }
            Instr::TestFlags => {
                st.flags = None;
                Ok(vec![(Some(next_pc), st)])
            }
            Instr::PureOp {
                rd,
                set_flags,
                lsl_imm,
                zero_mask,
                ..
            } => {
                if let Some((rn, s)) = lsl_imm
                    && let Some(e) = ty.reg(*rn).cloned()
                    && let Some(shifted) = e.scale(1i128 << *s)
                {
                    st.set_reg(*rd, shifted);
                } else {
                    let v = self.names.fresh("t");
                    let ve = Lin::var(v);
                    st.set_reg(*rd, ve.clone());
                    if let Some((_, bits)) = zero_mask {
                        st.add_fact(Formula::Ge(ve.clone()));
                        st.add_fact(Formula::lt(&ve, &Lin::konst(1i128 << *bits)).unwrap());
                    }
                }
                if *set_flags && !in_it {
                    st.flags = None;
                }
                Ok(vec![(Some(next_pc), st)])
            }
            Instr::Load {
                rt,
                width,
                align,
                signed,
                mode,
            } => {
                let (ea, wb) = Self::eval_addr(ty, mode, line)?;
                let stack_off = self.check_mem(ty, &ea, *width, *align, false, line)?;
                if let Some((rn, new_val)) = wb {
                    st.set_reg(rn, new_val);
                }
                if *width == 4
                    && let Some(off) = stack_off
                    && off.rem_euclid(4) == 0
                    && let Some(slot_e) = ty.get_slot4(off).cloned()
                {
                    st.set_reg(*rt, slot_e);
                } else {
                    let v = self.names.fresh("ld");
                    let ve = Lin::var(v);
                    st.set_reg(*rt, ve.clone());
                    if !*signed {
                        st.add_fact(Formula::Ge(ve.clone()));
                        st.add_fact(Formula::lt(&ve, &Lin::konst(1i128 << (8 * *width))).unwrap());
                    }
                }
                Ok(vec![(Some(next_pc), st)])
            }
            Instr::Store {
                rt,
                width,
                align,
                mode,
            } => {
                let (ea, wb) = Self::eval_addr(ty, mode, line)?;
                let stack_off = self.check_mem(ty, &ea, *width, *align, true, line)?;
                if let Some((rn, new_val)) = wb {
                    st.set_reg(rn, new_val);
                }
                if let Some(off) = stack_off {
                    if *width == 4 && off.rem_euclid(4) == 0 {
                        if let Some(val) = ty.reg(*rt).cloned() {
                            st.set_slot4(off, val);
                        } else {
                            st.kill_slots(off, off + 4);
                        }
                    } else {
                        st.kill_slots(off, off + i64::from(*width));
                    }
                }
                Ok(vec![(Some(next_pc), st)])
            }
            Instr::Ldrd { rt, rt2, mode } => {
                let (ea, wb) = Self::eval_addr(ty, mode, line)?;
                let stack_off = self.check_mem(ty, &ea, 8, 4, false, line)?;
                if let Some((rn, new_val)) = wb {
                    st.set_reg(rn, new_val);
                }
                for (i, &r) in [*rt, *rt2].iter().enumerate() {
                    if let Some(off) = stack_off
                        && let Some(slot_e) = ty.get_slot4(off + 4 * i as i64).cloned()
                    {
                        st.set_reg(r, slot_e);
                    } else {
                        let v = self.names.fresh("ld");
                        st.set_reg(r, Lin::var(v));
                    }
                }
                Ok(vec![(Some(next_pc), st)])
            }
            Instr::Strd { rt, rt2, mode } => {
                let (ea, wb) = Self::eval_addr(ty, mode, line)?;
                let stack_off = self.check_mem(ty, &ea, 8, 4, true, line)?;
                if let Some((rn, new_val)) = wb {
                    st.set_reg(rn, new_val);
                }
                if let Some(off) = stack_off {
                    for (i, &r) in [*rt, *rt2].iter().enumerate() {
                        let o = off + 4 * i as i64;
                        if let Some(val) = ty.reg(r).cloned() {
                            st.set_slot4(o, val);
                        } else {
                            st.kill_slots(o, o + 4);
                        }
                    }
                }
                Ok(vec![(Some(next_pc), st)])
            }
            Instr::Push { regs } => {
                let nbytes = 4 * regs.len() as i64;
                let sp = ty
                    .reg(13)
                    .cloned()
                    .ok_or_else(|| err(line, Rule::MemBounds, "sp has unknown value at push"))?;
                let new_sp = sp.add_const(-i128::from(nbytes)).unwrap();
                let stack_off = self.check_mem(ty, &new_sp, nbytes as u8, 4, true, line)?;
                let Some(base_off) = stack_off else {
                    return Err(err(
                        line,
                        Rule::MemBounds,
                        "push must stay within stack frame",
                    ));
                };
                st.set_reg(13, new_sp);
                for (i, &r) in regs.iter().enumerate() {
                    let o = base_off + 4 * i as i64;
                    if let Some(val) = ty.reg(r).cloned() {
                        st.set_slot4(o, val);
                    } else {
                        st.kill_slots(o, o + 4);
                    }
                }
                Ok(vec![(Some(next_pc), st)])
            }
            Instr::Pop { regs, pop_pc } => {
                let total = regs.len() + usize::from(*pop_pc);
                let nbytes = 4 * total as i64;
                let sp = ty
                    .reg(13)
                    .cloned()
                    .ok_or_else(|| err(line, Rule::MemBounds, "sp has unknown value at pop"))?;
                let stack_off = self.check_mem(ty, &sp, nbytes as u8, 4, false, line)?;
                let Some(base_off) = stack_off else {
                    return Err(err(
                        line,
                        Rule::MemBounds,
                        "pop must stay within stack frame",
                    ));
                };
                st.set_reg(13, sp.add_const(i128::from(nbytes)).unwrap());
                for (i, &r) in regs.iter().enumerate() {
                    let o = base_off + 4 * i as i64;
                    if let Some(val) = ty.get_slot4(o).cloned() {
                        st.set_reg(r, val);
                    } else {
                        let v = self.names.fresh("pop");
                        st.set_reg(r, Lin::var(v));
                    }
                }
                if *pop_pc {
                    let pc_off = base_off + 4 * regs.len() as i64;
                    if let Some(lr_val) = ty.get_slot4(pc_off).cloned() {
                        st.set_reg(14, lr_val);
                    } else {
                        st.drop_reg(14);
                    }
                    self.check_return(&st, line)?;
                    Ok(vec![(None, st)])
                } else {
                    Ok(vec![(Some(next_pc), st)])
                }
            }
            Instr::B { target } => Ok(vec![(Some(target_pc(target)?), st)]),
            Instr::BCond { cond, target } => {
                if in_it {
                    return Err(err(
                        line,
                        Rule::Cfg,
                        "B<cond> is illegal inside an IT block",
                    ));
                }
                let tgt = target_pc(target)?;
                let mut t_st = st.clone();
                if let Some(f) = self.cond_fact(ty, *cond, true) {
                    t_st.add_fact(f);
                }
                let mut f_st = st;
                if let Some(f) = self.cond_fact(ty, *cond, false) {
                    f_st.add_fact(f);
                }
                let mut outs = Vec::new();
                if !self.infeasible(&t_st) {
                    outs.push((Some(tgt), t_st));
                }
                if !self.infeasible(&f_st) {
                    outs.push((Some(next_pc), f_st));
                }
                Ok(outs)
            }
            Instr::Cbz { nz, rn, target } => {
                if in_it {
                    return Err(err(
                        line,
                        Rule::Cfg,
                        "CBZ/CBNZ is illegal inside an IT block",
                    ));
                }
                let tgt = target_pc(target)?;
                let mut t_st = st.clone();
                let mut f_st = st;
                if let Some(e) = ty.reg(*rn).cloned() {
                    let is_u32 = self.entails(ty, &in_u32(&e));
                    let eq0 = if is_u32 {
                        Formula::Eq(e)
                    } else {
                        eq_mod32(&e, &Lin::konst(0))
                    };
                    let ne0 = Formula::negate(eq0.clone());
                    if *nz {
                        t_st.add_fact(ne0);
                        f_st.add_fact(eq0);
                    } else {
                        t_st.add_fact(eq0);
                        f_st.add_fact(ne0);
                    }
                }
                let mut outs = Vec::new();
                if !self.infeasible(&t_st) {
                    outs.push((Some(tgt), t_st));
                }
                if !self.infeasible(&f_st) {
                    outs.push((Some(next_pc), f_st));
                }
                Ok(outs)
            }
            Instr::Bx { rm, .. } => {
                if *rm != 14 {
                    return Err(err(line, Rule::Cfg, "only bx lr return is supported"));
                }
                self.check_return(&st, line)?;
                Ok(vec![(None, st)])
            }
            Instr::Bl { target } => Err(err(
                line,
                Rule::CallSig,
                format!("Thumb safe check does not yet check calls ('bl {target}')"),
            )),
        }
    }
}

fn apply_subst_lin(e: &Lin, subst: &BTreeMap<Var, Lin>) -> Lin {
    let mut out = Lin::konst(e.konst);
    for (v, c) in &e.terms {
        if let Some(rep) = subst.get(v) {
            out = out.add(&rep.scale(*c).unwrap()).unwrap();
        } else {
            out.add_term(*v, *c);
        }
    }
    out
}

fn apply_subst_formula(f: &Formula, subst: &BTreeMap<Var, Lin>) -> Formula {
    match f {
        Formula::True => Formula::True,
        Formula::False => Formula::False,
        Formula::Ge(e) => Formula::Ge(apply_subst_lin(e, subst)).fold(),
        Formula::Eq(e) => Formula::Eq(apply_subst_lin(e, subst)).fold(),
        Formula::Dvd(c, e) => Formula::Dvd(*c, apply_subst_lin(e, subst)).fold(),
        Formula::And(fs) => {
            Formula::and(fs.iter().map(|g| apply_subst_formula(g, subst)).collect())
        }
        Formula::Or(fs) => Formula::or(fs.iter().map(|g| apply_subst_formula(g, subst)).collect()),
        Formula::Not(g) => Formula::negate(apply_subst_formula(g, subst)),
    }
}

fn resolve_inv(
    sinv: &SInv,
    line: usize,
    sig: &Sig,
    reg_var: &[(u8, Var)],
    names: &mut Names,
) -> Result<(Ty, Vec<Var>, Option<Lin>), CheckError> {
    let mut scope: Scope = BTreeMap::new();
    for (v, n) in &sig.src_names {
        scope.insert(n.clone(), *v);
    }
    let mut inv_vars = Vec::new();
    for vname in &sinv.vars {
        let v = names.fresh(vname);
        scope.insert(vname.clone(), v);
        inv_vars.push(v);
    }
    let mut ty = Ty::default();
    for &(r, v) in reg_var {
        ty.set_reg(r, Lin::var(v));
    }
    for rty in &sinv.regs {
        let e = match &rty.expr {
            Some(sl) => sig::lin(sl, &scope).map_err(|m| err(line, Rule::LoopInv, m))?,
            None => {
                let v = names.fresh(Target::Thumb.reg_name(rty.reg));
                inv_vars.push(v);
                Lin::var(v)
            }
        };
        ty.set_reg(rty.reg.0, e);
    }
    for f in &sinv.wher {
        let fm = sig::formula(f, &scope).map_err(|m| err(line, Rule::LoopInv, m))?;
        ty.add_fact(fm);
    }
    let meas = match &sinv.decreases {
        Some(m) => Some(sig::lin(m, &scope).map_err(|msg| err(line, Rule::LoopInv, msg))?),
        None => None,
    };
    Ok((ty, inv_vars, meas))
}

fn check_func(func: &Func, sig: &Sig, names: &mut Names) -> FnResult {
    let start = Instant::now();
    let uses_dsp = func.instrs.iter().any(|p| p.instr.is_dsp());
    let instr_widths: Vec<u64> = func
        .instrs
        .iter()
        .map(|p| p.instr.estimated_width())
        .collect();
    let mut reg_var = Vec::new();
    let lr_var = names.fresh("lr0");
    reg_var.push((14u8, lr_var));
    let mut sp_var = lr_var;
    for &r in &PRESERVED {
        let v = names.fresh(&format!("{}0", Target::Thumb.reg_name(crate::isa::Reg(r))));
        if r == 13 {
            sp_var = v;
        }
        reg_var.push((r, v));
    }
    // Check `Armv7em.Fn.sigOk` restrictions (bytes borrows only, no take/give)
    if !sig.take.is_empty() || !sig.give.is_empty() {
        return FnResult {
            name: func.name.clone(),
            kind: sig.kind,
            sig: Some(sig.clone()),
            reg_var,
            fresh: names.len() as u32,
            types: vec![None; func.instrs.len()],
            loops: Vec::new(),
            instr_widths,
            uses_dsp,
            callees: Vec::new(),
            error: Some(err(
                sig.line,
                Rule::Sig,
                "Thumb checker currently supports 'borrow' byte capabilities only (no take/give)",
            )),
            nqueries: 0,
            micros: start.elapsed().as_micros(),
        };
    }

    // Resolve declared invariants at program points
    let mut invs: BTreeMap<usize, (Ty, Vec<Var>, Option<Lin>, usize)> = BTreeMap::new();
    for (pc, pin) in func.instrs.iter().enumerate() {
        for (aline, annot) in &pin.annots {
            if let Annot::Inv(sinv) = annot {
                match resolve_inv(sinv, *aline, sig, &reg_var, names) {
                    Ok((ty, vars, meas)) => {
                        invs.insert(pc, (ty, vars, meas, *aline));
                    }
                    Err(e) => {
                        return FnResult {
                            name: func.name.clone(),
                            kind: sig.kind,
                            sig: Some(sig.clone()),
                            reg_var,
                            fresh: names.len() as u32,
                            types: vec![None; func.instrs.len()],
                            loops: Vec::new(),
                            instr_widths,
                            uses_dsp,
                            callees: Vec::new(),
                            error: Some(e),
                            nqueries: 0,
                            micros: start.elapsed().as_micros(),
                        };
                    }
                }
            }
        }
    }

    // `fresh` separates fixed variables (params, outVars, regVar, loop vars) from step temporaries.
    let fresh = names.len() as u32;

    let mut entry = Ty::default();
    for &(r, v) in &reg_var {
        entry.set_reg(r, Lin::var(v));
    }
    for (r, e) in &sig.ins {
        entry.set_reg(r.0, e.clone());
    }
    for f in &sig.pre {
        entry.add_fact(f.clone());
    }

    let mut ctx = Ctx {
        sig,
        reg_var: reg_var.clone(),
        sp_var,
        lr_var,
        names,
        nqueries: 0,
    };

    let n = func.instrs.len();
    let mut types: Vec<Option<Ty>> = vec![None; n];
    let mut loops: Vec<LoopInfo> = Vec::new();
    let mut back_edges: BTreeMap<usize, usize> = BTreeMap::new();
    let mut error: Option<CheckError> = None;

    if n == 0 {
        error = Some(err(func.line, Rule::Cfg, "empty function body"));
    } else {
        let mut queue: VecDeque<(usize, Ty)> = VecDeque::new();
        let mut visited: BTreeSet<usize> = BTreeSet::new();
        if let Some((inv_ty, inv_vars, _, iline)) = invs.get(&0) {
            if let Err(e) = ctx.check_sub(&entry, inv_ty, inv_vars, *iline) {
                error = Some(e);
            } else {
                types[0] = Some(inv_ty.clone());
                queue.push_back((0, inv_ty.clone()));
            }
        } else {
            types[0] = Some(entry.clone());
            queue.push_back((0, entry));
        }

        'work: while error.is_none()
            && let Some((pc, ty)) = queue.pop_front()
        {
            if !visited.insert(pc) {
                continue;
            }
            let pin = &func.instrs[pc];
            let line = pin.line;

            let in_it = (ty.it & 0xF) != 0;
            let mut edges: Vec<(Option<usize>, Ty)> = Vec::new();
            if in_it {
                let cond = Cond::from_u8(ty.it >> 4).unwrap_or(Cond::Al);
                let mut taken_ty = ty.clone();
                if let Some(f) = ctx.cond_fact(&ty, cond, true) {
                    taken_ty.add_fact(f);
                }
                if !ctx.infeasible(&taken_ty) {
                    match ctx.step_taken(pc, func, &taken_ty, true) {
                        Ok(es) => edges.extend(es),
                        Err(e) => {
                            error = Some(e);
                            break 'work;
                        }
                    }
                }
                let mut skip_ty = ty.clone();
                if let Some(f) = ctx.cond_fact(&ty, cond, false) {
                    skip_ty.add_fact(f);
                }
                if !ctx.infeasible(&skip_ty) {
                    skip_ty.it = it_advance(skip_ty.it);
                    edges.push((Some(pc + 1), skip_ty));
                }
            } else {
                match ctx.step_taken(pc, func, &ty, false) {
                    Ok(es) => edges.extend(es),
                    Err(e) => {
                        error = Some(e);
                        break 'work;
                    }
                }
            }

            for (dst_opt, next_ty) in edges {
                let Some(dst) = dst_opt else { continue };
                if dst >= n {
                    error = Some(err(line, Rule::Cfg, "control falls off end of function"));
                    break 'work;
                }
                if let Some((inv_ty, inv_vars, meas_opt, iline)) = invs.get(&dst) {
                    match ctx.check_sub(&next_ty, inv_ty, inv_vars, line) {
                        Err(e) => {
                            error = Some(e);
                            break 'work;
                        }
                        Ok(subst) => {
                            if dst <= pc {
                                // Back edge: require measure decrease
                                let Some(meas) = meas_opt else {
                                    error = Some(err(
                                        *iline,
                                        Rule::LoopDecreases,
                                        "loop invariant needs a termination measure",
                                    ));
                                    break 'work;
                                };
                                let m_after = apply_subst_lin(meas, &subst);
                                let dec = Formula::and(vec![
                                    Formula::Ge(m_after.clone()),
                                    Formula::lt(&m_after, meas).unwrap(),
                                ]);
                                if !ctx.entails(&next_ty, &dec) {
                                    error = Some(err(
                                        line,
                                        Rule::LoopDecreases,
                                        "loop measure does not strictly decrease (or is negative)",
                                    ));
                                    break 'work;
                                }
                                let entry_last = back_edges.entry(dst).or_insert(pc);
                                if pc > *entry_last {
                                    *entry_last = pc;
                                }
                            }
                            if types[dst].is_none() {
                                types[dst] = Some(inv_ty.clone());
                                queue.push_back((dst, inv_ty.clone()));
                            }
                        }
                    }
                } else if dst <= pc {
                    error = Some(err(
                        line,
                        Rule::LoopDecreases,
                        "back edge requires a `#: inv` loop invariant at its target",
                    ));
                    break 'work;
                } else if let Some(existing) = &types[dst] {
                    if let Err(e) = ctx.check_sub(&next_ty, existing, &[], line) {
                        error = Some(e);
                        break 'work;
                    }
                } else {
                    types[dst] = Some(next_ty.clone());
                    queue.push_back((dst, next_ty));
                }
            }
        }
    }

    for (head, last) in back_edges {
        if let Some((_, vars, Some(meas), _)) = invs.get(&head) {
            loops.push(LoopInfo {
                head,
                last,
                vars: vars.clone(),
                meas: meas.clone(),
            });
        }
    }
    loops.sort_by_key(|l| l.head);

    let nqueries = ctx.nqueries;
    FnResult {
        name: func.name.clone(),
        kind: sig.kind,
        sig: Some(sig.clone()),
        reg_var,
        fresh,
        types,
        loops,
        instr_widths,
        uses_dsp,
        callees: Vec::new(),
        error,
        nqueries,
        micros: start.elapsed().as_micros(),
    }
}

pub fn check_program(prog: &Program) -> Report {
    let mut names = Names::default();
    let mut global = Vec::new();
    let mut sig_map: BTreeMap<String, Sig> = BTreeMap::new();
    let empty_syms = BTreeMap::new();
    for (ssig, line) in &prog.sigs {
        match sig::resolve_for(ssig, *line, &mut names, &empty_syms, Target::Thumb) {
            Ok(s) => {
                sig_map.insert(s.name.clone(), s);
            }
            Err(m) => global.push(err(*line, Rule::Sig, m)),
        }
    }
    let mut funcs = Vec::new();
    for f in &prog.funcs {
        let Some(sig) = sig_map.get(&f.name) else {
            funcs.push(FnResult {
                name: f.name.clone(),
                kind: FnKind::Safe,
                sig: None,
                reg_var: Vec::new(),
                fresh: names.len() as u32,
                types: Vec::new(),
                loops: Vec::new(),
                instr_widths: Vec::new(),
                uses_dsp: false,
                callees: Vec::new(),
                error: Some(err(f.line, Rule::Sig, "function has no `#: fn` signature")),
                nqueries: 0,
                micros: 0,
            });
            continue;
        };
        if sig.kind != FnKind::Safe {
            funcs.push(FnResult {
                name: f.name.clone(),
                kind: sig.kind,
                sig: Some(sig.clone()),
                reg_var: Vec::new(),
                fresh: names.len() as u32,
                types: Vec::new(),
                loops: Vec::new(),
                instr_widths: Vec::new(),
                uses_dsp: false,
                callees: Vec::new(),
                error: None,
                nqueries: 0,
                micros: 0,
            });
            continue;
        }
        funcs.push(check_func(f, sig, &mut names));
    }
    Report {
        funcs,
        global,
        names,
    }
}
