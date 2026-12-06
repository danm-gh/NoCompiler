//! Lower the Thumb profile and check it with the shared point walker.

use super::parse::{AddrMode, Cond, Func, Instr};
use crate::cfg::{Step, check_points};
use crate::diagnostic::{CheckError, Rule};
use crate::formula::Formula;
use crate::isa::Reg;
use crate::lin::{Lin, Names, Var};
use crate::point::{Point, StackSlots, slots_after_write};
use crate::presburger::{self, QueryPolicy};
use crate::program::{ContractFailure, ContractGoal, changed_preserved, check_register_contract};
use crate::sig::{CapKind, Sig};
use crate::syntax::Mode;
use crate::target::Target;
use crate::transfer::{
    Access, AccessProof, AddSub, CapabilityValidity, Indexing, Operand, capability_facts,
    equal_modulo,
};
use std::collections::BTreeMap;

const WORD: i128 = 1 << 32;
const SP: u8 = 13;
const LR: u8 = 14;
const PC: u8 = 15;
const KEPT: [u8; 10] = [LR, 4, 5, 6, 7, 8, 9, 10, 11, SP];

pub(super) type Ty = Point<BTreeMap<u8, Lin>, Formula, StackSlots<i128, ()>, (), Option<Compare>>;

/// The operands of the last comparison, at their 32-bit width.
#[derive(Clone, PartialEq, Eq)]
pub(super) struct Compare {
    pub(super) left: Lin,
    pub(super) right: Lin,
}

pub(super) struct Loop {
    pub(super) head: usize,
    pub(super) last: usize,
    pub(super) vars: Vec<Var>,
    pub(super) measure: Lin,
}

pub(super) struct Record {
    pub(super) loops: Vec<Loop>,
    pub(super) kept: Vec<(u8, Var)>,
    pub(super) points: Vec<Option<Ty>>,
    pub(super) fresh: usize,
}

fn congruence(a: &Lin, b: &Lin) -> Option<Formula> {
    Some(Formula::Dvd(WORD, a.sub(b)?))
}

fn entails(state: &Ty, base: &[Formula], goal: &Formula) -> bool {
    presburger::query(QueryPolicy::ExactFacts(&state.facts), goal, || {
        state.facts.iter().chain(base).cloned().collect()
    })
    .0
}

fn equivalent(state: &Ty, base: &[Formula], a: &Lin, b: &Lin) -> bool {
    equal_modulo(a, b, WORD, |goal| entails(state, base, goal))
}

fn in_word(state: &Ty, base: &[Formula], value: &Lin) -> bool {
    Formula::unsigned_bounds(value, WORD)
        .is_some_and(|bounds| bounds.iter().all(|goal| entails(state, base, goal)))
}

fn condition(state: &Ty, base: &[Formula], cond: Cond) -> Option<(Formula, Formula)> {
    let cmp = state.extra.as_ref()?;
    let (a, b) = (&cmp.left, &cmp.right);
    let bounded = in_word(state, base, a) && in_word(state, base, b);
    match cond {
        Cond::Eq | Cond::Ne => {
            let equal = if bounded {
                Formula::eq(a, b)?
            } else {
                congruence(a, b)?
            };
            Some(crate::transfer::branch_guards(equal, cond == Cond::Eq))
        }
        Cond::Cs | Cond::Cc if bounded => Some(if cond == Cond::Cs {
            (Formula::le(b, a)?, Formula::lt(a, b)?)
        } else {
            (Formula::lt(a, b)?, Formula::le(b, a)?)
        }),
        Cond::Hi | Cond::Ls if bounded => Some(if cond == Cond::Hi {
            (Formula::lt(b, a)?, Formula::le(a, b)?)
        } else {
            (Formula::le(a, b)?, Formula::lt(b, a)?)
        }),
        _ => None,
    }
}

fn conditional_edges(
    state: &Ty,
    target: usize,
    fallthrough: usize,
    guards: Option<(Formula, Formula)>,
) -> Step<Ty, Ty> {
    let (yes, no) = guards.map_or((None, None), |(yes, no)| (Some(yes), Some(no)));
    Step::Edges(crate::transfer::branch(
        state,
        [(target, yes), (fallthrough, no)],
        &[],
        |point, facts| {
            let mut point = point.clone();
            point.facts.splice(0..0, facts);
            Some(point)
        },
    ))
}

fn memory_address(
    state: &Ty,
    facts: &[Formula],
    mode: &AddrMode,
    data: u8,
) -> Option<(Lin, Option<(u8, Lin)>)> {
    let (base, offset, indexing) = match *mode {
        AddrMode::Offset { rn, imm } => (rn, Lin::konst(imm as i128), Indexing::Offset),
        AddrMode::PreIndex { rn, imm } => (rn, Lin::konst(imm as i128), Indexing::Before),
        AddrMode::PostIndex { rn, imm } => (rn, Lin::konst(imm as i128), Indexing::After),
        AddrMode::RegOffset { rn, rm, shift } if shift < 32 => {
            (rn, state.regs.get(&rm)?.scale(1i128 << shift)?, Indexing::Offset)
        }
        _ => return None,
    };
    let (address, writeback) = crate::transfer::address(
        state.regs.get(&base)?.clone(),
        &offset,
        indexing,
        || Err(()),
    )
    .ok()?;
    if let Some(value) = &writeback {
        if base == data || base >= PC {
            return None;
        }
        if base == SP && !entails(state, facts, &Formula::Dvd(4, value.clone())) {
            return None;
        }
    }
    Some((address, writeback.map(|value| (base, value))))
}

#[derive(Clone, Copy)]
enum Memory {
    Borrowed,
    Stack,
}

fn memory_region(
    state: &Ty,
    base: &[Formula],
    sig: &Sig,
    stack_start: &Lin,
    access: Access<'_>,
    align: u8,
    write: bool,
) -> Option<Memory> {
    let prove = |goal: &Formula| entails(state, base, goal);
    if align > 1 && !prove(&Formula::Dvd(align as i128, access.address.clone())) {
        return None;
    }
    let borrowed = sig.borrow.iter().any(|clause| {
        let CapKind::Bytes {
            base: start,
            len,
            mode,
            ..
        } = &clause.kind
        else {
            return false;
        };
        (!write || *mode == Mode::Rw)
            && access
                .covered(
                    (start, len),
                    &clause.guard,
                    AccessProof::BoundsThenGuard,
                    |_, goal| prove(goal),
                )
                .unwrap_or(false)
    });
    if borrowed {
        return Some(Memory::Borrowed);
    }
    access
        .covered(
            (stack_start, &Lin::konst(sig.stack)),
            &Formula::True,
            AccessProof::BoundsThenGuard,
            |_, goal| prove(goal),
        )
        .is_some_and(|covered| covered)
        .then_some(Memory::Stack)
}

fn stack_block(
    state: &mut Ty,
    base: &[Formula],
    entry_sp: &Lin,
    budget: i128,
    regs: &[u8],
    pop: bool,
) -> Option<Option<Lin>> {
    if regs.is_empty() || regs.iter().any(|&reg| reg == SP)
        || regs.windows(2).any(|pair| pair[0] >= pair[1])
    {
        return None;
    }
    let sp = state.regs.get(&SP)?;
    let size = 4 * regs.len() as i128;
    let position = sp.sub(entry_sp)?.as_const()?;
    let low = if pop { position } else { position.checked_sub(size)? };
    if low < -budget || low.checked_add(size)? > 0
        || !entails(state, base, &Formula::Dvd(4, sp.clone()))
    {
        return None;
    }
    let mut target = None;
    for (index, &reg) in regs.iter().enumerate() {
        let offset = low + 4 * index as i128;
        if pop {
            let value = state.slots.wide.get(&offset)?.clone();
            if reg == PC {
                target = Some(value);
            } else {
                state.regs.insert(reg, value);
            }
        } else {
            let value = state.regs.get(&reg).cloned();
            state.slots.wide = slots_after_write(&state.slots.wide, Some(offset), 4, 4, value);
        }
    }
    state.regs.insert(SP, entry_sp.add_const(if pop { low + size } else { low })?);
    Some(target)
}

fn effect(instr: &Instr) -> Option<(u8, AddSub<u8>)> {
    use Operand::{Immediate, Register, ScaledRegister};
    let (rd, lhs, rhs, subtract) = match *instr {
        Instr::MovImm { rd, imm, .. } => (
            rd,
            Immediate(0),
            Immediate((imm as i128).rem_euclid(WORD)),
            false,
        ),
        Instr::Movw { rd, imm } => (rd, Immediate(0), Immediate(imm as i128), false),
        Instr::MovReg { rd, rm, .. } if rm < PC => (rd, Register(rm), Immediate(0), false),
        Instr::AddImm { rd, rn, imm, .. } | Instr::SubImm { rd, rn, imm, .. } if rn < PC => (
            rd,
            Register(rn),
            Immediate((imm as i128).rem_euclid(WORD)),
            matches!(instr, Instr::SubImm { .. }),
        ),
        Instr::AddReg {
            rd,
            rn,
            rm,
            ref shift,
            ..
        }
        | Instr::SubReg {
            rd,
            rn,
            rm,
            ref shift,
            ..
        } if rn < PC && rm < PC => {
            let rhs = match shift {
                None => Register(rm),
                Some((super::parse::ShiftKind::Lsl, amount)) if *amount < 32 => {
                    ScaledRegister(rm, 1i128 << amount)
                }
                _ => return None,
            };
            (rd, Register(rn), rhs, matches!(instr, Instr::SubReg { .. }))
        }
        _ => return None,
    };
    let stack_adjustment = matches!(
        instr,
        Instr::AddImm { rn: SP, .. } | Instr::SubImm { rn: SP, .. }
    );
    (rd < SP || rd == LR || rd == SP && stack_adjustment)
        .then_some((rd, AddSub { lhs, rhs, subtract }))
}

fn supported_signature(sig: &Sig) -> bool {
    !(sig.partial
        || sig.syscall
        || sig.frame.is_some()
        || !sig.take.is_empty()
        || !sig.give.is_empty()
        || sig.borrow.iter().any(|clause| {
            clause.guard != Formula::True
                || !clause.exit_fields().is_empty()
                || !matches!(&clause.kind, CapKind::Bytes { heap: false, fields, u8s, .. }
                    if fields.is_empty() && u8s.is_empty())
        })
        || sig.ins.iter().any(|(reg, _)| reg.0 >= LR)
        || sig.outs.iter().any(|(reg, _)| reg.0 >= PC))
}

fn call(
    state: &mut Ty,
    names: &mut Names,
    callee: &Sig,
    caller: &Sig,
    base: &[Formula],
    entry_sp: &Lin,
    stack_start: &Lin,
    line: usize,
) -> Result<(), CheckError> {
    let error = |rule, message| CheckError::new(rule, line, message);
    let prove = |goal: &Formula| entails(state, base, goal);
    let le = |a: &Lin, b: &Lin| Formula::le(a, b).is_some_and(|g| prove(&g));
    let sp = state.regs.get(&SP).filter(|sp| {
        prove(&Formula::Dvd(8, (*sp).clone()))
            && le(sp, entry_sp)
            && sp.add_const(-callee.stack).is_some_and(|low| le(stack_start, &low))
    }).ok_or_else(|| error(Rule::CallStack, "callee stack must fit and be 8-byte aligned"))?;
    let mut input = BTreeMap::new();
    crate::point::seed_bindings(
        &mut input,
        &callee.params,
        callee.ins.iter().filter_map(|(r, expected)| {
            state.regs.get(&r.0).map(|actual| (expected, actual))
        }),
    );
    if callee.params.iter().any(|param| !input.contains_key(param)) {
        return Err(error(Rule::CallInst, "cannot infer callee parameters"));
    }
    check_register_contract(&callee.ins, &callee.pre, &input, |r| state.regs.get(&r.0), |goal| {
        match goal {
            ContractGoal::Register(have, want) => equivalent(state, base, have, want),
            ContractGoal::Condition(goal) => prove(goal),
        }
    }).map_err(|failure| match failure {
        ContractFailure::Register(_) => error(Rule::CallArg, "callee input binding does not follow"),
        ContractFailure::Condition(_) => error(Rule::CallPre, "callee precondition does not follow"),
    })?;
    let mut loans = Vec::new();
    for clause in &callee.borrow {
        let CapKind::Bytes { base: address, len, mode, .. } = &clause.kind else {
            return Err(error(Rule::CallCap, "expected a byte borrow"));
        };
        let (address, length, end) = crate::transfer::instantiated_range(address, len, &input)
            .ok_or_else(|| error(Rule::CallCap, "overflow in callee borrow"))?;
        let zero = Lin::konst(0);
        if !le(&zero, &address) || !le(&zero, &length) || !le(&end, &Lin::konst(WORD))
            || !caller.borrow.iter().any(|clause| match &clause.kind {
                CapKind::Bytes {base, len, mode: caller_mode, ..} => {
                    caller_mode.permits(*mode)
                        && le(base, &address)
                        && base.add(len).is_some_and(|limit| le(&end, &limit))
                }
                _ => false,
            })
        {
            return Err(error(Rule::CallCap, "callee borrow is outside caller permissions"));
        }
        for (other_start, other_end, other_mode) in &loans {
            if (*mode == Mode::Rw || *other_mode == Mode::Rw)
                && !le(&end, other_start) && !le(other_end, &address)
            {
                return Err(error(Rule::CallCap, "callee mutable borrows may overlap"));
            }
        }
        loans.push((address, end, *mode));
    }

    let slots = crate::point::stable_slots(&state.slots.wide, std::iter::empty(), |offset| {
        entry_sp.add_const(offset).is_some_and(|address| le(sp, &address))
    });
    let overflow = || error(Rule::Syntax, "overflow in call result");
    let (regs, output) = crate::program::call_registers(
        names,
        callee,
        input,
        |names, _, _| names.fresh("x"),
        |_| state.regs.iter().filter(|(r, _)| **r != LR && KEPT.contains(r))
            .map(|(&r, value)| (r, value.clone())).collect::<BTreeMap<_, _>>(),
        |regs, r, value| { regs.insert(r.0, value); },
        overflow,
    )?;
    for fact in &callee.post {
        state.facts.push(fact.map_lin(&mut |e| e.subst_all(&output)).ok_or_else(overflow)?);
    }
    state.regs = regs;
    state.slots.wide = slots;
    state.extra = None;
    Ok(())
}

pub(super) fn function(
    func: &Func,
    sig: &Sig,
    signatures: &BTreeMap<String, Sig>,
    names: &mut Names,
) -> Result<Record, CheckError> {
    let error = |rule, line, message: &str| CheckError::new(rule, line, message);
    if !supported_signature(sig) {
        return Err(error(Rule::Profile, sig.line, "signature outside the Thumb profile"));
    }
    let count = func.instrs.len();
    if count == 0 {
        return Err(error(Rule::Cfg, func.line, "empty Thumb function"));
    }

    let kept: Vec<_> = KEPT
        .into_iter()
        .map(|r| (r, names.fresh(Target::Thumb.reg_name(Reg(r)))))
        .collect();
    let mut entry = Ty {
        regs: kept.iter().map(|&(r, v)| (r, Lin::var(v))).collect(),
        facts: sig.pre.clone(),
        ..Default::default()
    };
    for (r, value) in &sig.ins {
        if let Some(existing) = entry.regs.get(&r.0) {
            entry
                .facts
                .push(congruence(existing, value).ok_or_else(|| {
                    error(Rule::Syntax, sig.line, "overflow in an entry binding")
                })?);
        } else {
            entry.regs.insert(r.0, value.clone());
        }
    }
    let mut base: Vec<_> = sig
        .borrow
        .iter()
        .map(|clause| {
            capability_facts(
                &clause.guard,
                &clause.kind,
                CapabilityValidity::RangeBounds,
                WORD,
            )
            .ok_or_else(|| error(Rule::Sig, sig.line, "overflow in capability bounds"))
        })
        .collect::<Result<_, _>>()?;
    let entry_sp = &entry.regs[&SP];
    let stack_start = entry_sp
        .add_const(-sig.stack)
        .ok_or_else(|| error(Rule::Sig, sig.line, "overflow in the stack range"))?;
    base.extend([
        Formula::le(&Lin::konst(sig.stack), entry_sp).unwrap(),
        Formula::lt(entry_sp, &Lin::konst(WORD)).unwrap(),
        Formula::Dvd(8, entry_sp.clone()),
    ]);
    let entry_lr = entry.regs[&LR].clone();
    base.extend(Formula::unsigned_bounds(&entry_lr, WORD).unwrap());
    let entry_sp = entry_sp.clone();
    let slot = |address: &Lin| address.sub(&entry_sp).and_then(|offset| offset.as_const());
    let target_index = |index: usize, label: &str| {
        func.labels.get(label).copied().filter(|&target| target < count)
            .ok_or_else(|| error(Rule::Cfg, func.instrs[index].line, "branch target outside function"))
    };
    let successors = func.instrs.iter().enumerate().map(|(index, p)| {
        let mut next = Vec::new();
        match &p.instr {
            Instr::B { target } => next.push(target_index(index, target)?),
            Instr::BCond { target, .. } | Instr::Cbz { target, .. } => {
                next.push(target_index(index, target)?);
                next.extend((index + 1 < count).then_some(index + 1));
            }
            Instr::Bx { .. } | Instr::Pop { pop_pc: true, .. } => {}
            _ => next.extend((index + 1 < count).then_some(index + 1)),
        }
        Ok(next)
    }).collect::<Result<_, CheckError>>()?;
    let layout = crate::cfg::interval_layout(successors, |_, _| Ok::<_, CheckError>(()))?;
    let spans = crate::cfg::loop_spans(&layout.bodies, |index| index);
    if let Some(head) = crate::cfg::crossing_loop(&spans) {
        return Err(error(Rule::Cfg, func.instrs[head].line, "crossing loop intervals"));
    }
    for (from, next) in layout.successors.iter().enumerate() {
        if next.iter().any(|&to| spans.iter().any(|span| span.enters_middle(from, to))) {
            return Err(error(Rule::Cfg, func.instrs[from].line, "edge enters the middle of a loop"));
        }
    }
    let mut invariants = BTreeMap::new();
    let mut loops = Vec::new();
    for (index, p) in func.instrs.iter().enumerate() {
        let annotation = match (layout.bodies.get(&index), p.annots.as_slice()) {
            (None, []) => continue,
            (Some(_), [(_, crate::syntax::Annot::Inv(inv))]) if inv.is_loop => inv,
            _ => return Err(error(Rule::LoopInv, p.line, "expected one invariant per Thumb loop head")),
        };
        let mut scope = sig.src_names.iter().filter(|(var, _)| sig.params.contains(var))
            .map(|(&var, name)| (name.clone(), var))
            .collect::<crate::sig::Scope>();
        let vars = crate::sig::bind_point_variables(&annotation.vars, &mut scope, names);
        let (mut facts, measure) = crate::sig::point_constraints(annotation, &scope)
            .map_err(|msg| CheckError::new(Rule::LoopInv, p.line, msg))?;
        let measure = measure.ok_or_else(|| error(Rule::LoopDecreases, p.line, "missing decreases measure"))?;
        let binding = |binding: &crate::syntax::SRegTy, facts: &mut Vec<Formula>| {
            let expr = binding.expr.as_ref().ok_or_else(|| error(
                Rule::LoopInv, p.line, "an invariant binding needs an affine expression",
            ))?;
            let value = crate::sig::lin(expr, &scope)
                .map_err(|msg| CheckError::new(Rule::LoopInv, p.line, msg))?;
            if let Some(range) = binding.range {
                facts.push(crate::sig::range_fact(range, &value));
            }
            Ok(value)
        };
        let mut regs: BTreeMap<_, _> = kept.iter().map(|&(reg, var)| (reg, Lin::var(var))).collect();
        for reg in &annotation.regs {
            if reg.reg.0 >= PC {
                return Err(error(Rule::LoopInv, p.line, "invariants cannot bind PC"));
            }
            regs.insert(reg.reg.0, binding(reg, &mut facts)?);
        }
        let mut wide = BTreeMap::new();
        for (offset, width, slot_binding) in &annotation.slots {
            let offset = regs.get(&SP).and_then(|sp| sp.sub(&entry_sp))
                .and_then(|sp| sp.add_const(*offset)).and_then(|address| address.as_const())
                .filter(|_| *width == 4)
                .ok_or_else(|| error(Rule::LoopInv, p.line, "expected a 4-byte slot at a fixed stack offset"))?;
            wide.insert(offset, binding(slot_binding, &mut facts)?);
        }
        loops.push(Loop {
            head: index,
            last: *layout.bodies[&index].last().unwrap(),
            vars: vars.clone(),
            measure: measure.clone(),
        });
        invariants.insert(index, crate::point::Annotation {
            state: Ty { regs, facts, slots: StackSlots { wide, narrow: () }, ..Default::default() },
            bound: vars,
            measure: Some(measure),
            line: p.line,
            extra: (),
        });
    }
    let check_invariant = |names: &mut Names, target: usize, incoming: &Ty| {
        let invariant = &invariants[&target];
        let fail = || error(Rule::LoopInv, invariant.line, "incoming edge does not establish the invariant");
        invariant.check_edge(names, incoming, |_, ann, source| {
            let mut subst = BTreeMap::new();
            crate::point::seed_bindings(&mut subst, &ann.bound, ann.state.regs.iter()
                .filter_map(|(reg, expected)| source.regs.get(reg).map(|actual| (expected, actual))));
            crate::point::seed_bindings(&mut subst, &ann.bound, ann.state.slots.wide.iter()
                .filter_map(|(slot, expected)| source.slots.wide.get(slot).map(|actual| (expected, actual))));
            if ann.bound.iter().any(|v| !subst.contains_key(v)) {
                return Err(fail());
            }
            Ok(subst)
        }, |_, ann, source, subst| {
            crate::point::check_bindings(&source.regs, &ann.state.regs, subst, |a, b| {
                equivalent(source, &base, a, b)
            }).map_err(|_| fail())?;
            crate::point::check_bindings(&source.slots.wide, &ann.state.slots.wide, subst, |a, b| {
                equivalent(source, &base, a, b)
            }).map_err(|_| fail())?;
            crate::point::check_facts(&ann.state.facts, subst, |fact| entails(source, &base, fact))
                .map_err(|_| fail())
        })
    };
    let mut points = vec![None; count];
    check_points(
        names,
        layout.order,
        count,
        entry,
        |names, index, incoming| {
            let state = match incoming.as_slice() {
                [] => None,
                edges if invariants.contains_key(&index) => {
                    for edge in edges {
                        check_invariant(names, index, edge)?;
                    }
                    Some(invariants[&index].state.clone())
                }
                [state] => Some(state.clone()),
                [first, peers @ ..] => {
                    let (facts, wide) = first.join_facts_and_slots(peers, |fact| fact);
                    Some(Ty {
                        regs: crate::point::join_sparse_registers(
                            &first.regs,
                            peers.iter().map(|p| &p.regs),
                            |_| names.fresh("x"),
                        ),
                        facts,
                        slots: StackSlots { wide, narrow: () },
                        extra: crate::point::agreed(&first.extra, peers.iter().map(|p| &p.extra))
                            .flatten(),
                        ..Default::default()
                    })
                }
            };
            points[index] = state.clone();
            Ok(state)
        },
        |names, index, mut state| {
            let p = &func.instrs[index];
            match &p.instr {
                Instr::Bx { rm: LR, cond: None } => {
                    if !state.regs.get(&LR).is_some_and(|value| {
                        equivalent(&state, &base, value, &entry_lr)
                    }) {
                        return Err(error(Rule::RetPreserved, p.line, "lr does not hold the return address"));
                    }
                    return Ok(Step::Return(state));
                }
                Instr::Push { regs } => {
                    stack_block(&mut state, &base, &entry_sp, sig.stack, regs, false)
                        .ok_or_else(|| error(Rule::StackShape, p.line, "push exceeds the aligned stack frame"))?;
                }
                Instr::Pop { regs, pop_pc } => {
                    let mut regs = regs.clone();
                    if *pop_pc {
                        if regs.contains(&LR) {
                            return Err(error(Rule::Profile, p.line, "pop cannot restore both lr and pc"));
                        }
                        regs.push(PC);
                    }
                    let target = stack_block(&mut state, &base, &entry_sp, sig.stack, &regs, true)
                        .ok_or_else(|| error(Rule::StackShape, p.line, "pop requires known aligned stack slots"))?;
                    if let Some(target) = target {
                        if !equivalent(&state, &base, &target, &entry_lr) {
                            return Err(error(Rule::RetPreserved, p.line, "popped pc does not hold the return address"));
                        }
                        return Ok(Step::Return(state));
                    }
                }
                Instr::B { target } => {
                    return Ok(Step::Edges(vec![(target_index(index, target)?, state)]));
                }
                Instr::Cbz { nz, rn, target } => {
                    let target = target_index(index, target)?;
                    let guards = state.regs.get(rn).map(|value| {
                        let bounded = in_word(&state, &base, value);
                        let zero = if bounded {
                            Formula::Eq(value.clone())
                        } else {
                            Formula::Dvd(WORD, value.clone())
                        };
                        crate::transfer::branch_guards(zero, !nz)
                    });
                    return Ok(conditional_edges(&state, target, index + 1, guards));
                }
                Instr::BCond { cond, target } => {
                    return Ok(conditional_edges(
                        &state,
                        target_index(index, target)?,
                        index + 1,
                        condition(&state, &base, *cond),
                    ));
                }
                Instr::Bl { target } => {
                    let callee = signatures.get(target)
                        .filter(|sig| sig.kind == crate::syntax::FnKind::Safe && supported_signature(sig))
                        .ok_or_else(|| error(Rule::CallSig, p.line, "expected a safe Thumb callee signature"))?;
                    call(&mut state, names, callee, sig, &base, &entry_sp, &stack_start, p.line)?;
                }
                Instr::Movt { rd, imm } if *rd < SP || *rd == LR => {
                    let old = state.regs.get(rd).and_then(Lin::as_const).ok_or_else(|| {
                        error(
                            Rule::Profile,
                            p.line,
                            "movt requires a constant prior register value",
                        )
                    })?;
                    state
                        .regs
                        .insert(*rd, crate::transfer::replace_halfword(old, *imm, 16, true));
                }
                Instr::CmpImm { rn, imm } => {
                    state.extra = state.regs.get(rn).map(|left| Compare {
                        left: left.clone(),
                        right: Lin::konst((*imm as i128).rem_euclid(WORD)),
                    });
                }
                Instr::CmpReg { rn, rm } => {
                    state.extra =
                        state
                            .regs
                            .get(rn)
                            .zip(state.regs.get(rm))
                            .map(|(left, right)| Compare {
                                left: left.clone(),
                                right: right.clone(),
                            });
                }
                Instr::Load {
                    rt,
                    width,
                    align,
                    signed,
                    mode,
                } => {
                    let (address, writeback) = memory_address(&state, &base, mode, *rt).ok_or_else(|| {
                        error(
                            Rule::Profile,
                            p.line,
                            "unsupported or unknown Thumb load address",
                        )
                    })?;
                    let access = Access {
                        address: &address,
                        width: *width as i128,
                    };
                    if *rt == SP || *rt >= PC
                        || memory_region(&state, &base, sig, &stack_start, access, *align, false)
                            .is_none()
                    {
                        return Err(error(
                            Rule::MemBounds,
                            p.line,
                            "load is not covered by an aligned byte range",
                        ));
                    }
                    if let Some((reg, value)) = writeback {
                        state.regs.insert(reg, value);
                    }
                    if *width == 4
                        && let Some(value) = slot(&address)
                            .and_then(|offset| state.slots.wide.get(&offset))
                            .cloned()
                    {
                        state.regs.insert(*rt, value);
                        return Ok(Step::Edges(vec![(index + 1, state)]));
                    }
                    let value = Lin::var(names.fresh("x"));
                    let extension = if *signed {
                        crate::transfer::LoadExtension::Word
                    } else {
                        crate::transfer::LoadExtension::Zero
                    };
                    let (_, bound) = crate::transfer::load_limits(4, *width as i128, extension);
                    state
                        .facts
                        .splice(0..0, Formula::unsigned_bounds(&value, bound).unwrap());
                    state.regs.insert(*rt, value);
                }
                Instr::Store {
                    rt,
                    width,
                    align,
                    mode,
                } => {
                    let (address, writeback) = memory_address(&state, &base, mode, *rt).ok_or_else(|| {
                        error(
                            Rule::Profile,
                            p.line,
                            "unsupported or unknown Thumb store address",
                        )
                    })?;
                    let access = Access {
                        address: &address,
                        width: *width as i128,
                    };
                    let region =
                        memory_region(&state, &base, sig, &stack_start, access, *align, true)
                            .ok_or_else(|| {
                                error(
                                    Rule::MemWrite,
                                    p.line,
                                    "store is not covered by an aligned writable range",
                                )
                            })?;
                    if matches!(region, Memory::Stack) {
                        let offset = slot(&address);
                        let value = offset
                            .filter(|off| off % 4 == 0)
                            .and_then(|_| state.regs.get(rt))
                            .cloned();
                        state.slots.wide =
                            slots_after_write(&state.slots.wide, offset, *width as i128, 4, value);
                    }
                    if let Some((reg, value)) = writeback {
                        state.regs.insert(reg, value);
                    }
                }
                instr => {
                    let (dest, lowered) = effect(instr).ok_or_else(|| {
                        error(
                            Rule::Profile,
                            p.line,
                            "instruction outside the Thumb profile",
                        )
                    })?;
                    let result = lowered
                        .evaluate(|r| state.regs.get(&r).cloned())
                        .map_err(|_| {
                            error(Rule::Syntax, p.line, "overflow in an index expression")
                        })?
                        .ok_or_else(|| {
                            error(Rule::Profile, p.line, "register operand has no known value")
                        })?;
                    if dest == SP && !entails(&state, &base, &Formula::Dvd(4, result.value.clone()))
                    {
                        return Err(error(
                            Rule::StackShape,
                            p.line,
                            "stack adjustment is not aligned",
                        ));
                    }
                    match instr {
                        Instr::MovImm {
                            set_flags: true, ..
                        }
                        | Instr::MovReg {
                            set_flags: true, ..
                        }
                        | Instr::AddImm {
                            set_flags: true, ..
                        }
                        | Instr::SubImm {
                            set_flags: true, ..
                        }
                        | Instr::AddReg {
                            set_flags: true, ..
                        }
                        | Instr::SubReg {
                            set_flags: true, ..
                        } => {
                            state.extra = None;
                        }
                        _ => {}
                    }
                    state.regs.insert(dest, result.value);
                }
            }
            Ok(Step::Edges(vec![(index + 1, state)]))
        },
        |_, index, state| {
            let line = func.instrs[index].line;
            if let Some((reg, _)) = changed_preserved(
                kept.iter().copied().filter(|&(reg, _)| reg != LR),
                |r| state.regs.get(&r),
                |a, b| equivalent(&state, &base, a, b),
            ) {
                return Err(CheckError::new(
                    Rule::RetPreserved,
                    line,
                    format!(
                        "{} does not hold its entry value",
                        Target::Thumb.reg_name(Reg(reg)),
                    ),
                ));
            }
            let mut output = BTreeMap::new();
            crate::point::seed_bindings(
                &mut output,
                &sig.out_vars,
                sig.outs.iter().filter_map(|(r, expected)| {
                    state.regs.get(&r.0).map(|actual| (expected, actual))
                }),
            );
            check_register_contract(&sig.outs, &sig.post, &output, |r| state.regs.get(&r.0), |goal| match goal {
                ContractGoal::Register(have, want) => equivalent(&state, &base, have, want),
                ContractGoal::Condition(goal) => entails(&state, &base, goal),
            }).map_err(|failure| {
                let message = match failure {
                    ContractFailure::Register(_) => "return register does not satisfy its output binding",
                    ContractFailure::Condition(_) => "return postcondition does not follow",
                };
                error(Rule::RetOut, line, message)
            })
        },
        |_, index| {
            error(
                Rule::Cfg,
                func.instrs[index].line,
                "control falls off the end of the function",
            )
        },
        |_, from, to| to <= from,
        |names, from, to, state| {
            let substitution = check_invariant(names, to, &state)?;
            let measure = invariants[&to].measure.as_ref().unwrap();
            crate::transfer::check_decrease(
                measure, &substitution, crate::transfer::DecreaseProof::SeparateGoals,
                |fact| entails(&state, &base, fact),
            ).map_err(|_| error(Rule::LoopDecreases, func.instrs[from].line, "loop measure must be nonnegative and decrease"))
        },
    )?;
    Ok(Record {
        loops,
        kept,
        points,
        fresh: names.len(),
    })
}
