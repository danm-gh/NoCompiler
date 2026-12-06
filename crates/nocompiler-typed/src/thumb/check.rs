//! Lower the acyclic Thumb leaf profile and check it with the shared point walker.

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

pub(super) struct Record {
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

fn memory_address(state: &Ty, mode: &AddrMode) -> Option<Lin> {
    let (base, offset) = match *mode {
        AddrMode::Offset { rn, imm } => (rn, Lin::konst(imm as i128)),
        AddrMode::RegOffset { rn, rm, shift } if shift < 32 => {
            (rn, state.regs.get(&rm)?.scale(1i128 << shift)?)
        }
        _ => return None,
    };
    let (address, _) = crate::transfer::address(
        state.regs.get(&base)?.clone(),
        &offset,
        Indexing::Offset,
        || Err(()),
    )
    .ok()?;
    Some(address)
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

pub(super) fn function(func: &Func, sig: &Sig, names: &mut Names) -> Result<Record, CheckError> {
    let error = |rule, line, message: &str| CheckError::new(rule, line, message);
    let unsupported = || {
        error(
            Rule::Profile,
            sig.line,
            "signature outside the Thumb leaf profile",
        )
    };
    if sig.partial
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
        || sig.ins.iter().chain(&sig.outs).any(|(reg, _)| reg.0 >= PC)
    {
        return Err(unsupported());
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
    let entry_lr = &entry.regs[&LR];
    base.extend(Formula::unsigned_bounds(entry_lr, WORD).unwrap());
    let entry_sp = entry_sp.clone();
    let slot = |address: &Lin| address.sub(&entry_sp).and_then(|offset| offset.as_const());
    let mut points = vec![None; count];
    check_points(
        names,
        0..count,
        count,
        entry,
        |names, index, incoming| {
            let state = match incoming.as_slice() {
                [] => None,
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
            let target_index = |label: &str| {
                func.labels
                    .get(label)
                    .copied()
                    .filter(|&target| target > index && target < count)
                    .ok_or_else(|| {
                        error(
                            Rule::Cfg,
                            p.line,
                            "expected a forward branch within the function",
                        )
                    })
            };
            match &p.instr {
                Instr::Bx { rm: LR, cond: None } => return Ok(Step::Return(state)),
                Instr::B { target } => {
                    return Ok(Step::Edges(vec![(target_index(target)?, state)]));
                }
                Instr::Cbz { nz, rn, target } => {
                    let target = target_index(target)?;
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
                        target_index(target)?,
                        index + 1,
                        condition(&state, &base, *cond),
                    ));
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
                    let address = memory_address(&state, mode).ok_or_else(|| {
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
                    if *rt >= SP
                        || memory_region(&state, &base, sig, &stack_start, access, *align, false)
                            .is_none()
                    {
                        return Err(error(
                            Rule::MemBounds,
                            p.line,
                            "load is not covered by an aligned byte range",
                        ));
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
                    let address = memory_address(&state, mode).ok_or_else(|| {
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
                }
                instr => {
                    let (dest, lowered) = effect(instr).ok_or_else(|| {
                        error(
                            Rule::Profile,
                            p.line,
                            "instruction outside the Thumb leaf profile",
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
                kept.iter().copied(),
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
        |_, _, _| false,
        |_, _, _, _| unreachable!("the leaf profile only lowers forward branches"),
    )?;
    Ok(Record {
        kept,
        points,
        fresh: names.len(),
    })
}
