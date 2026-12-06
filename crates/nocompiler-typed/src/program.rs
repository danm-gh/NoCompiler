//! Signature preparation for both typed program checkers.

use crate::diagnostic::{CheckError, Rule};
use crate::formula::Formula;
use crate::isa::Reg;
use crate::lin::{Lin, Names, TWO64, Var};
use crate::sig::{self, CapKind, Scope, Sig, SigCap};
use crate::syntax::{FnKind, SSig};
use crate::target::Target;
use std::collections::{BTreeMap, BTreeSet, btree_map::Entry};

pub(crate) fn data_symbol(names: &mut Names, name: &str) -> Var {
    let clean: String = name
        .chars()
        .filter(|c| c.is_alphanumeric() || *c == '_')
        .collect();
    names.fresh(&format!("ℓ{clean}"))
}

pub(crate) fn symbol_scope(symbols: &BTreeMap<String, Var>) -> Scope {
    symbols
        .iter()
        .map(|(name, v)| (format!("@{name}"), *v))
        .collect()
}

pub(crate) fn resolve_signatures(
    declarations: &[(SSig, usize)],
    target: Target,
    names: &mut Names,
    symbols: &Scope,
    reject_duplicates: bool,
    qualify_error: impl Fn(&str, String) -> String,
) -> (BTreeMap<String, Sig>, Vec<CheckError>) {
    let mut signatures = BTreeMap::new();
    let mut errors = Vec::new();
    for (declaration, line) in declarations {
        let entry = signatures.entry(declaration.name.clone());
        let result = if reject_duplicates && matches!(entry, Entry::Occupied(_)) {
            Err(format!("two signatures for '{}'", declaration.name))
        } else {
            sig::resolve_for(declaration, *line, names, symbols, target)
                .map_err(|message| qualify_error(&declaration.name, message))
        };
        match result {
            Ok(sig) => {
                signatures.insert(declaration.name.clone(), sig);
            }
            Err(msg) => errors.push(CheckError {
                rule: Rule::Sig,
                line: *line,
                msg,
                callee: None,
            }),
        }
    }
    (signatures, errors)
}

/// Visit the input or output bindings in signature order after substitution.
pub(crate) fn with_register_bindings<E>(
    bindings: &[(Reg, Lin)],
    subst: &BTreeMap<Var, Lin>,
    overflow: impl Fn() -> E,
    mut visit: impl FnMut(Reg, Lin) -> Result<(), E>,
) -> Result<(), E> {
    for (reg, value) in bindings {
        let expected = value.subst_all(subst).ok_or_else(&overflow)?;
        visit(*reg, expected)?;
    }
    Ok(())
}

pub(crate) fn data_address_facts(address: &Lin, size: i128, align: i128) -> Vec<Formula> {
    let mut facts = vec![
        Formula::Ge(address.clone()),
        Formula::le(&address.add_const(size).unwrap(), &Lin::konst(TWO64)).unwrap(),
    ];
    if align > 1 {
        facts.push(Formula::Dvd(align, address.clone()));
    }
    facts
}

pub(crate) fn stack_entry_facts(sp: &Lin, budget: i128) -> [Formula; 2] {
    [
        Formula::Dvd(16, sp.clone()),
        Formula::le(&Lin::konst(budget), sp).unwrap(),
    ]
}

/// Check declared bodies in source order. A declaration without a safety
/// obligation contributes its summary without running the body checker.
pub(crate) fn check_declared<C, Body, Summary>(
    context: &mut C,
    bodies: &[Body],
    signature: impl Fn(&C, &Body) -> Option<Sig>,
    summary: impl Fn(&Body, &Sig) -> Summary,
    mut check_safe: impl FnMut(&mut C, &Body, Sig, &mut Summary),
) -> Vec<Summary> {
    bodies
        .iter()
        .filter_map(|body| {
            let sig = signature(context, body)?;
            let mut result = summary(body, &sig);
            if sig.kind == FnKind::Safe {
                check_safe(context, body, sig, &mut result);
            }
            Some(result)
        })
        .collect()
}

/// Extend the call's parameter instantiation with the callee result witnesses.
/// The ISA supplies their numbering and human-readable names.
fn call_outputs(
    callee: &Sig,
    mut input: BTreeMap<Var, Lin>,
    mut fresh: impl FnMut(usize, Var) -> Var,
) -> BTreeMap<Var, Lin> {
    for (index, &variable) in callee.out_vars.iter().enumerate() {
        input.insert(variable, Lin::var(fresh(index, variable)));
    }
    input
}

/// Build the register state after a call. Allocate result witnesses before
/// the ABI initializes clobbers, then install the signature's output bindings.
pub(crate) fn call_registers<C, R, E>(
    context: &mut C,
    signature: &Sig,
    input: BTreeMap<Var, Lin>,
    mut fresh: impl FnMut(&mut C, usize, Var) -> Var,
    initialize: impl FnOnce(&mut C) -> R,
    mut write: impl FnMut(&mut R, Reg, Lin),
    overflow: impl Fn() -> E,
) -> Result<(R, BTreeMap<Var, Lin>), E> {
    let substitution = call_outputs(signature, input, |i, v| fresh(context, i, v));
    let mut registers = initialize(context);
    with_register_bindings(&signature.outs, &substitution, overflow, |reg, value| {
        write(&mut registers, reg, value);
        Ok(())
    })?;
    Ok((registers, substitution))
}

/// Return the first preserved register whose entry value cannot be established.
pub(crate) fn changed_preserved<'a, R: Copy>(
    entry: impl IntoIterator<Item = (R, Var)>,
    mut read: impl FnMut(R) -> Option<&'a Lin>,
    mut equal: impl FnMut(&Lin, &Lin) -> bool,
) -> Option<(R, Option<&'a Lin>)> {
    for (reg, variable) in entry {
        let value = read(reg);
        if !value.is_some_and(|actual| equal(actual, &Lin::var(variable))) {
            return Some((reg, value));
        }
    }
    None
}

pub(crate) enum ContractGoal<'a> {
    Register(&'a Lin, &'a Lin),
    Condition(&'a Formula),
}

pub(crate) enum ContractFailure<'a> {
    Register(crate::point::BindingMismatch<'a, Reg>),
    Condition(Option<Formula>),
}

pub(crate) struct CallSite<'a> {
    pub(crate) target: Target,
    pub(crate) names: &'a Names,
    pub(crate) description: &'a str,
    pub(crate) line: usize,
    pub(crate) syscall: bool,
}

impl ContractFailure<'_> {
    pub(crate) fn diagnostic(
        self,
        site: CallSite<'_>,
        detail: impl FnOnce() -> String,
        overflow: impl FnOnce() -> CheckError,
    ) -> CheckError {
        use crate::point::BindingMismatch;
        let CallSite {
            target,
            names,
            description,
            line,
            syscall,
        } = site;
        let rule = |ordinary| if syscall { Rule::Syscall } else { ordinary };
        match self {
            Self::Register(BindingMismatch::Overflow) | Self::Condition(None) => overflow(),
            Self::Register(BindingMismatch::Value {
                key,
                actual,
                expected,
            }) => {
                let have =
                    actual.map_or_else(|| "unknown".into(), |v| v.display(names).to_string());
                let register = target.reg_name(key);
                let want = expected.display(names);
                CheckError::new(
                    rule(Rule::CallArg),
                    line,
                    format!(
                        "{description}: {register} is {have} but the signature needs {want}{}",
                        detail()
                    ),
                )
            }
            Self::Condition(Some(goal)) => CheckError::new(
                rule(Rule::CallPre),
                line,
                format!(
                    "{description}: the precondition {} does not follow{}",
                    goal.display(names),
                    detail()
                ),
            ),
        }
    }
}

/// Check register bindings and then the corresponding signature conditions.
pub(crate) fn check_register_contract<'a>(
    registers: &'a [(Reg, Lin)],
    conditions: &[Formula],
    substitution: &BTreeMap<Var, Lin>,
    read: impl Fn(Reg) -> Option<&'a Lin>,
    mut prove: impl FnMut(ContractGoal<'_>) -> bool,
) -> Result<(), ContractFailure<'a>> {
    let bindings = registers
        .iter()
        .map(|(reg, value)| (*reg, read(*reg), value));
    crate::point::check_values(bindings, substitution, |_, actual, expected| {
        prove(ContractGoal::Register(actual, expected))
    })
    .map_err(ContractFailure::Register)?;
    crate::point::check_facts(conditions, substitution, |goal| {
        prove(ContractGoal::Condition(goal))
    })
    .map_err(ContractFailure::Condition)
}

pub(crate) fn check_partial_call(
    caller: &Sig,
    callee: &Sig,
    line: usize,
    description: &str,
) -> Result<(), CheckError> {
    if callee.partial && !caller.partial {
        return Err(CheckError::new(
            Rule::CallPartial,
            line,
            format!("{description}: a function that is not 'partial' cannot call a 'partial' one"),
        ));
    }
    if callee.exits && !caller.exits {
        return Err(CheckError::new(
            Rule::CallExits,
            line,
            format!(
                "{description}: the callee may end the process ('exits'), so this function's signature needs 'exits'"
            ),
        ));
    }
    Ok(())
}

/// Remove transferred capabilities while keeping surviving identities in order.
pub(crate) fn remove_taken<Id: Copy + Ord, Origin>(
    held: &mut Vec<crate::point::HeldCapability<Id, Origin>>,
    taken: impl IntoIterator<Item = Id>,
) {
    let taken: BTreeSet<_> = taken.into_iter().collect();
    held.retain(|cap| !taken.contains(&cap.id));
}

/// Instantiate capabilities given by a callee in signature order.
pub(crate) fn given_capabilities<'a>(
    signature: &'a Sig,
    substitution: &'a BTreeMap<Var, Lin>,
) -> impl Iterator<Item = Option<SigCap>> + 'a {
    signature
        .give
        .iter()
        .map(|clause| clause.instantiate_output(substitution))
}

/// Update known fields after call writes, then apply unconditional borrow
/// postconditions at the corresponding offsets inside each surviving capability.
pub(crate) fn restore_borrowed_fields<Id: Ord, Origin>(
    held: &mut [crate::point::HeldCapability<Id, Origin>],
    signature: &Sig,
    substitution: &BTreeMap<Var, Lin>,
    mut retained: BTreeMap<Id, BTreeMap<i128, Lin>>,
) -> Option<()> {
    let mut returned = Vec::new();
    for clause in &signature.borrow {
        let CapKind::Bytes { base, len, .. } = &clause.kind else {
            continue;
        };
        if clause.guard != Formula::True {
            continue;
        }
        let fields = clause.exit_fields();
        if !fields.is_empty() {
            returned.push((
                base.subst_all(substitution)?,
                len.subst_all(substitution)?,
                fields
                    .into_iter()
                    .map(|(offset, value)| Some((offset, value.subst_all(substitution)?)))
                    .collect::<Option<BTreeMap<_, _>>>()?,
            ));
        }
    }
    for cap in held {
        let CapKind::Bytes {
            base, len, fields, ..
        } = &mut cap.kind
        else {
            continue;
        };
        if let Some(kept) = retained.remove(&cap.id) {
            *fields = kept;
        }
        for (borrow_base, borrow_len, restored) in returned.iter().rev() {
            let Some(offset) = borrow_base.sub(base).and_then(|d| d.as_const()) else {
                continue;
            };
            let slack = borrow_len
                .add_const(offset)
                .and_then(|end| len.sub(&end))
                .and_then(|d| d.as_const());
            if offset >= 0 && slack.is_some_and(|bytes| bytes >= 0) {
                for (&off, value) in restored {
                    fields.insert(off.checked_add(offset)?, value.clone());
                }
            }
        }
    }
    Some(())
}
