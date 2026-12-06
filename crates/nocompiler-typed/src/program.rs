//! Signature preparation for both typed program checkers.

use crate::diagnostic::{CheckError, Rule};
use crate::formula::Formula;
use crate::isa::Reg;
use crate::lin::{Lin, Names, TWO64, Var};
use crate::sig::{self, Scope, Sig};
use crate::syntax::{FnKind, SSig};
use crate::target::Target;
use std::collections::{BTreeMap, btree_map::Entry};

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
pub(crate) fn call_outputs(
    callee: &Sig,
    mut input: BTreeMap<Var, Lin>,
    mut fresh: impl FnMut(usize, Var) -> Var,
) -> BTreeMap<Var, Lin> {
    for (index, &variable) in callee.out_vars.iter().enumerate() {
        input.insert(variable, Lin::var(fresh(index, variable)));
    }
    input
}
