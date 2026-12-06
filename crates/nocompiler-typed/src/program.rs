//! Signature preparation for both typed program checkers.

use crate::diagnostic::{CheckError, Rule};
use crate::lin::{Names, Var};
use crate::sig::{self, Scope, Sig};
use crate::syntax::SSig;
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
                entry.insert_entry(sig);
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
