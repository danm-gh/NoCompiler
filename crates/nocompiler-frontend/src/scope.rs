//! Diagnostic call scope from the selected optimized assembly bodies.
use crate::{TextMap, arch::Program, build::Symbols};
use serde_json::{Value, json};
use std::collections::BTreeSet;

pub fn report(
    targets: &TextMap,
    program: &Program,
    symbols: &Symbols,
    external: &TextMap,
) -> Value {
    let entries = targets
        .iter()
        .map(|(path, symbol)| {
            let mut seen = BTreeSet::new();
            let mut selected = BTreeSet::new();
            let mut declared = BTreeSet::new();
            let mut unselected = BTreeSet::new();
            let mut missing = BTreeSet::new();
            let mut indirect = Vec::new();
            let mut pending = vec![symbol.as_str()];
            while let Some(name) = pending.pop() {
                if !seen.insert(name) {
                    continue;
                }
                if program.has_function(name) {
                    selected.insert(name);
                    for (callee, _) in program.calls_of(name) {
                        pending.push(callee);
                    }
                    for (line, reg_name, off) in program.indirect_calls_of(name) {
                        indirect.push(json!({
                            "function": name, "line_in_selected_assembly": line,
                            "base_register": reg_name, "offset": off,
                        }));
                    }
                } else if external.contains_key(name) {
                    declared.insert(name);
                } else if symbols.contains_key(name) {
                    unselected.insert(name);
                } else {
                    missing.insert(name);
                }
            }
            (
                path.to_owned(),
                json!({
                    "selected_bodies": selected,
                    "external_contracts": declared,
                    "linked_without_selected_body_or_contract": unselected,
                    "missing_linked_symbols": missing,
                    "unresolved_indirect_sites": indirect,
                }),
            )
        })
        .collect();
    Value::Object(entries)
}
