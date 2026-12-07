//! Close the selection over linked callees defined in dependency crates.
//!
//! A selected function may call a dependency function that has no contract. When the
//! dependency was compiled in the checked profile, its assembly and entry layout are
//! available, so the callee is checked with the selection instead of being reported
//! as a missing signature.
use crate::{abi::Layout, arch::Program, target::Target};
use std::collections::{BTreeMap, BTreeSet};

/// The most dependency functions added to one selection.
const LIMIT: usize = 64;

pub struct Closure {
    /// Added callees by symbol, with their source paths, in discovery order.
    pub callees: Vec<(String, String)>,
    /// Linked dependency callees left out, with the reason their layout is unsupported.
    pub unsupported: BTreeMap<String, String>,
    pub layouts: BTreeMap<String, Layout>,
    /// The added functions' assembly, with each file's local labels kept apart.
    pub assembly: String,
}

/// Rename assembler-local `.L` symbols, which are scoped to their file.
fn localize(source: &str, file: usize) -> String {
    let prefix = format!(".Lnc{file}_");
    let mut out = String::with_capacity(source.len());
    let bytes = source.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        let boundary = i == 0 || {
            let p = bytes[i - 1];
            !(p.is_ascii_alphanumeric() || matches!(p, b'_' | b'.' | b'$'))
        };
        if boundary && bytes[i..].starts_with(b".L") {
            out.push_str(&prefix);
            i += 2;
        } else {
            let ch = source[i..].chars().next().unwrap();
            out.push(ch);
            i += ch.len_utf8();
        }
    }
    out
}

/// Global functions with a body in an assembly file.
fn definitions(source: &str, target: Target) -> BTreeSet<String> {
    let global: BTreeSet<_> = source
        .lines()
        .filter_map(|line| crate::directive(line, ".globl"))
        .collect();
    source
        .lines()
        .filter_map(crate::symbol_kind)
        .filter(|(name, kind)| target.is_function_symbol_kind(kind) && global.contains(name))
        .map(|(name, _)| name.to_owned())
        .collect()
}

pub fn close(
    program: &Program,
    known: impl Fn(&str) -> bool,
    linked: &crate::build::Symbols,
    dependencies: &crate::build::Dependencies,
    target: Target,
) -> Closure {
    let mut layouts = BTreeMap::new();
    let mut paths = BTreeMap::new();
    for row in &dependencies.layouts {
        let columns: Vec<_> = row.split('\t').collect();
        if let [path, symbol, layout @ ..] = columns.as_slice()
            && let Some(layout) = Layout::decode(layout)
        {
            layouts.insert((*symbol).to_owned(), layout);
            paths.insert((*symbol).to_owned(), (*path).to_owned());
        }
    }
    let reasons: BTreeMap<_, _> = dependencies
        .unsupported
        .iter()
        .filter_map(|row| {
            let mut columns = row.splitn(3, '\t');
            let (path, symbol, reason) = (columns.next()?, columns.next()?, columns.next()?);
            Some((symbol.to_owned(), format!("{path}: {reason}")))
        })
        .collect();
    let mut unsupported = BTreeMap::new();
    let files: Vec<_> = dependencies
        .assembly
        .iter()
        .enumerate()
        .map(|(i, source)| (definitions(source, target), localize(source, i)))
        .collect();
    let mut chosen = vec![BTreeSet::new(); files.len()];
    let mut callees = vec![];
    let mut todo: Vec<String> = program
        .all_calls()
        .into_iter()
        .map(|(callee, _)| callee.to_owned())
        .collect();
    while let Some(callee) = todo.pop() {
        if callees.len() >= LIMIT
            || known(&callee)
            || !linked.contains_key(&callee)
            || callees.iter().any(|(name, _)| *name == callee)
        {
            continue;
        }
        if !layouts.contains_key(&callee) {
            if let Some(reason) = reasons.get(&callee) {
                unsupported.insert(callee.clone(), reason.clone());
            }
            continue;
        }
        let Some(file) = files
            .iter()
            .position(|(defined, _)| defined.contains(&callee))
        else {
            continue;
        };
        let (body, _) = crate::select(&files[file].1, &BTreeSet::from([callee.clone()]), target);
        let Some(sub) = Program::parse_all(&body, target) else {
            continue;
        };
        if !sub.has_function(&callee) {
            continue;
        }
        todo.extend(
            sub.calls_of(&callee)
                .into_iter()
                .map(|(next, _)| next.to_owned()),
        );
        chosen[file].insert(callee.clone());
        callees.push((callee.clone(), paths[&callee].clone()));
    }
    let assembly: String = files
        .iter()
        .zip(&chosen)
        .filter(|(_, set)| !set.is_empty())
        .map(|((_, source), set)| crate::select(source, set, target).0)
        .collect();
    layouts.retain(|symbol, _| callees.iter().any(|(name, _)| name == symbol));
    Closure {
        callees,
        unsupported,
        layouts,
        assembly,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn local_labels_are_renamed_per_file() {
        let text = "f:\n\tbeqz a0, .LBB0_1\n.LBB0_1:\n\tla a1, .Lanon.x.0\n\tret\n.size f, .Lfunc_end0-f\n";
        let renamed = localize(text, 3);
        assert!(renamed.contains("beqz a0, .Lnc3_BB0_1\n.Lnc3_BB0_1:"));
        assert!(renamed.contains("la a1, .Lnc3_anon.x.0"));
        assert!(renamed.contains(".Lnc3_func_end0-f"));
        // A `.L` inside a longer name is not a local symbol.
        assert_eq!(localize("x.Ly", 1), "x.Ly");
    }
}
