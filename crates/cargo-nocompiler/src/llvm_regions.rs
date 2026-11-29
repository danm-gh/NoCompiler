//! Propose pointer regions from affine address recurrences and loop trip counts.
use crate::{
    contract_ir::{Expr, Input},
    llvm_ir::{Function, MemoryAccess, Type},
    llvm_loops::Analysis,
};
use std::collections::BTreeMap;

#[derive(Clone, Copy, serde::Serialize)]
pub struct Region {
    pub count_argument: usize,
    /// Bytes beyond the count: the region is `stride * n + extra` bytes.
    pub extra: u32,
    pub stride: u32,
    pub alignment: u32,
    pub write: bool,
}

/// The word parameter `n` for a loop that takes `n - 1` back edges, or at most that many.
pub fn count_parameter(function: &Function, backedges: &Expr) -> Option<usize> {
    count_and_extra(function, backedges).and_then(|(index, extra)| (extra == 0).then_some(index))
}

/// The word parameter `n` and the constant `e >= 0` for a loop that takes (at most)
/// `n - 1 + e` back edges, so it runs at most `n + e` iterations.
pub fn count_and_extra(function: &Function, backedges: &Expr) -> Option<(usize, u32)> {
    let (&input, &coefficient) = backedges.terms.first_key_value()?;
    let Input::Value(index) = input else {
        return None;
    };
    let extra = u32::try_from(backedges.constant.checked_add(1)?).ok()?;
    (backedges.terms.len() == 1
        && coefficient == 1
        && extra <= 8
        && function.parameters.get(index)?.ty == Type::Word)
        .then_some((index, extra))
}

pub fn infer(
    functions: &BTreeMap<String, Function>,
    analyses: &BTreeMap<String, Analysis>,
) -> BTreeMap<String, BTreeMap<usize, Region>> {
    functions
        .iter()
        .filter(|(_, function)| function.direct_register_abi)
        .filter_map(|(name, function)| {
            let regions = regions(function, analyses.get(name)?);
            (!regions.is_empty()).then(|| (name.to_owned(), regions))
        })
        .collect()
}

fn regions(function: &Function, analysis: &Analysis) -> BTreeMap<usize, Region> {
    let counts: BTreeMap<_, _> = analysis
        .loops
        .iter()
        .filter_map(|l| {
            let bound = l.backedges.as_ref().or(l.backedge_bound.as_ref())?;
            Some((l.header, count_and_extra(function, bound)?))
        })
        .collect();
    let candidate = |access: &MemoryAccess| {
        let address = analysis.values.get(&access.pointer)?;
        let (&Input::Value(argument), &1) = address.start.terms.first_key_value()? else {
            return None;
        };
        if address.start.terms.len() != 1
            || !(0..=64).contains(&address.start.constant)
            || function.parameters.get(argument)?.ty != Type::Pointer
        {
            return None;
        }
        let stride = u32::try_from(address.step).ok()?;
        let (count_argument, iterations) = *counts.get(&address.header?)?;
        // For a loop that executes n + e times, the region (n + e)*stride + c includes
        // the access at offset c + (n + e - 1)*stride when its width fits within one step.
        if stride < access.bytes || access.alignment == 0 {
            return None;
        }
        let extra = iterations
            .checked_mul(stride)?
            .checked_add(u32::try_from(address.start.constant).ok()?)?;
        Some((
            argument,
            Region {
                count_argument,
                extra,
                stride,
                alignment: access.alignment,
                write: access.write,
            },
        ))
    };
    let mut by_argument = BTreeMap::<usize, Option<Region>>::new();
    for (argument, region) in function.memory_accesses.iter().filter_map(candidate) {
        by_argument
            .entry(argument)
            .and_modify(|old| {
                if let Some(prior) = old {
                    if prior.count_argument == region.count_argument {
                        prior.extra = prior.extra.max(region.extra);
                        prior.stride = prior.stride.max(region.stride);
                        prior.alignment = prior.alignment.max(region.alignment);
                        prior.write |= region.write;
                    } else {
                        *old = None;
                    }
                }
            })
            .or_insert(Some(region));
    }
    by_argument
        .into_iter()
        .filter_map(|(arg, region)| Some((arg, region?)))
        .collect()
}
