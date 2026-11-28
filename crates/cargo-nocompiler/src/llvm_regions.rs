//! Propose pointer regions from ScalarEvolution recurrences and structured loads/stores.
use crate::llvm_ir::{Function, MemoryAccess, Type};
use std::collections::BTreeMap;

#[derive(Clone, Copy, serde::Serialize)]
pub struct Region {
    pub count_argument: usize,
    pub stride: u32,
    pub alignment: u32,
    pub write: bool,
}

// ScalarEvolution prints a loop-carried address as {start,+,step}<flags><%header>.
fn recurrence(expression: &str) -> Option<(&str, u32, &str)> {
    let (terms, suffix) = expression.strip_prefix('{')?.split_once('}')?;
    let (base, step) = terms.split_once(",+,")?;
    let head = suffix.rsplit_once("<%")?.1.strip_suffix('>')?;
    Some((base.strip_prefix('%')?, step.parse().ok()?, head))
}

pub fn infer(
    functions: &BTreeMap<String, Function>,
    evolution: &str,
) -> BTreeMap<String, BTreeMap<usize, Region>> {
    evolution
        .split("Classifying expressions for: @")
        .skip(1)
        .filter_map(|record| {
            let (name, body) = record.split_once('\n')?;
            let function = functions.get(name)?;
            if !function.direct_register_abi {
                return None;
            }
            let regions = regions(function, body);
            (!regions.is_empty()).then(|| (name.to_owned(), regions))
        })
        .collect()
}

fn regions(function: &Function, body: &str) -> BTreeMap<usize, Region> {
    let mut recurrences = BTreeMap::new();
    let mut counts = BTreeMap::new();
    let mut lines = body.lines().map(str::trim).peekable();
    while let Some(line) = lines.next() {
        if let Some((head, count)) = line
            .strip_prefix("Loop %")
            .and_then(|line| line.split_once(": backedge-taken count is "))
            && let Some(argument) = count
                .strip_prefix("(-1 + %")
                .and_then(|count| count.strip_suffix(')'))
        {
            counts.insert(head, argument);
        } else if let Some((name, _)) = line
            .strip_prefix('%')
            .and_then(|line| line.split_once(" = "))
            && let Some(expression) = lines
                .peek()
                .and_then(|line| line.strip_prefix("-->"))
                .and_then(|line| line.trim().split_once(" U:"))
                .and_then(|(expression, _)| recurrence(expression.trim()))
        {
            recurrences.insert(name, expression);
            lines.next();
        }
    }
    let parameter = |name, ty| {
        function
            .parameters
            .iter()
            .position(|p| p.ty == ty && p.name == name)
    };
    let candidate = |access: &MemoryAccess| {
        let &(base, stride, head) = recurrences.get(access.pointer.as_str())?;
        let argument = parameter(base, Type::Pointer)?;
        let count_argument = parameter(*counts.get(head)?, Type::Word)?;
        // For a loop that executes n times, the region n*stride includes the
        // access at offset (n-1)*stride when its width fits within one step.
        if stride < access.bytes || access.alignment == 0 {
            return None;
        }
        Some((
            argument,
            Region {
                count_argument,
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
