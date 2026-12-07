//! Target-dispatched assembly representation and analysis facade.
//!
//! For RV64, every operation delegates directly to the existing RV64 modules so
//! RV64 output remains byte-identical. For AArch64 (and Thumb-2 in a follow-up),
//! operations dispatch to the target's parser and analysis module.
use crate::{
    a64_arch, abi::Layout, contract_ir::Summary, contracts, flow, heap, llvm, loops, memory,
    target::Target,
};
use nocompiler_typed::{
    a64, asm,
    isa::{Instr, RA, Reg, ZERO},
    lin::{Names, Var},
    thumb,
};
use std::{
    collections::{BTreeMap, BTreeSet},
    path::Path,
};

/// Generic intraprocedural CFG with dominator-based natural loop discovery,
/// shared by AArch64 and Thumb-2 analyses.
pub struct Cfg {
    pub successors: Vec<Vec<usize>>,
    pub predecessors: Vec<Vec<usize>>,
    pub back_edges: Vec<(usize, usize)>,
}

impl Cfg {
    pub fn new(n: usize, successors: Vec<Vec<usize>>) -> Self {
        let mut predecessors = vec![Vec::new(); n];
        for (u, edges) in successors.iter().enumerate() {
            for &v in edges {
                if v < n {
                    predecessors[v].push(u);
                }
            }
        }
        let mut back_edges = Vec::new();
        if n > 0 {
            let doms = Self::dominators(n, &successors, &predecessors);
            for (u, edges) in successors.iter().enumerate() {
                for &v in edges {
                    if v < n && doms[u].as_ref().is_some_and(|set| set.contains(&v)) {
                        back_edges.push((u, v));
                    }
                }
            }
        }
        Self {
            successors,
            predecessors,
            back_edges,
        }
    }

    fn dominators(
        n: usize,
        successors: &[Vec<usize>],
        predecessors: &[Vec<usize>],
    ) -> Vec<Option<BTreeSet<usize>>> {
        // Compute reachable set from entry (0).
        let mut reachable = vec![false; n];
        let mut stack = vec![0usize];
        reachable[0] = true;
        while let Some(u) = stack.pop() {
            for &v in &successors[u] {
                if v < n && !reachable[v] {
                    reachable[v] = true;
                    stack.push(v);
                }
            }
        }
        let all: BTreeSet<usize> = (0..n).filter(|&i| reachable[i]).collect();
        let mut dom: Vec<Option<BTreeSet<usize>>> = (0..n)
            .map(|i| {
                if !reachable[i] {
                    None
                } else if i == 0 {
                    Some(BTreeSet::from([0]))
                } else {
                    Some(all.clone())
                }
            })
            .collect();
        loop {
            let mut changed = false;
            for node in 1..n {
                if !reachable[node] {
                    continue;
                }
                let mut preds = predecessors[node]
                    .iter()
                    .filter(|&&p| reachable[p])
                    .filter_map(|&p| dom[p].as_ref());
                let Some(first) = preds.next() else {
                    continue;
                };
                let mut next: BTreeSet<usize> = first.clone();
                for other in preds {
                    next.retain(|x| other.contains(x));
                }
                next.insert(node);
                if dom[node].as_ref() != Some(&next) {
                    dom[node] = Some(next);
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        dom
    }

    pub fn natural_loops(&self) -> BTreeMap<usize, (BTreeSet<usize>, BTreeSet<usize>)> {
        let mut bodies: BTreeMap<_, _> =
            nocompiler_typed::cfg::loop_bodies(&self.predecessors, &self.back_edges)
                .into_iter()
                .map(|(head, body)| (head, (BTreeSet::new(), body)))
                .collect();
        for &(latch, head) in &self.back_edges {
            if let Some((latches, _)) = bodies.get_mut(&head) {
                latches.insert(latch);
            }
        }
        bodies
    }
}

pub enum Program {
    Riscv64(Vec<asm::Func>),
    Aarch64(Vec<a64::parse::Func>),
    Thumb(Vec<thumb::parse::Func>),
}

impl Program {
    pub fn parse_selected(body: &str, selected: &BTreeSet<String>, target: Target) -> Self {
        if selected.is_empty() {
            return match target {
                Target::Riscv64 => Self::Riscv64(vec![]),
                Target::Aarch64 => Self::Aarch64(vec![]),
                Target::Thumb => Self::Thumb(vec![]),
            };
        }
        // The checker owns parse diagnostics and includes them in the report.
        // A malformed or unsupported body simply receives no analysis hints.
        match target {
            Target::Riscv64 => Self::Riscv64(
                asm::parse(body)
                    .map(|p| p.funcs)
                    .unwrap_or_default()
                    .into_iter()
                    .filter(|f| selected.contains(&f.name))
                    .collect(),
            ),
            Target::Aarch64 => Self::Aarch64(
                a64::parse::parse(body)
                    .map(|p| p.funcs)
                    .unwrap_or_default()
                    .into_iter()
                    .filter(|f| selected.contains(&f.name))
                    .collect(),
            ),
            Target::Thumb => Self::Thumb(
                thumb::parse::parse(body)
                    .map(|p| p.funcs)
                    .unwrap_or_default()
                    .into_iter()
                    .filter(|f| selected.contains(&f.name))
                    .collect(),
            ),
        }
    }

    pub fn parse_all(body: &str, target: Target) -> Option<Self> {
        match target {
            Target::Riscv64 => asm::parse(body).ok().map(|p| Self::Riscv64(p.funcs)),
            Target::Aarch64 => a64::parse::parse(body).ok().map(|p| Self::Aarch64(p.funcs)),
            Target::Thumb => thumb::parse::parse(body).ok().map(|p| Self::Thumb(p.funcs)),
        }
    }

    pub fn parse_shims(assembly: &str, names: &BTreeSet<String>, target: Target) -> Self {
        let slice_body = |shim: &str| -> Option<String> {
            let marker = assembly.lines().position(|line| {
                crate::symbol_kind(line).is_some_and(|(name, kind)| {
                    name == shim && target.is_function_symbol_kind(kind)
                })
            })?;
            Some(
                assembly
                    .lines()
                    .skip(marker)
                    .take_while(|line| crate::directive(line, ".size").is_none())
                    .collect::<Vec<_>>()
                    .join("\n"),
            )
        };
        match target {
            Target::Riscv64 => Self::Riscv64(
                names
                    .iter()
                    .filter_map(|shim| {
                        let body = slice_body(shim)?;
                        asm::parse(&body)
                            .ok()?
                            .funcs
                            .into_iter()
                            .find(|f| f.name == *shim)
                    })
                    .collect(),
            ),
            Target::Aarch64 => Self::Aarch64(
                names
                    .iter()
                    .filter_map(|shim| {
                        let body = slice_body(shim)?;
                        a64::parse::parse(&body)
                            .ok()?
                            .funcs
                            .into_iter()
                            .find(|f| f.name == *shim)
                    })
                    .collect(),
            ),
            Target::Thumb => Self::Thumb(
                names
                    .iter()
                    .filter_map(|shim| {
                        let body = slice_body(shim)?;
                        thumb::parse::parse(&body)
                            .ok()?
                            .funcs
                            .into_iter()
                            .find(|f| f.name == *shim)
                    })
                    .collect(),
            ),
        }
    }

    pub fn all_calls(&self) -> Vec<(&str, bool)> {
        match self {
            Self::Riscv64(funcs) => funcs.iter().flat_map(flow::calls).collect(),
            Self::Aarch64(funcs) => funcs.iter().flat_map(a64_arch::calls).collect(),
            Self::Thumb(funcs) => funcs
                .iter()
                .flat_map(|f| {
                    f.instrs.iter().filter_map(move |p| match &p.instr {
                        thumb::parse::Instr::Bl { target } => Some((target.as_str(), false)),
                        thumb::parse::Instr::B { target } if !f.labels.contains_key(target) => {
                            Some((target.as_str(), true))
                        }
                        _ => None,
                    })
                })
                .collect(),
        }
    }

    pub fn has_function(&self, name: &str) -> bool {
        match self {
            Self::Riscv64(funcs) => funcs.iter().any(|f| f.name == name),
            Self::Aarch64(funcs) => funcs.iter().any(|f| f.name == name),
            Self::Thumb(funcs) => funcs.iter().any(|f| f.name == name),
        }
    }

    pub fn calls_of(&self, name: &str) -> Vec<(&str, bool)> {
        match self {
            Self::Riscv64(funcs) => funcs
                .iter()
                .find(|f| f.name == name)
                .map(|f| flow::calls(f).collect())
                .unwrap_or_default(),
            Self::Aarch64(funcs) => funcs
                .iter()
                .find(|f| f.name == name)
                .map(a64_arch::calls)
                .unwrap_or_default(),
            Self::Thumb(funcs) => funcs
                .iter()
                .find(|f| f.name == name)
                .map(|f| {
                    f.instrs
                        .iter()
                        .filter_map(|p| match &p.instr {
                            thumb::parse::Instr::Bl { target } => Some((target.as_str(), false)),
                            thumb::parse::Instr::B { target } if !f.labels.contains_key(target) => {
                                Some((target.as_str(), true))
                            }
                            _ => None,
                        })
                        .collect()
                })
                .unwrap_or_default(),
        }
    }

    pub fn indirect_calls_of(&self, name: &str) -> Vec<(usize, &'static str, i64)> {
        match self {
            Self::Riscv64(funcs) => funcs
                .iter()
                .find(|f| f.name == name)
                .map(|f| {
                    f.instrs
                        .iter()
                        .filter_map(|p| {
                            if let Instr::Jalr { rd, rs1, off } = p.instr
                                && (rd, rs1, off) != (ZERO, RA, 0)
                            {
                                Some((p.line, rs1.name(), off))
                            } else {
                                None
                            }
                        })
                        .collect()
                })
                .unwrap_or_default(),
            Self::Aarch64(funcs) => funcs
                .iter()
                .find(|f| f.name == name)
                .map(a64_arch::indirect_calls)
                .unwrap_or_default(),
            Self::Thumb(funcs) => funcs
                .iter()
                .find(|f| f.name == name)
                .map(|f| {
                    f.instrs
                        .iter()
                        .filter_map(|p| {
                            if let thumb::parse::Instr::Bx { rm, .. } = p.instr
                                && rm != 14
                            {
                                Some((p.line, Target::Thumb.reg_name(Reg(rm)), 0))
                            } else {
                                None
                            }
                        })
                        .collect()
                })
                .unwrap_or_default(),
        }
    }

    pub fn function_names(&self) -> Vec<&str> {
        match self {
            Self::Riscv64(funcs) => funcs.iter().map(|f| f.name.as_str()).collect(),
            Self::Aarch64(funcs) => funcs.iter().map(|f| f.name.as_str()).collect(),
            Self::Thumb(funcs) => funcs.iter().map(|f| f.name.as_str()).collect(),
        }
    }

    pub fn requirements(
        &self,
        raw: &BTreeMap<String, BTreeMap<Reg, Var>>,
        chc_solver: Option<&Path>,
    ) -> (memory::Requirements, BTreeMap<String, usize>) {
        match self {
            Self::Riscv64(funcs) => memory::requirements(funcs, raw, chc_solver),
            Self::Aarch64(funcs) => (a64_arch::requirements(funcs, raw), BTreeMap::new()),
            Self::Thumb(_) => (BTreeMap::new(), BTreeMap::new()),
        }
    }

    pub fn symbolic_requirements(
        &self,
        layouts: &BTreeMap<String, Layout>,
    ) -> BTreeMap<String, Summary> {
        match self {
            Self::Riscv64(funcs) => memory::symbolic_requirements(funcs, layouts),
            Self::Aarch64(funcs) => a64_arch::symbolic_requirements(funcs, layouts),
            Self::Thumb(_) => BTreeMap::new(),
        }
    }

    pub fn stack(
        &self,
        requirements: &memory::Requirements,
        budgets: BTreeMap<String, i128>,
        target: Target,
    ) -> BTreeMap<String, String> {
        match self {
            Self::Riscv64(funcs) => memory::stack(funcs, requirements, budgets, target),
            Self::Aarch64(funcs) => a64_arch::stack(funcs, budgets),
            Self::Thumb(_) => BTreeMap::new(),
        }
    }

    pub fn discover_allocators<'a>(
        &self,
        shims: &Self,
        linked: impl Iterator<Item = &'a String>,
        stack: u64,
    ) -> heap::Specs {
        match (self, shims) {
            (Self::Riscv64(funcs), Self::Riscv64(shims)) => {
                heap::discover(funcs, shims, linked, stack)
            }
            (Self::Aarch64(funcs), Self::Aarch64(shims)) => {
                a64_arch::discover_allocators(funcs, shims, linked, stack)
            }
            _ => heap::Specs::new(),
        }
    }

    pub fn discover_invariants(&self, layouts: &BTreeMap<String, Layout>) -> serde_json::Value {
        match self {
            Self::Riscv64(funcs) => contracts::discover(funcs, layouts),
            Self::Aarch64(funcs) => a64_arch::discover_invariants(funcs, layouts),
            Self::Thumb(_) => serde_json::json!({}),
        }
    }

    pub fn affine_locations(
        &self,
        name: &str,
        entry: &flow::State,
        values: &BTreeMap<String, crate::contract_ir::Expr>,
        target: Target,
    ) -> Option<Vec<serde_json::Value>> {
        match self {
            Self::Riscv64(funcs) => funcs
                .iter()
                .find(|f| f.name == name)
                .map(|func| llvm::affine_locations(func, entry, values, target)),
            Self::Aarch64(funcs) => funcs
                .iter()
                .find(|f| f.name == name)
                .map(|func| a64_arch::affine_locations(func, entry, values)),
            Self::Thumb(_) => None,
        }
    }

    pub fn annotate_loops(
        &self,
        name: &str,
        state: &flow::State,
        names: &mut Names,
        slices: &[loops::Slice],
        ensures: Option<&str>,
    ) -> Option<BTreeMap<usize, String>> {
        match self {
            Self::Riscv64(funcs) => funcs
                .iter()
                .find(|f| f.name == name)
                .map(|func| loops::annotate_with(func, state, names, slices, ensures)),
            Self::Aarch64(funcs) => funcs
                .iter()
                .find(|f| f.name == name)
                .map(|func| a64_arch::annotate_loops(func, state, names, slices)),
            Self::Thumb(_) => None,
        }
    }
}
