//! Shared typed-checker diagnostics.

use crate::lin::Names;
use crate::presburger::{ProofTrace, Verdict};

/// The rule a rejection is attributed to. The names are stable: the corpus
/// (tests/typed/corpus) refers to them.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Rule {
    Syntax,
    Sig,
    Profile,
    Cfg,
    StackShape,
    Frame,
    Recursion,
    StaticData,
    MemBounds,
    MemWrite,
    CallSig,
    CallInst,
    CallArg,
    CallPre,
    CallCap,
    CallStack,
    CallPartial,
    CallExits,
    Syscall,
    RetPreserved,
    RetOut,
    RetBorrow,
    RetGive,
    LoopInv,
    LoopDecreases,
    Join,
    Object,
}

impl Rule {
    pub fn as_str(self) -> &'static str {
        match self {
            Rule::Syntax => "syntax",
            Rule::Sig => "sig",
            Rule::Profile => "profile",
            Rule::Cfg => "cfg",
            Rule::StackShape => "stack-shape",
            Rule::Frame => "frame",
            Rule::Recursion => "recursion",
            Rule::StaticData => "static-data",
            Rule::MemBounds => "mem-bounds",
            Rule::MemWrite => "mem-write",
            Rule::CallSig => "call-sig",
            Rule::CallInst => "call-inst",
            Rule::CallArg => "call-arg",
            Rule::CallPre => "call-pre",
            Rule::CallCap => "call-cap",
            Rule::CallStack => "call-stack",
            Rule::CallPartial => "call-partial",
            Rule::CallExits => "call-exits",
            Rule::Syscall => "syscall",
            Rule::RetPreserved => "ret-preserved",
            Rule::RetOut => "ret-out",
            Rule::RetBorrow => "ret-borrow",
            Rule::RetGive => "ret-give",
            Rule::LoopInv => "loop-inv",
            Rule::LoopDecreases => "loop-decreases",
            Rule::Join => "join",
            Rule::Object => "object",
        }
    }
    pub fn all() -> &'static [Rule] {
        use Rule::*;
        &[
            Syntax,
            Sig,
            Profile,
            Cfg,
            StackShape,
            Frame,
            Recursion,
            StaticData,
            MemBounds,
            MemWrite,
            CallSig,
            CallInst,
            CallArg,
            CallPre,
            CallCap,
            CallStack,
            CallPartial,
            CallExits,
            Syscall,
            RetPreserved,
            RetOut,
            RetBorrow,
            RetGive,
            LoopInv,
            LoopDecreases,
            Join,
            Object,
        ]
    }
    pub fn parse(s: &str) -> Option<Rule> {
        Rule::all().iter().copied().find(|r| r.as_str() == s)
    }
}

#[derive(Clone, Debug)]
pub struct CheckError {
    pub rule: Rule,
    pub line: usize,
    pub msg: String,
    /// The called symbol that has no signature, for a `call-sig` error.
    pub callee: Option<String>,
}

impl CheckError {
    pub(crate) fn new(rule: Rule, line: usize, msg: impl Into<String>) -> Self {
        Self {
            rule,
            line,
            msg: msg.into(),
            callee: None,
        }
    }
}

/// A solver query in the certificate ledger.
#[derive(Clone, Debug)]
pub struct Query {
    pub line: usize,
    pub why: String,
    pub hyps: Vec<String>,
    pub goal: String,
    pub verdict: Verdict,
    pub micros: u128,
}

impl Query {
    /// Keep every query for an explicit ledger, or just recent failures for errors.
    pub(crate) fn record(
        ledger: &mut Vec<Self>,
        trace: ProofTrace,
        names: &Names,
        record: bool,
        line: usize,
        why: &str,
    ) {
        if !record && trace.verdict == Verdict::Proved {
            return;
        }
        let hyps = if record {
            trace
                .hyps
                .iter()
                .map(|h| h.display(names).to_string())
                .collect()
        } else {
            vec![]
        };
        ledger.push(Self {
            line,
            why: why.to_string(),
            hyps,
            goal: trace.goal.display(names).to_string(),
            verdict: trace.verdict,
            micros: trace.micros,
        });
        if !record && ledger.len() > 8 {
            ledger.remove(0);
        }
    }
}
