//! Shared typed-checker diagnostics.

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
