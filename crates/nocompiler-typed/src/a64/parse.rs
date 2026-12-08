//! Typed AArch64 assembly text: labels, `#:` annotations (the same grammar as RISC-V, with
//! A64 register names), directives, and the instructions of the profile.
//!
//! Comments are `//`, and lines that start with `#`. An annotation is the text after `#:`; A64 immediates (`#8`, `#-1`,
//! `#0x10`) never start with `#:`, so the two cannot be confused. Each instruction is one
//! 32-bit word; the checker's point `k` is the `k`-th word of the function.

use crate::syntax::{Annot, SInv, SSig, parse_annot_for};
use crate::target::Target;
use std::collections::BTreeMap;

/// A general-purpose register operand: x0 to x30, sp, or the zero register.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum XReg {
    X(u8),
    Sp,
    Zr,
}

impl XReg {
    /// The register's number in signatures and types (x0 to x30, sp = 31); `None` for xzr.
    pub fn num(self) -> Option<u8> {
        match self {
            XReg::X(n) => Some(n),
            XReg::Sp => Some(31),
            XReg::Zr => None,
        }
    }
    pub fn name(self) -> String {
        match self {
            XReg::X(n) => format!("x{n}"),
            XReg::Sp => "sp".into(),
            XReg::Zr => "xzr".into(),
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AddSubOp {
    Add,
    Adds,
    Sub,
    Subs,
}

impl AddSubOp {
    pub fn is_sub(self) -> bool {
        matches!(self, AddSubOp::Sub | AddSubOp::Subs)
    }
    pub fn sets_flags(self) -> bool {
        matches!(self, AddSubOp::Adds | AddSubOp::Subs)
    }
    pub fn lean(self) -> &'static str {
        match self {
            AddSubOp::Add => ".ADD",
            AddSubOp::Adds => ".ADDS",
            AddSubOp::Sub => ".SUB",
            AddSubOp::Subs => ".SUBS",
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Cond {
    Eq,
    Ne,
    Cs,
    Cc,
    Mi,
    Pl,
    Vs,
    Vc,
    Hi,
    Ls,
    Ge,
    Lt,
    Gt,
    Le,
    Al,
}

impl Cond {
    /// The opposite condition (the encoding's low bit), as `cset`/`cinc` encode it.
    pub fn invert(self) -> Option<Cond> {
        Some(match self {
            Cond::Eq => Cond::Ne,
            Cond::Ne => Cond::Eq,
            Cond::Cs => Cond::Cc,
            Cond::Cc => Cond::Cs,
            Cond::Mi => Cond::Pl,
            Cond::Pl => Cond::Mi,
            Cond::Vs => Cond::Vc,
            Cond::Vc => Cond::Vs,
            Cond::Hi => Cond::Ls,
            Cond::Ls => Cond::Hi,
            Cond::Ge => Cond::Lt,
            Cond::Lt => Cond::Ge,
            Cond::Gt => Cond::Le,
            Cond::Le => Cond::Gt,
            Cond::Al => return None,
        })
    }

    fn parse(s: &str) -> Option<Cond> {
        Some(match s {
            "eq" => Cond::Eq,
            "ne" => Cond::Ne,
            "cs" | "hs" => Cond::Cs,
            "cc" | "lo" => Cond::Cc,
            "mi" => Cond::Mi,
            "pl" => Cond::Pl,
            "vs" => Cond::Vs,
            "vc" => Cond::Vc,
            "hi" => Cond::Hi,
            "ls" => Cond::Ls,
            "ge" => Cond::Ge,
            "lt" => Cond::Lt,
            "gt" => Cond::Gt,
            "le" => Cond::Le,
            "al" => Cond::Al,
            _ => return None,
        })
    }
}

/// A data symbol and a byte offset: `sym`, `sym+8`.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct SymOff {
    pub sym: String,
    pub off: i64,
}

fn sym_off(s: &str) -> Option<SymOff> {
    let s = s.trim();
    let (name, off) = match s.find(['+', '-']) {
        Some(i) if i > 0 => {
            let v: i64 = s[i + 1..].trim().parse().ok()?;
            (&s[..i], if &s[i..i + 1] == "-" { -v } else { v })
        }
        _ => (s, 0),
    };
    let ok = !name.is_empty()
        && !name.starts_with(|c: char| c.is_ascii_digit())
        && name
            .chars()
            .all(|c| c.is_alphanumeric() || "._$".contains(c));
    ok.then(|| SymOff {
        sym: name.to_string(),
        off,
    })
}

/// A 64-bit load's address: `[xn, #off]`, `[xn, #off]!` (pre-index), `[xn], #off` (post-index).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Addr {
    Offset(XReg, i64),
    Pre(XReg, i64),
    Post(XReg, i64),
    /// `[xn, xm, lsl #k]`: a 64-bit index, shifted.
    Reg(XReg, XReg, u32),
    /// `[xn, wm, uxtw #k]`, `[xn, wm, sxtw #k]`: the low word of `xm`, zero- or sign-extended,
    /// shifted.
    RegW(XReg, XReg, Ext, u32),
    /// Other register-index forms: not followed by the rules.
    RegExt,
    /// `[xn, :lo12:sym]`: the low 12 bits of the symbol's address as the offset.
    Lo12(XReg, SymOff),
}

/// The value forms of `Ins::Val`, as the encoding has them (aliases resolved).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ValOp {
    /// `mov`/`movz`/`movn` of an immediate, `orr` of a bitmask from the zero register: the
    /// written value (at the width).
    Const(u64),
    /// `movk #imm, lsl #hw`: the other bits of the register kept.
    Movk { imm: u16, hw: u32, w32: bool },
    /// `UBFM`/`SBFM` (`lsl`, `lsr`, `asr`, `ubfx`, `ubfiz`, `uxtb`, `uxth`, `sbfx`, …).
    Bitfield {
        rn: XReg,
        signed: bool,
        w32: bool,
        immr: u32,
        imms: u32,
    },
    /// `and rd, rn, #mask`.
    AndImm { rn: XReg, mask: u64, w32: bool },
    /// `mvn xd, xm` (`orn` from the zero register, no shift): the complement.
    Not { rm: XReg },
    /// `orr rd, rn, rm` of two registers (`rn` not the zero register, no shift).
    Or { rn: XReg, rm: XReg, w32: bool },
    /// `madd`/`msub` (`mul`, `mneg`: `ra` the zero register).
    Madd {
        rn: XReg,
        rm: XReg,
        ra: XReg,
        sub: bool,
        w32: bool,
    },
}

/// The register operands of a value instruction, all at one width: the registers and whether
/// they are `w` registers. `None` if a name is not a general register or the widths differ.
fn regs_at_width(ops: &[String]) -> Option<(Vec<XReg>, bool)> {
    let w32 = ops.first()?.starts_with('w');
    let mut rs = Vec::new();
    for o in ops {
        if o.starts_with('w') != w32 {
            return None;
        }
        let r = if w32 { xreg(&w_to_x(o)?)? } else { xreg(o)? };
        if r == XReg::Sp && !rs.is_empty() {
            return None;
        }
        rs.push(r);
    }
    Some((rs, w32))
}

/// The instructions `Ins::Val` stands for, from their text.
fn val_ins(mn: &str, ops: &[String]) -> Option<Ins> {
    let n_imm = ops
        .iter()
        .position(|o| o.starts_with('#'))
        .unwrap_or(ops.len());
    let (rs, w32) = regs_at_width(&ops[..n_imm])?;
    let bits: u32 = if w32 { 32 } else { 64 };
    let width = |v: u64| if w32 { v & 0xffff_ffff } else { v };
    let imms_: Vec<i64> = ops[n_imm..]
        .iter()
        .filter(|o| o.starts_with('#'))
        .map(|o| imm(o))
        .collect::<Option<_>>()?;
    let shift = match ops.get(n_imm + 1) {
        Some(s) if !s.starts_with('#') => Some(lsl(s)?),
        _ => None,
    };
    let rd = *rs.first()?;
    let bf = |rn: XReg, signed: bool, immr: u32, imms: u32| {
        (immr < bits && imms < bits).then_some(Ins::Val {
            rd,
            op: ValOp::Bitfield {
                rn,
                signed,
                w32,
                immr,
                imms,
            },
        })
    };
    let u = |k: usize| imms_.get(k).and_then(|&v| u32::try_from(v).ok());
    match (mn, rs.len(), imms_.len()) {
        ("mov", 1, 1) if shift.is_none() => Some(Ins::Val {
            rd,
            op: ValOp::Const(width(imms_[0] as u64)),
        }),
        ("movz" | "movn" | "movk", 1, 1) => {
            let hw = shift.unwrap_or(0);
            let v = u16::try_from(imms_[0]).ok()?;
            if hw % 16 != 0 || hw >= bits {
                return None;
            }
            let sh = (v as u64) << hw;
            Some(Ins::Val {
                rd,
                op: match mn {
                    "movz" => ValOp::Const(width(sh)),
                    "movn" => ValOp::Const(width(!sh)),
                    _ => ValOp::Movk { imm: v, hw, w32 },
                },
            })
        }
        ("orr", 2, 1) if rs[1] == XReg::Zr && shift.is_none() => Some(Ins::Val {
            rd,
            op: ValOp::Const(width(imms_[0] as u64)),
        }),
        ("orr", 3, 0) if rs[1] != XReg::Zr && shift.is_none() => Some(Ins::Val {
            rd,
            op: ValOp::Or {
                rn: rs[1],
                rm: rs[2],
                w32,
            },
        }),
        ("and", 2, 1) if shift.is_none() => Some(Ins::Val {
            rd,
            op: ValOp::AndImm {
                rn: rs[1],
                mask: imms_[0] as u64,
                w32,
            },
        }),
        ("lsl", 2, 1) => {
            let s = u(0)?;
            (s < bits).then_some(())?;
            bf(rs[1], false, (bits - s) % bits, bits - 1 - s)
        }
        ("lsr" | "asr", 2, 1) => bf(rs[1], mn == "asr", u(0)?, bits - 1),
        ("ubfx" | "sbfx", 2, 2) => {
            let (lsb, w) = (u(0)?, u(1)?);
            (w >= 1).then_some(())?;
            bf(rs[1], mn == "sbfx", lsb, (lsb + w).checked_sub(1)?)
        }
        ("ubfiz" | "sbfiz", 2, 2) => {
            let (lsb, w) = (u(0)?, u(1)?);
            (w >= 1 && lsb < bits).then_some(())?;
            bf(rs[1], mn == "sbfiz", (bits - lsb) % bits, w - 1)
        }
        ("ubfm" | "sbfm", 2, 2) => bf(rs[1], mn == "sbfm", u(0)?, u(1)?),
        ("uxtb" | "uxth", 2, 0) if w32 => bf(rs[1], false, 0, if mn == "uxtb" { 7 } else { 15 }),
        ("mvn", 2, 0) if !w32 && shift.is_none() => Some(Ins::Val {
            rd,
            op: ValOp::Not { rm: rs[1] },
        }),
        ("mul" | "mneg", 3, 0) => Some(Ins::Val {
            rd,
            op: ValOp::Madd {
                rn: rs[1],
                rm: rs[2],
                ra: XReg::Zr,
                sub: mn == "mneg",
                w32,
            },
        }),
        ("madd" | "msub", 4, 0) => Some(Ins::Val {
            rd,
            op: ValOp::Madd {
                rn: rs[1],
                rm: rs[2],
                ra: rs[3],
                sub: mn == "msub",
                w32,
            },
        }),
        _ => None,
    }
}

/// How a 32-bit index is extended to 64 bits.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Ext {
    Uxtw,
    Sxtw,
}

/// `name` or `name #k` (the amount 0 when absent).
fn ext_amount(s: &str, name: &str) -> Option<u32> {
    let t = s.trim().strip_prefix(name)?.trim();
    if t.is_empty() {
        return Some(0);
    }
    u32::try_from(imm(t)?).ok()
}

/// A branch target: an instruction index of the function (filled in by `group`) or a label
/// not yet resolved.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Label {
    Local(usize),
    Name(String),
}

/// One instruction, in the shape of the Lean checker's rules (NoCompiler/A64/Check.lean).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Ins {
    /// `mov xd, xm`: `orr xd, xzr, xm` (`w32`: `mov wd, wm`, the low word zero-extended).
    Mov {
        rd: XReg,
        rm: XReg,
        w32: bool,
    },
    /// `add`/`adds`/`sub`/`subs xd, xn, xm, lsl #k` (also `cmp`, `cmn`, `neg`).
    AddSubReg {
        op: AddSubOp,
        rd: XReg,
        rn: XReg,
        rm: XReg,
        lsl: u32,
        /// The `w` form: the operands' low words, a zero-extended 32-bit result.
        w32: bool,
    },
    /// `add`/`adds`/`sub`/`subs xd, xn, #imm{, lsl #12}` (also `cmp`, `cmn`, `mov` to or from
    /// sp).
    AddSubImm {
        op: AddSubOp,
        rd: XReg,
        rn: XReg,
        imm: u32,
        sh: bool,
        w32: bool,
    },
    Cbz {
        nz: bool,
        rt: XReg,
        target: Label,
        w32: bool,
    },
    BCond {
        cond: Cond,
        target: Label,
    },
    /// `adrp xd, sym` (`page`: the 4 KiB page of the address) and `adr xd, sym`.
    Adr {
        rd: XReg,
        at: SymOff,
        page: bool,
    },
    /// `add xd, xn, :lo12:sym`.
    AddLo12 {
        rd: XReg,
        rn: XReg,
        at: SymOff,
    },
    /// `nop` (also the assembler's padding for `.p2align` in code).
    Nop,
    /// `tbz`/`tbnz rt, #bit, label`.
    Tbz {
        nz: bool,
        rt: XReg,
        bit: u32,
        target: Label,
    },
    B {
        target: Label,
    },
    /// `stp rt1, rt2, …` / `ldp rt1, rt2, …` (both x or both w registers, `w32`; offset, pre-,
    /// post-index; not `ldpsw`).
    Pair {
        load: bool,
        rt1: XReg,
        rt2: XReg,
        addr: Addr,
        w32: bool,
    },
    /// `str`/`strb`/`strh`/`stur…` (`rt` the zero register for `wzr`/`xzr`).
    Str {
        rt: XReg,
        addr: Addr,
        bytes: u8,
    },
    /// `ldr xt, …` (and `ldur`).
    Ldr {
        rt: XReg,
        addr: Addr,
        bytes: u8,
        signed: bool,
    },
    Ret {
        rn: XReg,
    },
    /// `bl sym`: a call of the function at `sym`.
    Bl {
        callee: String,
    },
    /// `blr xn`: a call through a register.
    Blr {
        rn: XReg,
    },
    /// `b sym` to a symbol that is not a label of the function: a tail call.
    TailCall {
        callee: String,
    },
    /// Any other data-processing instruction (logical, shifts, bitfields, multiply, divide,
    /// conditional select, 32-bit forms, …): writes `rd` (xzr: nothing), sets the flags when
    /// `flags`. The rules give the result an unknown value (the Lean `dpDest` rule).
    Dp {
        rd: XReg,
        flags: bool,
    },
    /// `ccmp`/`ccmn`: only the flags change, to values the rules do not follow.
    CondCmp,
    /// A SIMD/FP data-processing instruction (audit A-11, the Lean `simdDst`): the general
    /// register it writes (`umov`, `fmov w, s`, `fcvtzs`), else the vector register it writes
    /// (`vd`, its number); `fcmp`/`fccmp` write neither. The rules type no vector register:
    /// the general register gets an unknown word, the flags are forgotten.
    Simd {
        gpr: Option<XReg>,
        vd: Option<u8>,
        /// `fcmp`/`fccmp`: the flags change (to values not followed); kept otherwise.
        flags: bool,
    },
    /// A SIMD/FP load or store (`ldr`/`str`/`ldur`/`stur` of b/h/s/d/q registers, `ldp`/`stp`
    /// of s/d/q registers; the Lean `simdMemSuccs`): the vector registers, the bytes of each,
    /// the address.
    SimdMem {
        load: bool,
        vts: Vec<u8>,
        bytes: u8,
        addr: Addr,
        /// `ld1`/`st1` (multiple structures): loads never restore v8 to v15, stores go to
        /// capabilities only.
        multi: bool,
    },
    /// An instruction whose value the rules follow (the Lean `valInfo`): constants, bitfield
    /// moves, `and` with an immediate, multiply-add. When the rule does not apply (an operand
    /// with no known value, a form it does not follow) the result is an unknown word, as `Dp`.
    Val {
        rd: XReg,
        op: ValOp,
    },
    /// `csel`/`csinc rd, rn, rm, cond` as encoded (`cset rd, c` is `csinc rd, zr, zr, !c`,
    /// `cinc rd, rn, c` is `csinc rd, rn, rn, !c`): `rn` where `cond` holds, else `rm` (plus
    /// one for `inc`).
    Sel {
        rd: XReg,
        rn: XReg,
        rm: XReg,
        cond: Cond,
        inc: bool,
        w32: bool,
    },
    /// `svc #imm`: a system call (`#0`, under the Linux AArch64 model).
    Svc {
        imm: u16,
    },
    /// Outside the profile: kept so the checker can say which instruction it is.
    Other {
        mnemonic: String,
    },
}

impl Ins {
    pub fn target_mut(&mut self) -> Option<&mut Label> {
        match self {
            Ins::Cbz { target, .. }
            | Ins::BCond { target, .. }
            | Ins::Tbz { target, .. }
            | Ins::B { target } => Some(target),
            _ => None,
        }
    }
}

#[derive(Clone, Debug)]
pub struct PIns {
    pub ins: Ins,
    pub line: usize,
}

#[derive(Clone, Debug)]
pub struct Func {
    pub name: String,
    pub line: usize,
    pub instrs: Vec<PIns>,
    pub labels: BTreeMap<String, usize>,
    /// `inv` / `join` annotations by instruction index, with their source line.
    pub invs: BTreeMap<usize, (SInv, usize)>,
}

#[derive(Clone, Debug, Default)]
pub struct Program {
    pub sigs: Vec<(SSig, usize)>,
    pub funcs: Vec<Func>,
    /// The labels of data sections, with their bytes (as the RISC-V front end reads them).
    pub data: BTreeMap<String, crate::asm::DataSym>,
}

#[derive(Clone, Debug)]
pub struct ParseError {
    pub line: usize,
    pub msg: String,
}

const START_KW: &[&str] = &["fn", "unsafe", "extern", "partial", "inv", "join", "with"];

struct Line<'a> {
    no: usize,
    labels: Vec<&'a str>,
    code: &'a str,
    annot: Option<&'a str>,
}

fn split_line(no: usize, raw: &str) -> Line<'_> {
    let (body, annot) = match raw.find("#:") {
        Some(i) => (&raw[..i], Some(raw[i + 2..].trim())),
        None => (raw, None),
    };
    let body = match body.find("//") {
        Some(i) => &body[..i],
        None => body,
    };
    // a line that starts with `#` is a comment (as LLVM's assembler reads it: `#` starts an
    // immediate only after a mnemonic)
    let body = if body.trim_start().starts_with('#') {
        ""
    } else {
        body
    };
    let mut rest = body.trim();
    let mut labels = Vec::new();
    while let Some(i) = rest.find(':') {
        let cand = rest[..i].trim();
        if !cand.is_empty()
            && !cand.contains(char::is_whitespace)
            && cand
                .chars()
                .all(|c| c.is_alphanumeric() || "._$".contains(c))
        {
            labels.push(cand);
            rest = rest[i + 1..].trim();
        } else {
            break;
        }
    }
    Line {
        no,
        labels,
        code: rest,
        annot,
    }
}

fn first_word(s: &str) -> &str {
    s.split(|c: char| c.is_whitespace() || "[(,:".contains(c))
        .next()
        .unwrap_or("")
}

enum Item {
    Label(String, usize),
    Ins(PIns),
    Inv(SInv, usize),
}

/// Parses a typed AArch64 file.
pub fn parse(src: &str) -> Result<Program, ParseError> {
    let lines: Vec<Line> = src
        .lines()
        .enumerate()
        .map(|(i, l)| split_line(i + 1, l))
        .collect();
    let mut prog = Program::default();
    let mut items = Vec::new();
    let mut sec = Sec {
        name: ".text".into(),
        text_addr: BTreeMap::new(),
        dc: crate::asm::DataCtx::default(),
    };
    let mut i = 0;
    while i < lines.len() {
        let l = &lines[i];
        for lab in &l.labels {
            if sec.in_text() {
                items.push(Item::Label(lab.to_string(), l.no));
            } else {
                sec.dc.label(lab, &sec.name, l.no);
            }
        }
        let mut next = i + 1;
        if let Some(a) = l.annot {
            let mut text = a.to_string();
            while next < lines.len() {
                let n = &lines[next];
                match n.annot {
                    Some(t)
                        if n.labels.is_empty()
                            && n.code.is_empty()
                            && !START_KW.contains(&first_word(t)) =>
                    {
                        text.push(' ');
                        text.push_str(t);
                        next += 1;
                    }
                    _ => break,
                }
            }
            if !text.trim().is_empty() {
                let ann = parse_annot_for(&text, Target::Aarch64)
                    .map_err(|m| ParseError { line: l.no, msg: m })?;
                match ann {
                    Annot::Sig(s) => prog.sigs.push((s, l.no)),
                    Annot::Inv(v) => items.push(Item::Inv(v, l.no)),
                    Annot::With(_) => {
                        return Err(ParseError {
                            line: l.no,
                            msg: "'with' hints are not supported for AArch64 yet".into(),
                        });
                    }
                }
            }
        }
        handle_code(l, &mut sec, &mut items)?;
        i = next;
    }
    prog.data = sec.dc.finish();
    group(prog, items)
}

/// The current section, the code address in each code section, and the data read so far.
struct Sec {
    name: String,
    text_addr: BTreeMap<String, u64>,
    dc: crate::asm::DataCtx,
}

impl Sec {
    fn in_text(&self) -> bool {
        self.name.starts_with(".text")
    }
}

fn handle_code(l: &Line, sec: &mut Sec, items: &mut Vec<Item>) -> Result<(), ParseError> {
    let code = l.code;
    if code.is_empty() {
        return Ok(());
    }
    let perr = |msg: String| ParseError { line: l.no, msg };
    if let Some(d) = code.strip_prefix('.') {
        let name = first_word(d);
        let args = d[name.len()..].trim();
        match name {
            "text" => sec.name = ".text".into(),
            "data" | "bss" | "rodata" => sec.name = format!(".{name}"),
            "section" => sec.name = sec.dc.section(args).trim_matches('"').to_string(),
            "p2align" | "align" | "balign" => {
                let parts: Vec<&str> = args.split(',').map(str::trim).collect();
                let n: u64 = parts
                    .first()
                    .and_then(|s| s.parse().ok())
                    .ok_or_else(|| perr(format!("bad .{name}")))?;
                if parts.len() > 3 {
                    return Err(perr(format!("bad .{name}")));
                }
                let al = if name == "balign" {
                    n
                } else {
                    1u64 << n.min(16)
                };
                if sec.in_text() {
                    // in code the assembler pads with `nop`s whatever the fill (clang writes
                    // `.p2align 4, 0x0, 8`); with a maximum skip, only if that many bytes suffice
                    let zero = |f: &str| f.is_empty() || imm(&format!("#{f}")) == Some(0);
                    if parts.get(1).is_some_and(|f| !zero(f)) {
                        return Err(perr(format!(
                            ".{name} with a nonzero fill value in a code section is not supported"
                        )));
                    }
                    let max: Option<u64> = match parts.get(2) {
                        Some(m) => Some(
                            m.parse()
                                .map_err(|_| perr(format!("bad maximum skip in .{name}")))?,
                        ),
                        None => None,
                    };
                    let a = sec.text_addr.entry(sec.name.clone()).or_insert(0);
                    let pad = if al > 4 { (al - *a % al) % al } else { 0 };
                    if max.is_some_and(|m| pad > m) {
                        // the assembler skips the alignment
                    } else {
                        while al > 4 && *a % al != 0 {
                            items.push(Item::Ins(PIns {
                                ins: Ins::Nop,
                                line: l.no,
                            }));
                            *a += 4;
                        }
                    }
                } else {
                    let fill = match parts.get(1) {
                        Some(f) if !f.is_empty() => Some(
                            imm(&format!("#{f}"))
                                .ok_or_else(|| perr(format!("bad fill in .{name}")))?
                                as u8,
                        ),
                        _ => None,
                    };
                    let s = sec.name.clone();
                    sec.dc.align(&s, al, fill);
                }
            }
            "globl" | "global" | "local" | "weak" | "hidden" | "type" | "size" | "file"
            | "ident" | "addrsig" | "addrsig_sym" | "arch" | "cpu" | "variant_pcs" => {}
            n if n.starts_with("cfi_") => {}
            "word" | "hword" | "half" | "byte" | "quad" | "xword" | "dword" | "zero" | "space"
            | "ascii" | "asciz" | "string" | "2byte" | "4byte" | "8byte" | "fill" | "long"
            | "short" | "int" | "skip"
                if !sec.in_text() =>
            {
                let canon = match name {
                    "xword" => "quad",
                    "hword" => "half",
                    n => n,
                };
                let s = sec.name.clone();
                sec.dc.directive(canon, args, &s).map_err(perr)?;
            }
            other => {
                return Err(perr(format!("directive .{other} is not supported")));
            }
        }
        return Ok(());
    }
    if !sec.in_text() {
        return Err(perr(format!("an instruction in data section {}", sec.name)));
    }
    let ins = parse_ins(code).map_err(perr)?;
    items.push(Item::Ins(PIns { ins, line: l.no }));
    *sec.text_addr.entry(sec.name.clone()).or_insert(0) += 4;
    Ok(())
}

fn group(mut prog: Program, items: Vec<Item>) -> Result<Program, ParseError> {
    let mut cur: Option<Func> = None;
    let mut pending_inv: Option<(SInv, usize)> = None;
    for it in items {
        match it {
            Item::Label(name, line) => {
                if name.starts_with(".L") {
                    let f = cur.as_mut().ok_or(ParseError {
                        line,
                        msg: format!("local label {name} outside a function"),
                    })?;
                    f.labels.insert(name, f.instrs.len());
                } else {
                    if let Some(f) = cur.take() {
                        prog.funcs.push(f);
                    }
                    cur = Some(Func {
                        name,
                        line,
                        instrs: vec![],
                        labels: BTreeMap::new(),
                        invs: BTreeMap::new(),
                    });
                }
            }
            Item::Inv(v, line) => pending_inv = Some((v, line)),
            Item::Ins(p) => {
                let f = cur.as_mut().ok_or(ParseError {
                    line: p.line,
                    msg: "instruction outside a function".into(),
                })?;
                if let Some(v) = pending_inv.take() {
                    f.invs.insert(f.instrs.len(), v);
                }
                f.instrs.push(p);
            }
        }
    }
    if let Some(f) = cur.take() {
        prog.funcs.push(f);
    }
    for f in &mut prog.funcs {
        let labels = f.labels.clone();
        for p in &mut f.instrs {
            if let Ins::B {
                target: Label::Name(n),
            } = &p.ins
                && !labels.contains_key(n.as_str())
                && !n.starts_with(".L")
            {
                p.ins = Ins::TailCall { callee: n.clone() };
                continue;
            }
            if let Some(t) = p.ins.target_mut()
                && let Label::Name(n) = t
            {
                match labels.get(n.as_str()) {
                    Some(&ix) => *t = Label::Local(ix),
                    None => {
                        return Err(ParseError {
                            line: p.line,
                            msg: format!("branch to '{n}', which is not a label of {}", f.name),
                        });
                    }
                }
            }
        }
    }
    Ok(prog)
}

/// Splits operands at top-level commas (not inside `[...]`).
fn operands(rest: &str) -> Vec<String> {
    let mut out = Vec::new();
    let mut depth = 0i32;
    let mut cur = String::new();
    for c in rest.chars() {
        match c {
            '[' => {
                depth += 1;
                cur.push(c)
            }
            ']' => {
                depth -= 1;
                cur.push(c)
            }
            ',' if depth == 0 => out.push(std::mem::take(&mut cur).trim().to_string()),
            _ => cur.push(c),
        }
    }
    if !cur.trim().is_empty() {
        out.push(cur.trim().to_string());
    }
    out
}

fn xreg(s: &str) -> Option<XReg> {
    match s {
        "sp" => Some(XReg::Sp),
        "xzr" => Some(XReg::Zr),
        "lr" => Some(XReg::X(30)),
        "fp" => Some(XReg::X(29)),
        _ => {
            let n: u8 = s.strip_prefix('x')?.parse().ok()?;
            (n < 31).then_some(XReg::X(n))
        }
    }
}

fn imm(s: &str) -> Option<i64> {
    let t = s.trim().strip_prefix('#')?.trim();
    let (neg, t) = match t.strip_prefix('-') {
        Some(t) => (true, t),
        None => (false, t),
    };
    let v = if let Some(h) = t.strip_prefix("0x") {
        i64::from_str_radix(h, 16)
            .ok()
            .or_else(|| u64::from_str_radix(h, 16).ok().map(|u| u as i64))?
    } else {
        t.parse::<i64>().ok()?
    };
    Some(if neg { v.wrapping_neg() } else { v })
}

/// A general-purpose register of either width, as its number (`w5` is register 5).
fn any_reg(s: &str) -> Option<XReg> {
    match s {
        "wsp" => Some(XReg::Sp),
        "wzr" => Some(XReg::Zr),
        _ => match s.strip_prefix('w') {
            Some(n) => {
                let n: u8 = n.parse().ok()?;
                (n < 31).then_some(XReg::X(n))
            }
            None => xreg(s),
        },
    }
}

/// Data-processing mnemonics (aliases included) whose first operand is the register written,
/// and whether they set the flags.
const DP: &[(&str, bool)] = &[
    ("and", false),
    ("orr", false),
    ("eor", false),
    ("bic", false),
    ("orn", false),
    ("eon", false),
    ("ands", true),
    ("bics", true),
    ("mov", false),
    ("movz", false),
    ("movn", false),
    ("movk", false),
    ("mvn", false),
    ("lsl", false),
    ("lsr", false),
    ("asr", false),
    ("ror", false),
    ("ubfm", false),
    ("sbfm", false),
    ("bfm", false),
    ("ubfx", false),
    ("sbfx", false),
    ("bfi", false),
    ("bfxil", false),
    ("ubfiz", false),
    ("sbfiz", false),
    ("bfc", false),
    ("sxtb", false),
    ("sxth", false),
    ("sxtw", false),
    ("uxtb", false),
    ("uxth", false),
    ("extr", false),
    ("add", false),
    ("adds", true),
    ("sub", false),
    ("subs", true),
    ("neg", false),
    ("negs", true),
    ("adc", false),
    ("adcs", true),
    ("sbc", false),
    ("sbcs", true),
    ("ngc", false),
    ("ngcs", true),
    ("csel", false),
    ("csinc", false),
    ("csinv", false),
    ("csneg", false),
    ("cset", false),
    ("csetm", false),
    ("cinc", false),
    ("cinv", false),
    ("cneg", false),
    ("rbit", false),
    ("rev", false),
    ("rev16", false),
    ("rev32", false),
    ("clz", false),
    ("cls", false),
    ("udiv", false),
    ("sdiv", false),
    ("lslv", false),
    ("lsrv", false),
    ("asrv", false),
    ("rorv", false),
    ("madd", false),
    ("msub", false),
    ("mul", false),
    ("mneg", false),
    ("smaddl", false),
    ("smsubl", false),
    ("umaddl", false),
    ("umsubl", false),
    ("smull", false),
    ("umull", false),
    ("smnegl", false),
    ("umnegl", false),
    ("smulh", false),
    ("umulh", false),
    ("adr", false),
    ("adrp", false),
    ("crc32b", false),
    ("crc32h", false),
    ("crc32w", false),
    ("crc32x", false),
    ("crc32cb", false),
    ("crc32ch", false),
    ("crc32cw", false),
    ("crc32cx", false),
];

/// Flag-setting comparisons written without a destination: `cmp`, `cmn`, `tst`.
const DP_FLAGS: &[&str] = &["cmp", "cmn", "tst"];

/// An operand that names a SIMD/FP register or a lane: the instruction is not a
/// general-purpose data-processing one.
fn simd_operand(s: &str) -> bool {
    let t = s.trim();
    let first = t.chars().next().unwrap_or(' ');
    t.contains('.')
        || t.starts_with('{')
        || ("vqdshb".contains(first) && t.len() > 1 && t[1..].chars().all(|c| c.is_ascii_digit()))
}

/// The generic reading of a data-processing instruction (`Ins::Dp`), when the text is one.
fn dp_ins(mn: &str, ops: &[String]) -> Option<Ins> {
    if ops.iter().any(|o| simd_operand(o)) {
        return None;
    }
    if DP_FLAGS.contains(&mn) {
        return any_reg(ops.first()?).map(|_| Ins::Dp {
            rd: XReg::Zr,
            flags: true,
        });
    }
    if mn == "ccmp" || mn == "ccmn" {
        return any_reg(ops.first()?).map(|_| Ins::CondCmp);
    }
    let (_, flags) = DP.iter().find(|(m, _)| *m == mn)?;
    let rd = any_reg(ops.first()?)?;
    Some(Ins::Dp { rd, flags: *flags })
}

/// `lsl #k`.
fn lsl(s: &str) -> Option<u32> {
    let t = s.trim().strip_prefix("lsl")?;
    u32::try_from(imm(t)?).ok()
}

fn label(s: &str) -> Label {
    Label::Name(s.trim().to_string())
}

fn addr(ops: &[String]) -> Option<Addr> {
    let m = ops.first()?;
    let (inner, pre) = match m.strip_suffix('!') {
        Some(t) => (t, true),
        None => (m.as_str(), false),
    };
    let inner = inner.trim().strip_prefix('[')?.strip_suffix(']')?;
    let parts: Vec<&str> = inner.split(',').map(str::trim).collect();
    let base = xreg(parts.first()?)?;
    if let Some(lo) = parts.get(1).and_then(|o| o.strip_prefix(":lo12:")) {
        return (ops.len() == 1 && !pre && parts.len() == 2)
            .then(|| sym_off(lo).map(|a| Addr::Lo12(base, a)))
            .flatten();
    }
    // a register index
    if let Some(ix) = parts.get(1).filter(|p| !p.starts_with('#')) {
        if ops.len() != 1 || pre {
            return None;
        }
        let shift = parts.get(2).copied().unwrap_or("lsl #0");
        if parts.len() > 3 {
            return Some(Addr::RegExt);
        }
        // a 64-bit index: `lsl`, or the identity extends `uxtx`/`sxtx`
        if let Some(i) = xreg(ix) {
            let k = lsl(shift)
                .or_else(|| ext_amount(shift, "uxtx"))
                .or_else(|| ext_amount(shift, "sxtx"));
            return match k {
                Some(k) if k < 64 && i != XReg::Sp => Some(Addr::Reg(base, i, k)),
                _ => Some(Addr::RegExt),
            };
        }
        // a 32-bit index, extended
        let i = w_to_x(ix).as_deref().and_then(xreg);
        let ext = ext_amount(shift, "uxtw")
            .map(|k| (Ext::Uxtw, k))
            .or_else(|| ext_amount(shift, "sxtw").map(|k| (Ext::Sxtw, k)));
        return match (i, ext) {
            (Some(i), Some((e, k))) if k < 64 && i != XReg::Sp => Some(Addr::RegW(base, i, e, k)),
            _ => Some(Addr::RegExt),
        };
    }
    let off = match parts.get(1) {
        Some(o) => imm(o)?,
        None => 0,
    };
    if parts.len() > 2 {
        return None;
    }
    match (ops.len(), pre) {
        (1, false) => Some(Addr::Offset(base, off)),
        (1, true) if parts.len() == 2 => Some(Addr::Pre(base, off)),
        (2, false) if parts.len() == 1 => Some(Addr::Post(base, imm(&ops[1])?)),
        _ => None,
    }
}

/// `w5` → `x5`, `wzr` → `xzr`, `wsp` → `sp`: `None` for anything that is not a `w` register.
fn w_to_x(s: &str) -> Option<String> {
    match s {
        "wzr" => Some("xzr".into()),
        "wsp" => Some("sp".into()),
        _ => {
            let n: u8 = s.strip_prefix('w')?.parse().ok()?;
            (n < 31).then(|| format!("x{n}"))
        }
    }
}

/// A 32-bit `add`/`sub`/`cmp`/`cmn`/`neg`/`mov`/`cbz` whose register operands are all `w`
/// registers (immediates, shifts and labels as they are). Other 32-bit instructions are
/// data-processing ones with an unknown result (`Ins::Dp`).
fn w32_form(mn: &str, ops: &[String]) -> Option<Ins> {
    const W32: &[&str] = &[
        "add", "adds", "sub", "subs", "cmp", "cmn", "neg", "negs", "mov", "cbz", "cbnz",
    ];
    if !W32.contains(&mn) || ops.is_empty() {
        return None;
    }
    let is_branch = mn == "cbz" || mn == "cbnz";
    let mut xs = Vec::new();
    let mut any = false;
    for (k, o) in ops.iter().enumerate() {
        // a branch's label, an immediate or a shift: as it is
        if (is_branch && k == 1) || o.starts_with('#') || o.starts_with("lsl") {
            xs.push(o.clone());
        } else {
            xs.push(w_to_x(o)?);
            any = true;
        }
    }
    if !any {
        return None;
    }
    let text = format!("{mn} {}", xs.join(", "));
    match parse_ins(&text).ok()? {
        Ins::AddSubReg {
            op,
            rd,
            rn,
            rm,
            lsl,
            ..
        } if lsl < 32 => Some(Ins::AddSubReg {
            op,
            rd,
            rn,
            rm,
            lsl,
            w32: true,
        }),
        Ins::AddSubImm {
            op,
            rd,
            rn,
            imm,
            sh,
            ..
        } => Some(Ins::AddSubImm {
            op,
            rd,
            rn,
            imm,
            sh,
            w32: true,
        }),
        Ins::Mov { rd, rm, .. } => Some(Ins::Mov { rd, rm, w32: true }),
        Ins::Cbz { nz, rt, target, .. } => Some(Ins::Cbz {
            nz,
            rt,
            target,
            w32: true,
        }),
        // `mov wd, #imm` and the rest: a 32-bit write the rules do not follow
        _ => None,
    }
}

/// One instruction. Anything this parser does not recognise is `Ins::Other`, so that the
/// checker can reject it as outside the profile with its name; only text that is not an
/// instruction at all is a parse error.
pub fn parse_ins(code: &str) -> Result<Ins, String> {
    let (mn, rest) = match code.find(char::is_whitespace) {
        Some(i) => (&code[..i], code[i..].trim()),
        None => (code, ""),
    };
    let mn = mn.to_ascii_lowercase();
    let ops = operands(rest);
    let other = || Ins::Other {
        mnemonic: mn.clone(),
    };
    let r = |k: usize| ops.get(k).and_then(|s| xreg(s));
    let n = ops.len();
    let addsub = |op: AddSubOp, rd: XReg, rn: XReg, rest: &[String]| -> Option<Ins> {
        match rest {
            [m] if m.starts_with('#') => {
                let v = imm(m)?;
                (0..4096).contains(&v).then_some(Ins::AddSubImm {
                    op,
                    rd,
                    rn,
                    imm: v as u32,
                    sh: false,
                    w32: false,
                })
            }
            [m, s] if m.starts_with('#') => {
                let v = imm(m)?;
                (lsl(s)? == 12 && (0..4096).contains(&v)).then_some(Ins::AddSubImm {
                    op,
                    rd,
                    rn,
                    imm: v as u32,
                    sh: true,
                    w32: false,
                })
            }
            // the shifted-register form: neither operand is sp (with sp it is the extended form)
            [m] => {
                let rm = xreg(m)?;
                (rd != XReg::Sp && rn != XReg::Sp && rm != XReg::Sp).then_some(Ins::AddSubReg {
                    op,
                    rd,
                    rn,
                    rm,
                    lsl: 0,
                    w32: false,
                })
            }
            [m, s] => {
                let rm = xreg(m)?;
                let k = lsl(s)?;
                (k < 64 && rd != XReg::Sp && rn != XReg::Sp && rm != XReg::Sp).then_some(
                    Ins::AddSubReg {
                        op,
                        rd,
                        rn,
                        rm,
                        lsl: k,
                        w32: false,
                    },
                )
            }
            _ => None,
        }
    };
    // the 32-bit forms of the instructions the rules follow at 32 bits: every register operand a
    // `w` register; read as the `x` form, then marked
    if let Some(i) = w32_form(&mn, &ops) {
        return Ok(i);
    }
    match mn.as_str() {
        "adrp" | "adr" if n == 2 => {
            if let (Some(rd), Some(at)) = (xreg(&ops[0]), sym_off(&ops[1])) {
                return Ok(Ins::Adr {
                    rd,
                    at,
                    page: mn == "adrp",
                });
            }
        }
        "add" if n == 3 && ops[2].starts_with(":lo12:") => {
            if let (Some(rd), Some(rn), Some(at)) =
                (xreg(&ops[0]), xreg(&ops[1]), sym_off(&ops[2][6..]))
            {
                return Ok(Ins::AddLo12 { rd, rn, at });
            }
        }
        "nop" if n == 0 => return Ok(Ins::Nop),
        _ => {}
    }
    if let Some(i) = val_ins(&mn, &ops) {
        return Ok(i);
    }
    let parsed: Option<Ins> = match mn.as_str() {
        "add" | "adds" | "sub" | "subs" if n >= 3 => {
            let op = match mn.as_str() {
                "add" => AddSubOp::Add,
                "adds" => AddSubOp::Adds,
                "sub" => AddSubOp::Sub,
                _ => AddSubOp::Subs,
            };
            // the flag-setting forms write xzr where the encoding has 31
            match (r(0), r(1)) {
                (Some(rd), Some(rn)) => addsub(op, rd, rn, &ops[2..]),
                _ => None,
            }
        }
        "cmp" | "cmn" if n >= 2 => {
            let op = if mn == "cmp" {
                AddSubOp::Subs
            } else {
                AddSubOp::Adds
            };
            r(0).and_then(|rn| addsub(op, XReg::Zr, rn, &ops[1..]))
        }
        "neg" | "negs" if n == 2 => {
            let op = if mn == "neg" {
                AddSubOp::Sub
            } else {
                AddSubOp::Subs
            };
            match (r(0), r(1)) {
                (Some(rd), Some(rm)) if rm != XReg::Sp && rd != XReg::Sp => Some(Ins::AddSubReg {
                    op,
                    rd,
                    rn: XReg::Zr,
                    rm,
                    lsl: 0,
                    w32: false,
                }),
                _ => None,
            }
        }
        "mov" if n == 2 => {
            match (r(0), r(1)) {
                // to or from sp: `add xd, xn, #0`
                (Some(rd), Some(rm)) if rd == XReg::Sp || rm == XReg::Sp => Some(Ins::AddSubImm {
                    op: AddSubOp::Add,
                    rd,
                    rn: rm,
                    imm: 0,
                    sh: false,
                    w32: false,
                }),
                (Some(rd), Some(rm)) => Some(Ins::Mov { rd, rm, w32: false }),
                _ => None,
            }
        }
        "cbz" | "cbnz" if n == 2 => r(0).map(|rt| Ins::Cbz {
            nz: mn == "cbnz",
            rt,
            target: label(&ops[1]),
            w32: false,
        }),
        "tbz" | "tbnz" if n == 3 => match (any_reg(&ops[0]), imm(&ops[1])) {
            (Some(rt), Some(b)) if rt != XReg::Sp && (0..64).contains(&b) => Some(Ins::Tbz {
                nz: mn == "tbnz",
                rt,
                bit: b as u32,
                target: label(&ops[2]),
            }),
            _ => None,
        },
        "csel" | "csinc" | "cset" | "cinc" => {
            let w32 = ops.first().is_some_and(|o| o.trim().starts_with('w'));
            let r = |i: usize| {
                ops.get(i)
                    .and_then(|o| any_reg(o))
                    .filter(|r| *r != XReg::Sp)
            };
            let c = |i: usize| ops.get(i).and_then(|o| Cond::parse(o.trim()));
            match (mn.as_str(), n) {
                ("csel" | "csinc", 4) => match (r(0), r(1), r(2), c(3)) {
                    (Some(rd), Some(rn), Some(rm), Some(cond)) => Some(Ins::Sel {
                        rd,
                        rn,
                        rm,
                        cond,
                        inc: mn == "csinc",
                        w32,
                    }),
                    _ => None,
                },
                ("cset", 2) => match (r(0), c(1).and_then(Cond::invert)) {
                    (Some(rd), Some(cond)) => Some(Ins::Sel {
                        rd,
                        rn: XReg::Zr,
                        rm: XReg::Zr,
                        cond,
                        inc: true,
                        w32,
                    }),
                    _ => None,
                },
                ("cinc", 3) => match (r(0), r(1), c(2).and_then(Cond::invert)) {
                    (Some(rd), Some(rn), Some(cond)) => Some(Ins::Sel {
                        rd,
                        rn,
                        rm: rn,
                        cond,
                        inc: true,
                        w32,
                    }),
                    _ => None,
                },
                _ => None,
            }
        }
        "b" if n == 1 => Some(Ins::B {
            target: label(&ops[0]),
        }),
        "blr" if n == 1 => match xreg(&ops[0]) {
            Some(rn) if rn != XReg::Sp && rn != XReg::Zr => Some(Ins::Blr { rn }),
            _ => None,
        },
        "bl" if n == 1 && !ops[0].is_empty() && !ops[0].starts_with(".L") => Some(Ins::Bl {
            callee: ops[0].trim().to_string(),
        }),
        m if m.starts_with("b.") && n == 1 => Cond::parse(&m[2..]).map(|cond| Ins::BCond {
            cond,
            target: label(&ops[0]),
        }),
        "ldr" | "ldur" | "ldrb" | "ldurb" | "ldrh" | "ldurh" | "ldrsb" | "ldursb" | "ldrsh"
        | "ldursh" | "ldrsw" | "ldursw"
            if n >= 2 =>
        {
            let base = mn.trim_start_matches("ldur").trim_start_matches("ldr");
            let signed = base.starts_with('s');
            let wide = ops[0].starts_with('x');
            let bytes = match base.trim_start_matches('s') {
                "b" => 1,
                "h" => 2,
                "w" => 4,
                _ if wide => 8,
                _ => 4,
            };
            match (any_reg(&ops[0]), addr(&ops[1..])) {
                (Some(rt), Some(a)) if rt != XReg::Sp && rt != XReg::Zr => Some(Ins::Ldr {
                    rt,
                    addr: a,
                    bytes,
                    signed,
                }),
                _ => None,
            }
        }
        "stp" | "ldp"
            if n >= 3
                && ((ops[0].starts_with('x') && ops[1].starts_with('x'))
                    || (ops[0].starts_with('w') && ops[1].starts_with('w'))) =>
        {
            let w32 = ops[0].starts_with('w');
            let reg = |o: &str| if w32 { xreg(&w_to_x(o)?) } else { xreg(o) };
            match (reg(&ops[0]), reg(&ops[1]), addr(&ops[2..])) {
                (Some(rt1), Some(rt2), Some(a))
                    if rt1 != XReg::Sp
                        && rt2 != XReg::Sp
                        && matches!(a, Addr::Offset(..) | Addr::Pre(..) | Addr::Post(..)) =>
                {
                    Some(Ins::Pair {
                        load: mn == "ldp",
                        rt1,
                        rt2,
                        addr: a,
                        w32,
                    })
                }
                _ => None,
            }
        }
        "str" | "stur" | "strb" | "sturb" | "strh" | "sturh" if n >= 2 => {
            let base = mn.trim_start_matches("stur").trim_start_matches("str");
            let wide = ops[0].starts_with('x');
            let bytes = match base {
                "b" => 1,
                "h" => 2,
                _ if wide => 8,
                _ => 4,
            };
            match (any_reg(&ops[0]), addr(&ops[1..])) {
                (Some(rt), Some(a)) if rt != XReg::Sp => Some(Ins::Str { rt, addr: a, bytes }),
                _ => None,
            }
        }
        "ret" => match n {
            0 => Some(Ins::Ret { rn: XReg::X(30) }),
            1 => r(0).map(|rn| Ins::Ret { rn }),
            _ => None,
        },
        "svc" if n == 1 => imm(&ops[0])
            .and_then(|v| u16::try_from(v).ok())
            .map(|imm| Ins::Svc { imm }),
        _ => None,
    };
    Ok(parsed
        .or_else(|| simd_mem(&mn, &ops))
        .or_else(|| simd_ins(&mn, &ops))
        .or_else(|| dp_ins(&mn, &ops))
        .unwrap_or_else(other))
}

/// The number of a vector register operand (`v3.4s`, `q3`, `d3`, `s3`, `h3`, `b3`, `v3.s[1]`).
fn vreg_num(o: &str) -> Option<u8> {
    let t = o.trim();
    let first = t.chars().next()?;
    if !"vqdshb".contains(first) {
        return None;
    }
    let digits: String = t[1..].chars().take_while(|c| c.is_ascii_digit()).collect();
    let n: u8 = digits.parse().ok()?;
    (n < 32).then_some(n)
}

/// The bytes of a scalar vector register name (`b`, `h`, `s`, `d`, `q`).
fn vbytes(o: &str) -> Option<u8> {
    match o.trim().chars().next()? {
        'b' => Some(1),
        'h' => Some(2),
        's' => Some(4),
        'd' => Some(8),
        'q' => Some(16),
        _ => None,
    }
}

/// `ld1`/`st1` of multiple structures (`ld1 { v0.4s, v1.4s }, [x0], #32`; the Lean
/// `simdLdSt1Multi`): one to four consecutive registers (mod 32) of one arrangement, whole
/// (8 bytes for `.8b`/`.4h`/`.2s`/`.1d`, 16 for `.16b`/`.8h`/`.4s`/`.2d`), at the base, with
/// no write-back or a post-index by their size. A post-index by a register is not followed.
fn simd_ld1(mn: &str, ops: &[String]) -> Option<Ins> {
    let load = match mn {
        "ld1" | "ld1r" => true,
        "st1" => false,
        _ => return None,
    };
    // `operands` splits the list at its commas: rejoin it up to the closing brace
    let close = ops.iter().position(|o| o.ends_with('}'))?;
    let list = ops[..=close].join(",");
    let list = list.trim().strip_prefix('{')?.strip_suffix('}')?;
    let regs: Vec<&str> = list.split(',').map(str::trim).collect();
    if regs.is_empty() || regs.len() > 4 || (mn == "ld1r" && regs.len() != 1) {
        return None;
    }
    let mut vts = Vec::new();
    let mut arr = None;
    for r in &regs {
        let (v, a) = r.split_once('.')?;
        if !v.starts_with('v') || arr.is_some_and(|x| x != a) {
            return None;
        }
        arr = Some(a);
        vts.push(vreg_num(r)?);
    }
    let arr = arr?;
    let bytes = if mn == "ld1r" {
        match arr {
            "8b" | "16b" => 1,
            "4h" | "8h" => 2,
            "2s" | "4s" => 4,
            "1d" | "2d" => 8,
            _ => return None,
        }
    } else {
        match arr {
            "8b" | "4h" | "2s" | "1d" => 8u8,
            "16b" | "8h" | "4s" | "2d" => 16,
            _ => return None,
        }
    };
    if vts.windows(2).any(|w| w[1] != (w[0] + 1) % 32) {
        return None;
    }
    let total = bytes as i64 * vts.len() as i64;
    let a = match addr(&ops[close + 1..])? {
        Addr::Offset(b, 0) if ops.len() == close + 2 => Addr::Offset(b, 0),
        Addr::Post(b, o) if o == total => Addr::Post(b, o),
        _ => return None,
    };
    Some(Ins::SimdMem {
        load,
        vts,
        bytes,
        addr: a,
        multi: true,
    })
}

/// A SIMD/FP load or store (`Ins::SimdMem`).
fn simd_mem(mn: &str, ops: &[String]) -> Option<Ins> {
    if matches!(mn, "ld1" | "st1" | "ld1r") {
        return simd_ld1(mn, ops);
    }
    let load = match mn {
        "ldr" | "ldur" | "ldp" => true,
        "str" | "stur" | "stp" => false,
        _ => return None,
    };
    let pair = mn == "ldp" || mn == "stp";
    let nv = if pair { 2 } else { 1 };
    if ops.len() < nv + 1
        || !ops[..nv]
            .iter()
            .all(|o| simd_operand(o) && !o.contains('.'))
    {
        return None;
    }
    let bytes = vbytes(&ops[0])?;
    let mut vts = Vec::new();
    for o in &ops[..nv] {
        if vbytes(o)? != bytes {
            return None;
        }
        vts.push(vreg_num(o)?);
    }
    let a = addr(&ops[nv..])?;
    if pair && !matches!(a, Addr::Offset(..) | Addr::Pre(..) | Addr::Post(..)) {
        return None;
    }
    if pair && vts[0] == vts[1] && load {
        return None;
    }
    Some(Ins::SimdMem {
        load,
        vts,
        bytes,
        addr: a,
        multi: false,
    })
}

/// A SIMD/FP data-processing instruction (`Ins::Simd`): one with a vector operand that is not a
/// load or store and not a cryptographic instruction (outside the profile, as in Lean).
fn simd_ins(mn: &str, ops: &[String]) -> Option<Ins> {
    if !ops.iter().any(|o| simd_operand(o)) {
        return None;
    }
    let mem = ["ld", "st", "prfm"];
    if mem.iter().any(|m| mn.starts_with(m)) {
        return None;
    }
    let crypto = ["aes", "sha", "eor3", "bcax", "rax1", "xar", "sm3", "sm4"];
    if crypto.iter().any(|m| mn.starts_with(m)) {
        return None;
    }
    if matches!(mn, "fcmp" | "fcmpe" | "fccmp" | "fccmpe") {
        return Some(Ins::Simd {
            gpr: None,
            vd: None,
            flags: true,
        });
    }
    let d = ops.first()?;
    if simd_operand(d) {
        return vreg_num(d).map(|n| Ins::Simd {
            gpr: None,
            vd: Some(n),
            flags: false,
        });
    }
    let r = if d.starts_with('w') {
        xreg(&w_to_x(d)?)?
    } else {
        xreg(d)?
    };
    (r != XReg::Sp).then_some(Ins::Simd {
        gpr: Some(r),
        vd: None,
        flags: false,
    })
}

/// The numbering signatures use for an operand register, for messages.
pub fn reg_num_name(n: u8) -> &'static str {
    Target::Aarch64.reg_name(crate::isa::Reg(n))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn instructions() {
        assert_eq!(
            parse_ins("ldr x3, [x0], #8").unwrap(),
            Ins::Ldr {
                rt: XReg::X(3),
                addr: Addr::Post(XReg::X(0), 8),
                bytes: 8,
                signed: false
            }
        );
        assert_eq!(
            parse_ins("ldr x3, [x0, #8]!").unwrap(),
            Ins::Ldr {
                rt: XReg::X(3),
                addr: Addr::Pre(XReg::X(0), 8),
                bytes: 8,
                signed: false
            }
        );
        assert_eq!(
            parse_ins("ldr x3, [x0]").unwrap(),
            Ins::Ldr {
                rt: XReg::X(3),
                addr: Addr::Offset(XReg::X(0), 0),
                bytes: 8,
                signed: false
            }
        );
        assert_eq!(
            parse_ins("ldrb w9, [x0, x8]").unwrap(),
            Ins::Ldr {
                rt: XReg::X(9),
                addr: Addr::Reg(XReg::X(0), XReg::X(8), 0),
                bytes: 1,
                signed: false
            }
        );
        assert_eq!(
            parse_ins("ldr x9, [x8, x9, lsl #3]").unwrap(),
            Ins::Ldr {
                rt: XReg::X(9),
                addr: Addr::Reg(XReg::X(8), XReg::X(9), 3),
                bytes: 8,
                signed: false
            }
        );
        assert_eq!(
            parse_ins("ldrsw x1, [x2], #4").unwrap(),
            Ins::Ldr {
                rt: XReg::X(1),
                addr: Addr::Post(XReg::X(2), 4),
                bytes: 4,
                signed: true
            }
        );
        // value forms: aliases resolved to the encoding's fields
        let bf = |rn, signed, w32, immr, imms| ValOp::Bitfield {
            rn,
            signed,
            w32,
            immr,
            imms,
        };
        let val = |s: &str| match parse_ins(s).unwrap() {
            Ins::Val { op, .. } => Some(op),
            _ => None,
        };
        assert_eq!(
            val("lsl x8, x1, #3"),
            Some(bf(XReg::X(1), false, false, 61, 60))
        );
        assert_eq!(
            val("lsl x8, x1, #0"),
            Some(bf(XReg::X(1), false, false, 0, 63))
        );
        assert_eq!(
            val("lsr w8, w1, #1"),
            Some(bf(XReg::X(1), false, true, 1, 31))
        );
        assert_eq!(
            val("asr x8, x1, #2"),
            Some(bf(XReg::X(1), true, false, 2, 63))
        );
        assert_eq!(
            val("ubfx x8, x1, #4, #4"),
            Some(bf(XReg::X(1), false, false, 4, 7))
        );
        assert_eq!(
            val("ubfiz x8, x2, #2, #32"),
            Some(bf(XReg::X(2), false, false, 62, 31))
        );
        assert_eq!(val("uxtb w8, w1"), Some(bf(XReg::X(1), false, true, 0, 7)));
        assert_eq!(val("mov w0, #-1"), Some(ValOp::Const(0xffff_ffff)));
        assert_eq!(val("mov x0, #-2"), Some(ValOp::Const(u64::MAX - 1)));
        assert_eq!(val("movn w0, #1, lsl #16"), Some(ValOp::Const(0xfffe_ffff)));
        assert_eq!(
            val("movk w8, #1, lsl #16"),
            Some(ValOp::Movk {
                imm: 1,
                hw: 16,
                w32: true
            })
        );
        assert_eq!(
            val("mul x8, x1, x8"),
            Some(ValOp::Madd {
                rn: XReg::X(1),
                rm: XReg::X(8),
                ra: XReg::Zr,
                sub: false,
                w32: false
            })
        );
        assert_eq!(
            parse_ins("tbnz w2, #31, .LBB0_3").unwrap(),
            Ins::Tbz {
                nz: true,
                rt: XReg::X(2),
                bit: 31,
                target: Label::Name(".LBB0_3".into())
            }
        );
        // mixed widths and the register forms are not value forms
        assert_eq!(val("lsl x8, x1, x2"), None);
        assert_eq!(val("sxtw x8, w1"), None);
        assert_eq!(val("mov x0, sp"), None);
        assert_eq!(
            parse_ins("ldr x0, [x8, w2, uxtw #3]").unwrap(),
            Ins::Ldr {
                rt: XReg::X(0),
                addr: Addr::RegW(XReg::X(8), XReg::X(2), Ext::Uxtw, 3),
                bytes: 8,
                signed: false
            }
        );
        assert_eq!(
            parse_ins("ldrb w0, [x0, w1, sxtw]").unwrap(),
            Ins::Ldr {
                rt: XReg::X(0),
                addr: Addr::RegW(XReg::X(0), XReg::X(1), Ext::Sxtw, 0),
                bytes: 1,
                signed: false
            }
        );
        assert_eq!(
            parse_ins("ldr x0, [x0, x1, sxtx #3]").unwrap(),
            Ins::Ldr {
                rt: XReg::X(0),
                addr: Addr::Reg(XReg::X(0), XReg::X(1), 3),
                bytes: 8,
                signed: false
            }
        );
        assert_eq!(
            parse_ins("ldr x0, [x0, w1, lsl #3]").unwrap(),
            Ins::Ldr {
                rt: XReg::X(0),
                addr: Addr::RegExt,
                bytes: 8,
                signed: false
            }
        );
        assert_eq!(
            parse_ins("subs x1, x1, #1").unwrap(),
            Ins::AddSubImm {
                op: AddSubOp::Subs,
                rd: XReg::X(1),
                rn: XReg::X(1),
                imm: 1,
                sh: false,
                w32: false
            }
        );
        assert_eq!(
            parse_ins("cmp x1, #4").unwrap(),
            Ins::AddSubImm {
                op: AddSubOp::Subs,
                rd: XReg::Zr,
                rn: XReg::X(1),
                imm: 4,
                sh: false,
                w32: false
            }
        );
        assert_eq!(
            parse_ins("add x9, x0, x9, lsl #3").unwrap(),
            Ins::AddSubReg {
                op: AddSubOp::Add,
                rd: XReg::X(9),
                rn: XReg::X(0),
                rm: XReg::X(9),
                lsl: 3,
                w32: false
            }
        );
        assert_eq!(
            parse_ins("mov x2, #0").unwrap(),
            Ins::Val {
                rd: XReg::X(2),
                op: ValOp::Const(0)
            }
        );
        assert_eq!(
            parse_ins("mov x8, xzr").unwrap(),
            Ins::Mov {
                rd: XReg::X(8),
                rm: XReg::Zr,
                w32: false
            }
        );
        assert_eq!(parse_ins("ret").unwrap(), Ins::Ret { rn: XReg::X(30) });
        assert_eq!(
            parse_ins("mov w0, w8").unwrap(),
            Ins::Mov {
                rd: XReg::X(0),
                rm: XReg::X(8),
                w32: true
            }
        );
        assert_eq!(
            parse_ins("subs w8, w8, #1").unwrap(),
            Ins::AddSubImm {
                op: AddSubOp::Subs,
                rd: XReg::X(8),
                rn: XReg::X(8),
                imm: 1,
                sh: false,
                w32: true
            }
        );
        assert_eq!(
            parse_ins("cmp w1, w2").unwrap(),
            Ins::AddSubReg {
                op: AddSubOp::Subs,
                rd: XReg::Zr,
                rn: XReg::X(1),
                rm: XReg::X(2),
                lsl: 0,
                w32: true
            }
        );
        assert_eq!(
            parse_ins("mov w0, #5").unwrap(),
            Ins::Val {
                rd: XReg::X(0),
                op: ValOp::Const(5)
            }
        );
        assert_eq!(
            parse_ins("tst x0, #1").unwrap(),
            Ins::Dp {
                rd: XReg::Zr,
                flags: true
            }
        );
        assert_eq!(parse_ins("ccmp x0, x1, #0, ne").unwrap(), Ins::CondCmp);
        // SIMD/FP data processing: the general or vector register written
        assert_eq!(
            parse_ins("fmov x8, d0").unwrap(),
            Ins::Simd {
                gpr: Some(XReg::X(8)),
                vd: None,
                flags: false
            }
        );
        assert_eq!(
            parse_ins("add v0.2d, v2.2d, v0.2d").unwrap(),
            Ins::Simd {
                gpr: None,
                vd: Some(0),
                flags: false
            }
        );
        assert_eq!(
            parse_ins("umov w9, v1.s[2]").unwrap(),
            Ins::Simd {
                gpr: Some(XReg::X(9)),
                vd: None,
                flags: false
            }
        );
        assert_eq!(
            parse_ins("fcmp s0, s1").unwrap(),
            Ins::Simd {
                gpr: None,
                vd: None,
                flags: true
            }
        );
        assert!(matches!(
            parse_ins("aese v0.16b, v1.16b").unwrap(),
            Ins::Other { .. }
        ));
        assert!(matches!(
            parse_ins("ldp q2, q3, [x8, #-16]").unwrap(),
            Ins::SimdMem {
                load: true,
                bytes: 16,
                ..
            }
        ));
        assert_eq!(
            parse_ins("ld1 { v0.4s, v1.4s }, [x0], #32").unwrap(),
            Ins::SimdMem {
                load: true,
                vts: vec![0, 1],
                bytes: 16,
                addr: Addr::Post(XReg::X(0), 32),
                multi: true
            }
        );
        assert_eq!(
            parse_ins("st1 { v31.8b, v0.8b }, [x1]").unwrap(),
            Ins::SimdMem {
                load: false,
                vts: vec![31, 0],
                bytes: 8,
                addr: Addr::Offset(XReg::X(1), 0),
                multi: true
            }
        );
        assert_eq!(
            parse_ins("ld1r { v0.4s }, [x9], #4").unwrap(),
            Ins::SimdMem {
                load: true,
                vts: vec![0],
                bytes: 4,
                addr: Addr::Post(XReg::X(9), 4),
                multi: true,
            }
        );
        for t in [
            "ld1 { v0.s }[1], [x0]",
            "ld1 { v0.4s, v2.4s }, [x0]",
            "ld1 { v0.4s }, [x0], #32",
            "ld1 { v0.4s }, [x0], x2",
            "ld1r { v0.4s }, [x0], #16",
            "ld1r { v0.4s, v1.4s }, [x0]",
            "ld1 { v0.4s, v1.2d }, [x0]",
        ] {
            assert!(matches!(parse_ins(t).unwrap(), Ins::Other { .. }), "{t}");
        }
    }

    #[test]
    fn file() {
        let src = "#: fn f [] in x0: int stack 0\n  .text\nf:\n  mov x1, #1 // one\n.L1:\n  #: inv [] x0: int\n  cbnz x0, .L1\n  ret\n";
        let p = parse(src).unwrap();
        assert_eq!(p.sigs.len(), 1);
        assert_eq!(p.funcs.len(), 1);
        let f = &p.funcs[0];
        assert_eq!(f.instrs.len(), 3);
        assert!(f.invs.contains_key(&1));
        assert_eq!(
            f.instrs[1].ins,
            Ins::Cbz {
                nz: true,
                rt: XReg::X(0),
                target: Label::Local(1),
                w32: false
            }
        );
    }
}
