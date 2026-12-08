//! The text format of relational certificates and its conversion to and from the Lean
//! `Rel.Cert` terms (docs/specification/equivalence.md).
//!
//! ```text
//! nocompiler-rel cert to-text CERT.lean     # a Lean `Cert` term (as `Cert.toLean` prints it) as text
//! nocompiler-rel cert to-lean cert.txt      # text as a Lean `Cert` term
//! ```
//!
//! The text is what a person or a language model edits when inference fails. Nothing in it is
//! trusted: the checker decides, the kernel re-checks.
//!
//! The notation:
//!
//! ```text
//! # comments
//! outs a0                    result registers (default: prove's --outs)
//! zone 16                    stack bytes below the entry sp not compared
//! pre  a1 <u 2**61           an entry fact (over the entry registers)
//! sep  a0, 8*a2, a1, 64      two byte ranges [a0, a0+8*a2) and [a1, a1+64) that do not overlap
//!                            (or wrap): an entry fact, so a precondition of the theorem;
//!                            loads then pass stores the ranges show they miss
//! cut L .LBB0_1 R .LBB0_1    a cut: the left and right program points, each a label of its
//!                            file (.Lxxx or a symbol), label+offset, or an address (0x...)
//!   k 1 1                    visits that end a segment on each side (default 1 1)
//!   vars k s                 the cut's variables (names; v43 is variable 43)
//!   mem 1                    the common or left memory variable (default: the cut's index + 1)
//!   mem-r 2                  optional separate right memory variable
//!   L a0 = a0 + 8*a1 - 8*k   left register a0 at the cut (a0 alone: its entry value)
//!   L free t0 t1             left registers whose values do not matter at the cut (any other
//!                            register not given holds its entry value, which is checked)
//!   R a3 = s
//!   fact k != 0              a fact at the cut (proved on arrival, assumed after); the `pre`
//!                            facts are facts of every cut too
//!   slot L sp - 8 8 = s      a left stack slot: address, width, value
//!   uni L L.a0 & 7 == 0      a unary fact of the left side (L.a0: register a0 at the cut),
//!                            justified by the type at the point, not proved inductive
//!   flags baseR retL ...     baseR baseC retL nostepL nostepR
//!   carry v1000 = a0         a ghost variable's value from the previous node
//! ```
//!
//! Expressions: integers (decimal, 0x.., 2**k, negative), registers by ABI name (entry values),
//! L.reg / R.reg (registers at the cut, in unary facts), variables, + - * & | ^ ~, comparisons
//! == != <u <=u >u >=u <s <=s >s >=s, ! && || for conditions, and functions for the other
//! operations: sll(x, y) srl sra slt sltu min max minu maxu mulh mulhu div divu rem remu andn orn
//! xnor rol ror sh1add sh2add sh3add, addw(x, y) subw ... (32-bit), slli(x, n) srli srai rori,
//! slliw(x, n) ..., clz(x) ctz cpop sextb sexth zexth rev8 orcb, ld(M1, addr) lw(...) ...,
//! st8(M, addr, v), b2w(c), ite(c, x, y), M0 (entry memory), M1 ... (memory variables).

use std::collections::BTreeMap;

pub const REGS: [&str; 32] = [
    "zero", "ra", "sp", "gp", "tp", "t0", "t1", "t2", "s0", "s1", "a0", "a1", "a2", "a3", "a4",
    "a5", "a6", "a7", "s2", "s3", "s4", "s5", "s6", "s7", "s8", "s9", "s10", "s11", "t3", "t4",
    "t5", "t6",
];

/// AArch64 register names in the certificate's numbering: x0 to x30, and 31 is sp.
pub const REGS_A64: [&str; 32] = [
    "x0", "x1", "x2", "x3", "x4", "x5", "x6", "x7", "x8", "x9", "x10", "x11", "x12", "x13", "x14",
    "x15", "x16", "x17", "x18", "x19", "x20", "x21", "x22", "x23", "x24", "x25", "x26", "x27",
    "x28", "x29", "x30", "sp",
];

/// Thumb-2 / AAPCS32 register names in the certificate's numbering: r0..r12, sp (13), lr (14).
pub const REGS_THUMB: [&str; 32] = [
    "r0", "r1", "r2", "r3", "r4", "r5", "r6", "r7", "r8", "r9", "r10", "r11", "r12", "sp", "lr",
    "pc", "r16", "r17", "r18", "r19", "r20", "r21", "r22", "r23", "r24", "r25", "r26", "r27",
    "r28", "r29", "r30", "r31",
];

/// Certificate register naming mode: 0 = RISC-V, 1 = AArch64, 2 = Thumb-2.
static CERT_ARCH: std::sync::atomic::AtomicU8 = std::sync::atomic::AtomicU8::new(0);

pub fn set_a64(on: bool) {
    CERT_ARCH.store(if on { 1 } else { 0 }, std::sync::atomic::Ordering::Relaxed);
}

pub fn set_thumb(on: bool) {
    CERT_ARCH.store(if on { 2 } else { 0 }, std::sync::atomic::Ordering::Relaxed);
}

pub fn is_a64() -> bool {
    CERT_ARCH.load(std::sync::atomic::Ordering::Relaxed) == 1
}

pub fn is_thumb() -> bool {
    CERT_ARCH.load(std::sync::atomic::Ordering::Relaxed) == 2
}

/// The name of register `i` in certificate text.
pub fn regname(i: usize) -> &'static str {
    match CERT_ARCH.load(std::sync::atomic::Ordering::Relaxed) {
        1 => REGS_A64[i],
        2 => REGS_THUMB[i],
        _ => REGS[i],
    }
}

/// A register by ABI name, `fp` or `xN` (AArch64: `xN`, `sp`, `fp` = x29, `lr` = x30;
/// Thumb-2: `r0`..`r14`, `sp` = 13, `lr` = 14, `ip` = 12, `fp` = 11).
pub fn regidx(n: &str) -> Option<u64> {
    if is_a64() {
        return match n {
            "sp" => Some(31),
            "fp" => Some(29),
            "lr" => Some(30),
            _ => n
                .strip_prefix('x')
                .and_then(|d| d.parse::<u64>().ok())
                .filter(|i| *i < 31 && !n[1..].starts_with('+')),
        };
    }
    if is_thumb() {
        return nocompiler_typed::target::Target::Thumb
            .parse_reg(n)
            .map(|r| u64::from(r.0));
    }
    if n == "fp" {
        return Some(8);
    }
    if let Some(i) = REGS.iter().position(|r| *r == n) {
        return Some(i as u64);
    }
    n.strip_prefix('x')
        .and_then(|d| d.parse::<u64>().ok())
        .filter(|i| *i < 32 && !n[1..].starts_with('+'))
}

const ROPS: [&str; 30] = [
    "add", "sub", "sll", "slt", "sltu", "xor", "srl", "sra", "or", "and", "mul", "mulh", "mulhsu",
    "mulhu", "div", "divu", "rem", "remu", "sh1add", "sh2add", "sh3add", "andn", "orn", "xnor",
    "max", "maxu", "min", "minu", "rol", "ror",
];
const RWOPS: [&str; 16] = [
    "addw", "subw", "sllw", "srlw", "sraw", "mulw", "divw", "divuw", "remw", "remuw", "adduw",
    "sh1adduw", "sh2adduw", "sh3adduw", "rolw", "rorw",
];
const UOPS: [&str; 11] = [
    "clz", "ctz", "cpop", "clzw", "ctzw", "cpopw", "sextb", "sexth", "zexth", "rev8", "orcb",
];
const SHOPS: [&str; 5] = ["slli", "srli", "srai", "rori", "slliuw"];
const SHWOPS: [&str; 4] = ["slliw", "srliw", "sraiw", "roriw"];
const LDOPS: [&str; 7] = ["lb", "lh", "lw", "ld", "lbu", "lhu", "lwu"];

/// A term (`Rel.Tm`) as a tree.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum T {
    Var(u64),
    Hv(bool, u64),
    Lit(u64),
    Blit(bool),
    Mvar(u64),
    Rop(String, Box<T>, Box<T>),
    Rwop(String, Box<T>, Box<T>),
    Br(String, Box<T>, Box<T>),
    Uop(String, Box<T>),
    Sh(String, Box<T>, u64),
    Shw(String, Box<T>, u64),
    Ld(String, Box<T>, Box<T>),
    B2w(Box<T>),
    Bnot(Box<T>),
    Ite(Box<T>, Box<T>, Box<T>),
    St(u64, Box<T>, Box<T>, Box<T>),
}

fn b(t: T) -> Box<T> {
    Box::new(t)
}

// ------------------------------------------------------------------------- Lean terms -> trees

/// A value of the Lean subset `Cert.toLean` prints.
#[derive(Clone, Debug, PartialEq)]
pub enum LVal {
    Rec(Vec<(String, LVal)>),
    List(Vec<LVal>),
    Tuple(Vec<LVal>),
    Tm(String, Vec<LVal>),
    Int(i128),
    Bool(bool),
    Name(String),
}

impl LVal {
    fn get(&self, k: &str) -> Option<&LVal> {
        match self {
            LVal::Rec(kv) => kv.iter().find(|(n, _)| n == k).map(|(_, v)| v),
            _ => None,
        }
    }
    fn int(&self) -> Result<i128, String> {
        match self {
            LVal::Int(i) => Ok(*i),
            v => Err(format!("integer expected, got {v:?}")),
        }
    }
    fn list(&self) -> &[LVal] {
        match self {
            LVal::List(xs) | LVal::Tuple(xs) => xs,
            _ => &[],
        }
    }
    fn name(&self) -> Result<&str, String> {
        match self {
            LVal::Name(n) => Ok(n),
            v => Err(format!("name expected, got {v:?}")),
        }
    }
    fn boolean(&self) -> Option<bool> {
        match self {
            LVal::Bool(b) => Some(*b),
            _ => None,
        }
    }
}

fn lean_tokens(s: &str) -> Vec<String> {
    let c: Vec<char> = s.chars().collect();
    let mut out = Vec::new();
    let mut i = 0;
    while i < c.len() {
        let ch = c[i];
        if ch == '0' && i + 1 < c.len() && c[i + 1] == 'x' {
            let mut j = i + 2;
            while j < c.len() && c[j].is_ascii_hexdigit() {
                j += 1;
            }
            if j + 2 < c.len() && c[j] == '#' && c[j + 1] == '6' && c[j + 2] == '4' {
                out.push(c[i..j + 3].iter().collect());
                i = j + 3;
                continue;
            }
        }
        if ch == ':' && i + 1 < c.len() && c[i + 1] == '=' {
            out.push(":=".into());
            i += 2;
            continue;
        }
        if "{}[](),:".contains(ch) {
            out.push(ch.to_string());
            i += 1;
            continue;
        }
        if ch.is_ascii_alphabetic() || ch == '_' || ch == '.' {
            let mut j = i + 1;
            while j < c.len()
                && (c[j].is_ascii_alphanumeric() || c[j] == '_' || c[j] == '.' || c[j] == '\'')
            {
                j += 1;
            }
            out.push(c[i..j].iter().collect());
            i = j;
            continue;
        }
        if ch.is_ascii_digit() || (ch == '-' && i + 1 < c.len() && c[i + 1].is_ascii_digit()) {
            let mut j = i + 1;
            while j < c.len() && c[j].is_ascii_digit() {
                j += 1;
            }
            out.push(c[i..j].iter().collect());
            i = j;
            continue;
        }
        i += 1; // anything else (spaces …) is skipped
    }
    out
}

struct LeanParser {
    toks: Vec<String>,
    i: usize,
}

impl LeanParser {
    fn new(s: &str) -> Self {
        LeanParser {
            toks: lean_tokens(s),
            i: 0,
        }
    }
    fn peek(&self) -> Option<&str> {
        self.toks.get(self.i).map(|s| s.as_str())
    }
    fn take(&mut self, t: Option<&str>) -> Result<String, String> {
        let tok = self.toks.get(self.i).cloned().ok_or("unexpected end")?;
        if let Some(t) = t {
            if tok != t {
                return Err(format!("expected {t}, got {tok}"));
            }
        }
        self.i += 1;
        Ok(tok)
    }
    fn value(&mut self) -> Result<LVal, String> {
        let t = self.peek().ok_or("unexpected end")?.to_string();
        match t.as_str() {
            "some" => {
                self.take(Some("some"))?;
                Ok(LVal::Tm("some".into(), vec![self.value()?]))
            }
            "{" => {
                self.take(Some("{"))?;
                let mut rec = Vec::new();
                while self.peek() != Some("}") {
                    let k = self.take(None)?;
                    self.take(Some(":="))?;
                    let v = self.value()?;
                    rec.push((k, v));
                    if self.peek() == Some(",") {
                        self.take(Some(","))?;
                    }
                }
                self.take(Some("}"))?;
                Ok(LVal::Rec(rec))
            }
            "[" => {
                self.take(Some("["))?;
                let mut xs = Vec::new();
                while self.peek() != Some("]") {
                    xs.push(self.value()?);
                    if self.peek() == Some(",") {
                        self.take(Some(","))?;
                    }
                }
                self.take(Some("]"))?;
                Ok(LVal::List(xs))
            }
            "(" => {
                self.take(Some("("))?;
                if self.peek().is_some_and(|p| p.starts_with('.')) {
                    let name = self.take(None)?[1..].to_string();
                    let mut args = Vec::new();
                    while self.peek() != Some(")") {
                        args.push(self.value()?);
                    }
                    self.take(Some(")"))?;
                    return Ok(LVal::Tm(name, args));
                }
                let mut xs = Vec::new();
                let mut ascribed = false;
                while self.peek() != Some(")") {
                    xs.push(self.value()?);
                    // a type ascription `(x : T)` (as `to-lean` writes them): the value alone
                    if self.peek() == Some(":") {
                        self.take(Some(":"))?;
                        while !matches!(self.peek(), Some(")") | Some(",") | None) {
                            self.take(None)?;
                        }
                        ascribed = true;
                    }
                    if self.peek() == Some(",") {
                        self.take(Some(","))?;
                    }
                }
                self.take(Some(")"))?;
                if ascribed && xs.len() == 1 {
                    return Ok(xs.pop().unwrap_or(LVal::Tuple(vec![])));
                }
                Ok(LVal::Tuple(xs))
            }
            _ => {
                self.take(None)?;
                if let Some(h) = t.strip_suffix("#64") {
                    return Ok(LVal::Int(
                        i128::from_str_radix(&h[2..], 16).map_err(|e| e.to_string())?,
                    ));
                }
                if t == "true" || t == "false" {
                    return Ok(LVal::Bool(t == "true"));
                }
                if let Ok(i) = t.parse::<i128>() {
                    return Ok(LVal::Int(i));
                }
                Ok(LVal::Name(t.rsplit('.').next().unwrap_or(&t).to_string())) // NoCompiler.ROp.add -> add
            }
        }
    }
}

const M64: i128 = 1 << 64;

fn wrap64(i: i128) -> u64 {
    i.rem_euclid(M64) as u64
}

/// A parsed Lean term as a tree.
fn tm_raw(v: &LVal) -> Result<T, String> {
    let LVal::Tm(name, a) = v else {
        return Err(format!("a term expected, got {v:?}"));
    };
    let arg = |k: usize| a.get(k).ok_or(format!("{name}: missing argument"));
    let sub = |k: usize| -> Result<Box<T>, String> { Ok(b(tm_raw(arg(k)?)?)) };
    let n = |k: usize| -> Result<String, String> { Ok(arg(k)?.name()?.to_string()) };
    Ok(match name.as_str() {
        "var" => T::Var(arg(0)?.int()? as u64),
        "hv" => T::Hv(arg(0)?.boolean().ok_or("hv: side")?, arg(1)?.int()? as u64),
        "lit" => T::Lit(wrap64(arg(0)?.int()?)),
        "blit" => T::Blit(arg(0)?.boolean().ok_or("blit: bool")?),
        "mvar" => T::Mvar(arg(0)?.int()? as u64),
        "rop" => T::Rop(n(0)?, sub(1)?, sub(2)?),
        "rwop" => T::Rwop(n(0)?, sub(1)?, sub(2)?),
        "br" => T::Br(n(0)?, sub(1)?, sub(2)?),
        "uop" => T::Uop(n(0)?, sub(1)?),
        "sh" => T::Sh(n(0)?, sub(1)?, arg(2)?.int()? as u64),
        "shw" => T::Shw(n(0)?, sub(1)?, arg(2)?.int()? as u64),
        "ld" => T::Ld(n(0)?, sub(1)?, sub(2)?),
        "b2w" => T::B2w(sub(0)?),
        "bnot" => T::Bnot(sub(0)?),
        "ite" => T::Ite(sub(0)?, sub(1)?, sub(2)?),
        "st" => T::St(arg(0)?.int()? as u64, sub(1)?, sub(2)?, sub(3)?),
        _ => return Err(format!("unknown term constructor {name}")),
    })
}

/// Cosmetic: drop `0 +` and `1 *` (the checker normalises anyway).
fn tidy(t: T) -> T {
    let t = match t {
        T::Rop(o, x, y) => T::Rop(o, b(tidy(*x)), b(tidy(*y))),
        T::Rwop(o, x, y) => T::Rwop(o, b(tidy(*x)), b(tidy(*y))),
        T::Br(o, x, y) => T::Br(o, b(tidy(*x)), b(tidy(*y))),
        T::Uop(o, x) => T::Uop(o, b(tidy(*x))),
        T::Sh(o, x, n) => T::Sh(o, b(tidy(*x)), n),
        T::Shw(o, x, n) => T::Shw(o, b(tidy(*x)), n),
        T::Ld(o, m, a) => T::Ld(o, b(tidy(*m)), b(tidy(*a))),
        T::B2w(c) => T::B2w(b(tidy(*c))),
        T::Bnot(c) => T::Bnot(b(tidy(*c))),
        T::Ite(c, x, y) => T::Ite(b(tidy(*c)), b(tidy(*x)), b(tidy(*y))),
        T::St(w, m, a, v) => T::St(w, b(tidy(*m)), b(tidy(*a)), b(tidy(*v))),
        t => t,
    };
    match t {
        T::Rop(o, x, y) if o == "add" && *x == T::Lit(0) => *y,
        T::Rop(o, x, y) if o == "add" && *y == T::Lit(0) => *x,
        T::Rop(o, x, y) if o == "mul" && *x == T::Lit(1) => *y,
        T::Rop(o, x, y) if o == "mul" && *y == T::Lit(1) => *x,
        t => t,
    }
}

pub fn tm_of_lean(v: &LVal) -> Result<T, String> {
    Ok(tidy(tm_raw(v)?))
}

// ------------------------------------------------------------------------- trees -> text

fn lit_text(w: u64) -> String {
    let w128 = w as i128;
    if w >= 1 << 63 && M64 - w128 <= 1 << 32 {
        return format!("-{}", M64 - w128);
    }
    if w >= 1 << 16 {
        if w.is_power_of_two() {
            return format!("2**{}", w.trailing_zeros());
        }
        return format!("{w:#x}");
    }
    w.to_string()
}

fn var_text(i: u64, names: &BTreeMap<u64, String>) -> String {
    if i < 32 {
        return regname(i as usize).into();
    }
    names.get(&i).cloned().unwrap_or(format!("v{i}"))
}

fn infix(op: &str) -> Option<&'static str> {
    Some(match op {
        "add" => "+",
        "sub" => "-",
        "mul" => "*",
        "and" => "&",
        "or" => "|",
        "xor" => "^",
        _ => return None,
    })
}

fn prec_of(op: &str) -> u32 {
    match op {
        "||" => 1,
        "&&" => 2,
        "cmp" => 4,
        "|" => 5,
        "^" => 6,
        "&" => 7,
        "+" | "-" => 8,
        "*" => 9,
        _ => 0,
    }
}

fn cmp_of(op: &str) -> &'static str {
    match op {
        "beq" => "==",
        "bne" => "!=",
        "blt" => "<s",
        "bge" => ">=s",
        "bltu" => "<u",
        "bgeu" => ">=u",
        _ => "?",
    }
}

/// `k` when the term is the literal −k for a small k.
fn neg_small(t: &T) -> Option<u64> {
    match t {
        T::Lit(w) if *w >= 1 << 63 && M64 - (*w as i128) <= 1 << 32 => {
            Some((M64 - *w as i128) as u64)
        }
        _ => None,
    }
}

pub fn text(t: &T, names: &BTreeMap<u64, String>, prec: u32) -> String {
    let wrap = |s: String, p: u32| if p < prec { format!("({s})") } else { s };
    let tx = |u: &T, p: u32| text(u, names, p);
    match t {
        T::Var(i) => var_text(*i, names),
        T::Hv(side, r) => format!(
            "{}{}",
            if *side { "R." } else { "L." },
            regname(*r as usize)
        ),
        T::Lit(w) => {
            let s = lit_text(*w);
            if s.starts_with('-') && prec > 0 {
                format!("({s})")
            } else {
                s
            }
        }
        T::Blit(v) => (if *v { "true" } else { "false" }).into(),
        T::Mvar(j) => format!("M{j}"),
        T::Rop(op, x, y) => {
            if op == "add" {
                // x + (−k) and x + (−k)·y as subtractions
                if let Some(n) = neg_small(y) {
                    return wrap(format!("{} - {n}", tx(x, 8)), 8);
                }
                if let T::Rop(o2, m, z) = &**y {
                    if o2 == "mul" {
                        if let Some(n) = neg_small(m) {
                            let rhs = if n == 1 {
                                tx(z, 10)
                            } else {
                                format!("{n} * {}", tx(z, 10))
                            };
                            return wrap(format!("{} - {rhs}", tx(x, 8)), 8);
                        }
                    }
                }
            }
            match infix(op) {
                Some(o) => {
                    let p = prec_of(o);
                    wrap(format!("{} {o} {}", tx(x, p), tx(y, p + 1)), p)
                }
                None => format!("{op}({}, {})", tx(x, 0), tx(y, 0)),
            }
        }
        T::Rwop(op, x, y) => format!("{op}({}, {})", tx(x, 0), tx(y, 0)),
        T::Uop(op, x) => format!("{op}({})", tx(x, 0)),
        T::Sh(op, x, n) | T::Shw(op, x, n) => format!("{op}({}, {n})", tx(x, 0)),
        T::Ld(op, m, a) => format!("{op}({}, {})", tx(m, 0), tx(a, 0)),
        T::St(w, m, a, v) => format!("st{w}({}, {}, {})", tx(m, 0), tx(a, 0), tx(v, 0)),
        T::B2w(c) => format!("b2w({})", tx(c, 0)),
        T::Br(op, x, y) => {
            let p = prec_of("cmp");
            wrap(
                format!("{} {} {}", tx(x, p + 1), cmp_of(op), tx(y, p + 1)),
                p,
            )
        }
        T::Bnot(c) => {
            if let T::Br(op, x, y) = &**c {
                if op == "bltu" || op == "blt" {
                    // !(a < b) is b <= a
                    let p = prec_of("cmp");
                    let o = if op == "bltu" { "<=u" } else { "<=s" };
                    return wrap(format!("{} {o} {}", tx(y, p + 1), tx(x, p + 1)), p);
                }
            }
            format!("!{}", tx(c, 10))
        }
        T::Ite(c, x, y) => {
            if **x == T::Blit(true) {
                return wrap(format!("{} || {}", tx(c, 1), tx(y, 2)), 1);
            }
            if **y == T::Blit(false) {
                return wrap(format!("{} && {}", tx(c, 2), tx(x, 3)), 2);
            }
            format!("ite({}, {}, {})", tx(c, 0), tx(x, 0), tx(y, 0))
        }
    }
}

// ------------------------------------------------------------------------- text -> trees

fn expr_tokens(s: &str) -> Result<Vec<String>, String> {
    let c: Vec<char> = s.chars().collect();
    let mut out: Vec<String> = Vec::new();
    let mut i = 0;
    let starts = |i: usize, p: &str| c[i..].iter().take(p.chars().count()).collect::<String>() == p;
    'outer: while i < c.len() {
        if c[i].is_whitespace() {
            i += 1;
            continue;
        }
        for p in [
            "**", "<=u", ">=u", "<=s", ">=s", "<u", ">u", "<s", ">s", "==", "!=", "&&", "||",
        ] {
            if starts(i, p) {
                out.push(p.into());
                i += p.len();
                continue 'outer;
            }
        }
        // L.reg / R.reg
        if (c[i] == 'L' || c[i] == 'R')
            && i + 2 < c.len()
            && c[i + 1] == '.'
            && (c[i + 2].is_ascii_lowercase() || c[i + 2].is_ascii_digit())
        {
            let mut j = i + 2;
            while j < c.len() && (c[j].is_ascii_lowercase() || c[j].is_ascii_digit()) {
                j += 1;
            }
            out.push(c[i..j].iter().collect());
            i = j;
            continue;
        }
        if c[i] == '0' && i + 2 < c.len() && c[i + 1] == 'x' && c[i + 2].is_ascii_hexdigit() {
            let mut j = i + 2;
            while j < c.len() && c[j].is_ascii_hexdigit() {
                j += 1;
            }
            out.push(c[i..j].iter().collect());
            i = j;
            continue;
        }
        if c[i].is_ascii_digit() {
            let mut j = i;
            while j < c.len() && c[j].is_ascii_digit() {
                j += 1;
            }
            out.push(c[i..j].iter().collect());
            i = j;
            continue;
        }
        if c[i].is_ascii_alphabetic() || c[i] == '_' {
            let mut j = i;
            while j < c.len() && (c[j].is_ascii_alphanumeric() || c[j] == '_') {
                j += 1;
            }
            out.push(c[i..j].iter().collect());
            i = j;
            continue;
        }
        if "-+*&|^~!(),".contains(c[i]) {
            out.push(c[i].to_string());
            i += 1;
            continue;
        }
        return Err(format!("cannot read the expression: {s}"));
    }
    Ok(out)
}

struct ExprParser<'a> {
    toks: Vec<String>,
    i: usize,
    names: &'a BTreeMap<String, u64>,
}

fn is_num(t: &str) -> bool {
    (t.starts_with("0x") && t.len() > 2 && t[2..].chars().all(|c| c.is_ascii_hexdigit()))
        || (!t.is_empty() && t.chars().all(|c| c.is_ascii_digit()))
}

fn num(t: &str) -> Result<u128, String> {
    if let Some(h) = t.strip_prefix("0x") {
        u128::from_str_radix(h, 16).map_err(|e| e.to_string())
    } else {
        t.parse::<u128>().map_err(|e| e.to_string())
    }
}

impl<'a> ExprParser<'a> {
    fn peek(&self) -> Option<&str> {
        self.toks.get(self.i).map(|s| s.as_str())
    }
    fn take(&mut self, t: Option<&str>) -> Result<String, String> {
        let tok = self.peek().map(String::from);
        match (&tok, t) {
            (None, _) => Err(format!("expected {}, got None", t.unwrap_or("more"))),
            (Some(k), Some(t)) if k != t => Err(format!("expected {t}, got {k}")),
            (Some(k), _) => {
                self.i += 1;
                Ok(k.clone())
            }
        }
    }
    fn parse(&mut self) -> Result<T, String> {
        let e = self.orx()?;
        if let Some(p) = self.peek() {
            return Err(format!("unexpected {p}"));
        }
        Ok(e)
    }
    fn orx(&mut self) -> Result<T, String> {
        let mut a = self.andx()?;
        while self.peek() == Some("||") {
            self.take(None)?;
            a = T::Ite(b(a), b(T::Blit(true)), b(self.andx()?));
        }
        Ok(a)
    }
    fn andx(&mut self) -> Result<T, String> {
        let mut a = self.notx()?;
        while self.peek() == Some("&&") {
            self.take(None)?;
            let r = self.notx()?;
            a = T::Ite(b(a), b(r), b(T::Blit(false)));
        }
        Ok(a)
    }
    fn notx(&mut self) -> Result<T, String> {
        if self.peek() == Some("!") {
            self.take(None)?;
            return Ok(T::Bnot(b(self.notx()?)));
        }
        self.cmp()
    }
    fn cmp(&mut self) -> Result<T, String> {
        let a = self.bor()?;
        // (operator, swapped, negated): a <=u b is !(b <u a), as inference writes it
        let entry = match self.peek() {
            Some("==") => Some(("beq", false, false)),
            Some("!=") => Some(("bne", false, false)),
            Some("<s") => Some(("blt", false, false)),
            Some(">s") => Some(("blt", true, false)),
            Some("<u") => Some(("bltu", false, false)),
            Some(">u") => Some(("bltu", true, false)),
            Some("<=s") => Some(("blt", true, true)),
            Some(">=s") => Some(("blt", false, true)),
            Some("<=u") => Some(("bltu", true, true)),
            Some(">=u") => Some(("bltu", false, true)),
            _ => None,
        };
        let Some((name, swap, neg)) = entry else {
            return Ok(a);
        };
        self.take(None)?;
        let bb = self.bor()?;
        let t = if swap {
            T::Br(name.into(), b(bb), b(a))
        } else {
            T::Br(name.into(), b(a), b(bb))
        };
        Ok(if neg { T::Bnot(b(t)) } else { t })
    }
    fn binl(
        &mut self,
        nxt: fn(&mut Self) -> Result<T, String>,
        ops: &[(&str, &str)],
    ) -> Result<T, String> {
        let mut a = nxt(self)?;
        while let Some(op) = self
            .peek()
            .and_then(|p| ops.iter().find(|(s, _)| *s == p))
            .map(|x| x.1)
        {
            self.take(None)?;
            let r = nxt(self)?;
            a = T::Rop(op.into(), b(a), b(r));
        }
        Ok(a)
    }
    fn bor(&mut self) -> Result<T, String> {
        self.binl(Self::bxor, &[("|", "or")])
    }
    fn bxor(&mut self) -> Result<T, String> {
        self.binl(Self::band, &[("^", "xor")])
    }
    fn band(&mut self) -> Result<T, String> {
        self.binl(Self::add, &[("&", "and")])
    }
    fn add(&mut self) -> Result<T, String> {
        self.binl(Self::mul, &[("+", "add"), ("-", "sub")])
    }
    fn mul(&mut self) -> Result<T, String> {
        self.binl(Self::unary, &[("*", "mul")])
    }
    fn unary(&mut self) -> Result<T, String> {
        match self.peek() {
            Some("-") => {
                self.take(None)?;
                let e = self.unary()?;
                if let T::Lit(w) = e {
                    return Ok(T::Lit(w.wrapping_neg()));
                }
                Ok(T::Rop("sub".into(), b(T::Lit(0)), b(e)))
            }
            Some("~") => {
                self.take(None)?;
                Ok(T::Rop("xor".into(), b(self.unary()?), b(T::Lit(u64::MAX))))
            }
            _ => self.atom(),
        }
    }
    fn atom(&mut self) -> Result<T, String> {
        let t = self.take(None)?;
        if t == "(" {
            let e = self.orx()?;
            self.take(Some(")"))?;
            return Ok(e);
        }
        if is_num(&t) {
            let mut v = (num(&t)? % (M64 as u128)) as u64;
            if self.peek() == Some("**") {
                self.take(None)?;
                let k = num(&self.take(None)?)?;
                v = if k > u32::MAX as u128 {
                    if v % 2 == 0 && v != 1 {
                        0
                    } else {
                        v.wrapping_pow(u32::MAX)
                    }
                } else {
                    v.wrapping_pow(k as u32)
                };
            }
            return Ok(T::Lit(v));
        }
        if (t.starts_with("L.") || t.starts_with("R.")) && t.len() > 2 {
            let r = regidx(&t[2..]).ok_or(format!("unknown register {}", &t[2..]))?;
            return Ok(T::Hv(t.starts_with('R'), r));
        }
        if t == "true" || t == "false" {
            return Ok(T::Blit(t == "true"));
        }
        if self.peek() == Some("(") {
            self.take(Some("("))?;
            let mut args = Vec::new();
            while self.peek() != Some(")") {
                args.push(self.orx()?);
                if self.peek() == Some(",") {
                    self.take(Some(","))?;
                }
            }
            self.take(Some(")"))?;
            return call(&t, args);
        }
        if t.len() > 1 && t.starts_with('M') && t[1..].chars().all(|c| c.is_ascii_digit()) {
            return Ok(T::Mvar(t[1..].parse().unwrap()));
        }
        if let Some(r) = regidx(&t) {
            return Ok(T::Var(r));
        }
        if let Some(&i) = self.names.get(&t) {
            return Ok(T::Var(i));
        }
        if t.len() > 1 && t.starts_with('v') && t[1..].chars().all(|c| c.is_ascii_digit()) {
            return Ok(T::Var(t[1..].parse().unwrap()));
        }
        Err(format!(
            "unknown name {t} (declare cut variables with `vars`)"
        ))
    }
}

fn call(f: &str, a: Vec<T>) -> Result<T, String> {
    let arg = |k: usize| a.get(k).cloned().ok_or(format!("{f}: missing argument"));
    let n = |k: usize| match a.get(k) {
        Some(T::Lit(w)) => Ok(*w),
        _ => Err(format!("{f}: constant expected")),
    };
    if ROPS.contains(&f) {
        return Ok(T::Rop(f.into(), b(arg(0)?), b(arg(1)?)));
    }
    if RWOPS.contains(&f) {
        return Ok(T::Rwop(f.into(), b(arg(0)?), b(arg(1)?)));
    }
    if UOPS.contains(&f) {
        return Ok(T::Uop(f.into(), b(arg(0)?)));
    }
    if SHOPS.contains(&f) {
        return Ok(T::Sh(f.into(), b(arg(0)?), n(1)?));
    }
    if SHWOPS.contains(&f) {
        return Ok(T::Shw(f.into(), b(arg(0)?), n(1)?));
    }
    if LDOPS.contains(&f) {
        return Ok(T::Ld(f.into(), b(arg(0)?), b(arg(1)?)));
    }
    if let Some(w) = f
        .strip_prefix("st")
        .filter(|w| !w.is_empty() && w.chars().all(|c| c.is_ascii_digit()))
    {
        return Ok(T::St(
            w.parse().unwrap(),
            b(arg(0)?),
            b(arg(1)?),
            b(arg(2)?),
        ));
    }
    match f {
        "b2w" => Ok(T::B2w(b(arg(0)?))),
        "ite" => Ok(T::Ite(b(arg(0)?), b(arg(1)?), b(arg(2)?))),
        _ => Err(format!("unknown function {f}")),
    }
}

pub fn parse_expr(s: &str, names: &BTreeMap<String, u64>) -> Result<T, String> {
    ExprParser {
        toks: expr_tokens(s)?,
        i: 0,
        names,
    }
    .parse()
}

/// A tree as a Lean `Tm` term.
pub fn lean(t: &T) -> String {
    let bl = |v: bool| if v { "true" } else { "false" };
    match t {
        T::Var(i) => format!("(.var {i})"),
        T::Hv(s, r) => format!("(.hv {} {r})", bl(*s)),
        T::Lit(w) => format!("(.lit 0x{w:x}#64)"),
        T::Blit(v) => format!("(.blit {})", bl(*v)),
        T::Mvar(j) => format!("(.mvar {j})"),
        T::Rop(o, x, y) => format!("(.rop .{o} {} {})", lean(x), lean(y)),
        T::Rwop(o, x, y) => format!("(.rwop .{o} {} {})", lean(x), lean(y)),
        T::Br(o, x, y) => format!("(.br .{o} {} {})", lean(x), lean(y)),
        T::Uop(o, x) => format!("(.uop .{o} {})", lean(x)),
        T::Sh(o, x, n) => format!("(.sh .{o} {} {n})", lean(x)),
        T::Shw(o, x, n) => format!("(.shw .{o} {} {n})", lean(x)),
        T::Ld(o, m, a) => format!("(.ld .{o} {} {})", lean(m), lean(a)),
        T::St(w, m, a, v) => format!("(.st {w} {} {} {})", lean(m), lean(a), lean(v)),
        T::B2w(c) => format!("(.b2w {})", lean(c)),
        T::Bnot(c) => format!("(.bnot {})", lean(c)),
        T::Ite(c, x, y) => format!("(.ite {} {} {})", lean(c), lean(x), lean(y)),
    }
}

// ------------------------------------------------------------------------- certificates

pub type Labels = BTreeMap<String, u64>;

/// A program point: its label when it has one, else the address.
fn point_text(pc: u64, labels: Option<&Labels>) -> String {
    let names: Vec<&String> = labels
        .map(|l| {
            l.iter()
                .filter(|(_, a)| **a == pc)
                .map(|(n, _)| n)
                .collect()
        })
        .unwrap_or_default();
    let local: Vec<&&String> = names.iter().filter(|n| n.starts_with('.')).collect();
    if let Some(n) = local.first() {
        return n.to_string();
    }
    if let Some(n) = names.first() {
        return n.to_string();
    }
    format!("{pc:#x}")
}

/// A program point written as a hex address, a label, or label+offset.
fn resolve_point(tok: &str, labels: Option<&Labels>) -> Result<u64, String> {
    if is_num(tok) {
        return Ok(num(tok)? as u64);
    }
    let (name, off) = match tok.split_once('+') {
        Some((n, o)) if is_num(o) => (n, num(o)? as u64),
        Some(_) => return Err(format!("unknown label {tok}")),
        None => (tok, 0),
    };
    match labels.and_then(|l| l.get(name)) {
        Some(a) => Ok(a + off),
        None => {
            let known: Vec<&String> = labels.map(|l| l.keys().collect()).unwrap_or_default();
            let known = if known.is_empty() {
                "none".to_string()
            } else {
                known
                    .iter()
                    .map(|s| s.as_str())
                    .collect::<Vec<_>>()
                    .join(", ")
            };
            Err(format!("unknown label {name} (labels: {known})"))
        }
    }
}

/// A Lean `Cert` term (as `Cert.toLean` prints it) as text. The table is left out.
pub fn cert_to_text(
    s: &str,
    labels_l: Option<&Labels>,
    labels_r: Option<&Labels>,
) -> Result<String, String> {
    let c = LeanParser::new(s).value()?;
    let none = BTreeMap::new();
    let mut out = vec!["# relational certificate (nocompiler equiv cert); the checker decides, the kernel re-checks".to_string()];
    if let Some(id) = c.get("entryMemR") {
        let id = id.int()?;
        if id != 0 {
            out.push(format!("entry-mem-r {id}"));
        }
    }
    if let Some(z) = c.get("entryZone") {
        let z = z.int()?;
        if z != 0 {
            out.push(format!("entry-zone {z}"));
        }
    }
    let outs: Vec<String> = c
        .get("outs")
        .map(|o| {
            o.list()
                .iter()
                .filter_map(|r| r.int().ok())
                .map(|r| regname(r as usize).to_string())
                .collect()
        })
        .unwrap_or_default();
    out.push(format!("outs {}", outs.join(" ")));
    out.push(format!(
        "zone {}",
        c.get("zone").and_then(|z| z.int().ok()).unwrap_or(0)
    ));
    let pres: Vec<T> = c
        .get("pre")
        .map(|p| p.list().iter().map(tm_of_lean).collect::<Result<_, _>>())
        .transpose()?
        .unwrap_or_default();
    for f in &pres {
        out.push(format!("pre  {}", text(f, &none, 0)));
    }
    if let Some(ls) = c.get("lemmas") {
        for h in ls.list() {
            let name = h.get("lem").ok_or("lemma without `lem`")?.name()?;
            let args = h
                .get("args")
                .map(|a| {
                    a.list()
                        .iter()
                        .map(tm_of_lean)
                        .collect::<Result<Vec<_>, _>>()
                })
                .transpose()?
                .unwrap_or_default();
            let args: Vec<String> = args.iter().map(|t| text(t, &none, 0)).collect();
            out.push(format!("use {name} {}", args.join(", ")));
        }
    }
    let cuts = c.get("cuts").map(|x| x.list().to_vec()).unwrap_or_default();
    for (k, cut) in cuts.iter().enumerate() {
        let names = BTreeMap::new();
        let ret_l = cut.get("retL").and_then(|v| v.boolean()).unwrap_or(false);
        let pcl_v = cut.get("pcL").map(|v| v.int()).transpose()?.unwrap_or(0) as u64;
        let pcr_v = cut.get("pcR").map(|v| v.int()).transpose()?.unwrap_or(0) as u64;
        let pc_l = if ret_l {
            "ret".to_string()
        } else {
            point_text(pcl_v, labels_l)
        };
        let pc_r = point_text(pcr_v, labels_r);
        out.push(String::new());
        let note = if ret_l {
            format!("    # ~ {pcr_v:#x}")
        } else {
            format!("    # {pcl_v:#x} ~ {pcr_v:#x}")
        };
        out.push(format!("cut L {pc_l} R {pc_r}{note}"));
        let kl = cut.get("kL").and_then(|v| v.int().ok()).unwrap_or(1);
        let kr = cut.get("kR").and_then(|v| v.int().ok()).unwrap_or(1);
        if (kl, kr) != (1, 1) {
            out.push(format!("  k {kl} {kr}"));
        }
        let vars: Vec<i128> = cut
            .get("vars")
            .map(|v| v.list().iter().filter_map(|x| x.int().ok()).collect())
            .unwrap_or_default();
        if !vars.is_empty() {
            out.push(format!(
                "  vars {}",
                vars.iter()
                    .map(|v| format!("v{v}"))
                    .collect::<Vec<_>>()
                    .join(" ")
            ));
        }
        let mem = cut.get("mem").and_then(|v| v.int().ok()).unwrap_or(0);
        if mem != k as i128 + 1 {
            out.push(format!("  mem {mem}"));
        }
        if let Some(LVal::Tm(name, values)) = cut.get("memRight") {
            if let ("some", [id]) = (name.as_str(), values.as_slice()) {
                out.push(format!("  mem-r {}", id.int()?));
            }
        }
        for (key, text) in [("keepMemL", "keep-mem-l"), ("keepMemR", "keep-mem-r")] {
            if cut.get(key).is_some_and(|v| v.boolean() == Some(true)) {
                out.push(format!("  {text}"));
            }
        }
        for (side, key) in [("L", "regsL"), ("R", "regsR")] {
            let regs: Vec<(u64, T)> = cut
                .get(key)
                .map(|v| {
                    v.list()
                        .iter()
                        .map(|q| Ok((q.list()[0].int()? as u64, tm_of_lean(&q.list()[1])?)))
                        .collect::<Result<Vec<_>, String>>()
                })
                .transpose()?
                .unwrap_or_default();
            let free: Vec<&str> = (1..32u64)
                .filter(|r| !regs.iter().any(|(q, _)| q == r))
                .map(|r| regname(r as usize))
                .collect();
            if !free.is_empty() {
                out.push(format!("  {side} free {}", free.join(" ")));
            }
            for (r, e) in &regs {
                if *e != T::Var(*r) {
                    out.push(format!(
                        "  {side} {} = {}",
                        regname(*r as usize),
                        text(e, &names, 0)
                    ));
                }
            }
        }
        for (side, key) in [("L", "slotsL"), ("R", "slotsR")] {
            if let Some(v) = cut.get(key) {
                for q in v.list() {
                    let q = q.list();
                    out.push(format!(
                        "  slot {side} {} {} = {}",
                        text(&tm_of_lean(&q[0])?, &names, 0),
                        q[1].int()?,
                        text(&tm_of_lean(&q[2])?, &names, 0)
                    ));
                }
            }
        }
        if let Some(fs) = cut.get("facts") {
            for f in fs.list() {
                let t = tm_of_lean(f)?;
                if !pres.contains(&t) {
                    // the entry facts hold at every cut (added back on reading)
                    out.push(format!("  fact {}", text(&t, &names, 0)));
                }
            }
        }
        for (side, key) in [("L", "uniL"), ("R", "uniR")] {
            if let Some(fs) = cut.get(key) {
                for f in fs.list() {
                    out.push(format!("  uni {side} {}", text(&tm_of_lean(f)?, &names, 0)));
                }
            }
        }
        let mut flags: Vec<String> = ["baseR", "baseC"]
            .iter()
            .filter(|f| cut.get(f).and_then(|v| v.boolean()) == Some(true))
            .map(|f| f.to_string())
            .collect();
        flags.extend(
            ["stepL", "stepR"]
                .iter()
                .filter(|f| cut.get(f).and_then(|v| v.boolean()) == Some(false))
                .map(|f| format!("no{f}")),
        );
        if !flags.is_empty() {
            out.push(format!("  flags {}", flags.join(" ")));
        }
        if let Some(cs) = cut.get("carry") {
            for q in cs.list() {
                let q = q.list();
                out.push(format!(
                    "  carry v{} = {}",
                    q[0].int()?,
                    text(&tm_of_lean(&q[1])?, &names, 0)
                ));
            }
        }
    }
    Ok(out.join("\n") + "\n")
}

#[derive(Default)]
struct Cut {
    pc_l: u64,
    ret_l: bool,
    pc_r: u64,
    kl: u64,
    kr: u64,
    vars: Vec<u64>,
    mem: u64,
    mem_right: Option<u64>,
    keep_mem_l: bool,
    keep_mem_r: bool,
    regs: [Vec<(u64, T)>; 2],
    free: [Vec<u64>; 2],
    slots: [Vec<(T, u64, T)>; 2],
    facts: Vec<T>,
    uni: [Vec<T>; 2],
    base_r: bool,
    base_c: bool,
    step_l: bool,
    step_r: bool,
    carry: Vec<(u64, T)>,
}

fn side_ix(h: &str) -> usize {
    usize::from(h == "R")
}

/// The entry facts of `sep A, LA, B, LB`: `[A, A+LA)` and `[B, B+LB)` neither wrap nor overlap.
/// Both no-wrap conditions are needed (the checker's disjointness query, `disjP` in
/// `Rel/Certificate.lean`, asks that the accessed range's last byte does not wrap either). They
/// are separate facts, so that the only disjunction is the order of the two ranges: the query
/// splits on a path's disjunctions up to a small depth.
/// The comma-separated parts of `rest`, commas inside parentheses kept.
fn top_commas(rest: &str) -> Vec<&str> {
    let mut parts = Vec::new();
    let (mut depth, mut start) = (0i32, 0usize);
    for (i, ch) in rest.char_indices() {
        match ch {
            '(' => depth += 1,
            ')' => depth -= 1,
            ',' if depth == 0 => {
                parts.push(rest[start..i].trim());
                start = i + 1;
            }
            _ => {}
        }
    }
    parts.push(rest[start..].trim());
    parts
}

fn sep_facts(rest: &str) -> Result<[String; 3], String> {
    let parts = top_commas(rest);
    let [a, la, b, lb] = parts[..] else {
        return Err("sep A, LA, B, LB".into());
    };
    if parts.iter().any(|p| p.is_empty()) {
        return Err("sep A, LA, B, LB".into());
    }
    let (ae, be) = (format!("({a}) + ({la})"), format!("({b}) + ({lb})"));
    Ok([
        format!("({a}) <=u {ae}"),
        format!("({b}) <=u {be}"),
        format!("{ae} <=u ({b}) || {be} <=u ({a})"),
    ])
}

/// The nonlinear lemmas a `use` line may name (`NLemma`, `lean/NoCompiler/Rel/Symbolic/Lemma.lean`):
/// the name, the number of terms, and the positions of the two constant bounds whose product
/// must be below 2^64 (the lemma's no-overflow condition; Lean's `NLemma.bounds`).
const LEMMAS: [(&str, usize, usize, usize, &str); 3] = [
    (
        "mulLe",
        6,
        4,
        5,
        "a, b, c, d, B, D: a <= b, c <= d, b <= B, d <= D => a*c <= b*d",
    ),
    (
        "rowMajor",
        6,
        4,
        5,
        "a, b, c, d, B, D: a < b, c < d, b <= B, d <= D => a*d + c < b*d (no wrap)",
    ),
    (
        "mulBound",
        4,
        2,
        3,
        "a, b, A, B: a <= A, b <= B => a*b <= A*B",
    ),
];

/// A hint: `use NAME t1, t2, …` (a lemma of `LEMMAS` and its terms).
fn use_hint(rest: &str, names: &BTreeMap<String, u64>) -> Result<(String, Vec<T>), String> {
    let usage = || {
        let ls: Vec<String> = LEMMAS
            .iter()
            .map(|l| format!("use {} {}", l.0, l.4))
            .collect();
        ls.join("; ")
    };
    let (name, args) = rest
        .trim()
        .split_once(char::is_whitespace)
        .ok_or_else(usage)?;
    let &(_, n, i, j, _) = LEMMAS
        .iter()
        .find(|l| l.0 == name)
        .ok_or_else(|| format!("unknown lemma {name} ({})", usage()))?;
    let ts = top_commas(args)
        .iter()
        .map(|a| parse_expr(a, names))
        .collect::<Result<Vec<T>, _>>()?;
    if ts.len() != n {
        return Err(format!("{name} takes {n} terms ({})", usage()));
    }
    match (&ts[i], &ts[j]) {
        (T::Lit(x), T::Lit(y)) if (*x as u128) * (*y as u128) < 1u128 << 64 => {}
        _ => {
            return Err(format!(
                "{name}: the bounds (terms {} and {}) must be constants whose product is below 2^64",
                i + 1,
                j + 1
            ));
        }
    }
    Ok((name.to_string(), ts))
}

/// Text as a Lean `Cert` term. `outs`/`zone` are the defaults when the text has none.
pub fn text_to_cert(
    src: &str,
    outs: Option<Vec<u64>>,
    zone: Option<u64>,
    labels_l: Option<&Labels>,
    labels_r: Option<&Labels>,
) -> Result<String, String> {
    let mut c_outs = outs;
    let mut c_zone = zone;
    let mut entry_mem_r = 0u64;
    let mut entry_zone = 0u64;
    let mut pre: Vec<T> = Vec::new();
    let mut lemmas: Vec<(String, Vec<T>)> = Vec::new();
    let mut cuts: Vec<Cut> = Vec::new();
    let mut names: BTreeMap<String, u64> = BTreeMap::new();
    let mut nxt = 200u64;
    for (ln, raw) in src.lines().enumerate() {
        let line = raw.split('#').next().unwrap_or("").trim_end();
        if line.trim().is_empty() {
            continue;
        }
        let res: Result<(), String> = (|| {
            let w: Vec<&str> = line.split_whitespace().collect();
            let head = w[0];
            let rest = line.trim()[head.len()..].trim();
            let expr = |s: &str, names: &BTreeMap<String, u64>| parse_expr(s, names);
            match head {
                "outs" => {
                    c_outs = Some(
                        w[1..]
                            .iter()
                            .map(|r| regidx(r).ok_or(format!("unknown register {r}")))
                            .collect::<Result<_, _>>()?,
                    );
                    return Ok(());
                }
                "zone" => {
                    c_zone = Some(num(w.get(1).ok_or("zone N")?)? as u64);
                    return Ok(());
                }
                "entry-mem-r" => {
                    entry_mem_r = rest.parse().map_err(|e| format!("{e}"))?;
                    return Ok(());
                }
                "entry-zone" => {
                    entry_zone = rest.parse().map_err(|e| format!("{e}"))?;
                    return Ok(());
                }
                "pre" => {
                    pre.push(expr(rest, &names)?);
                    return Ok(());
                }
                "sep" => {
                    for f in sep_facts(rest)? {
                        pre.push(expr(&f, &names)?);
                    }
                    return Ok(());
                }
                "use" => {
                    // a lemma hint: global (sound wherever its premises are proved), with the
                    // names of the cut it is written in
                    lemmas.push(use_hint(rest, &names)?);
                    return Ok(());
                }
                "cut" => {
                    let p: Vec<&str> = rest.split_whitespace().collect();
                    if p.len() != 4 || p[0] != "L" || p[2] != "R" {
                        return Err("cut L <pc|ret> R <pc>".into());
                    }
                    names.clear();
                    let ret_l = p[1] == "ret";
                    cuts.push(Cut {
                        pc_l: if ret_l {
                            0
                        } else {
                            resolve_point(p[1], labels_l)?
                        },
                        ret_l,
                        pc_r: resolve_point(p[3], labels_r)?,
                        kl: 1,
                        kr: 1,
                        mem: cuts.len() as u64 + 1,
                        step_l: true,
                        step_r: true,
                        ..Default::default()
                    });
                    return Ok(());
                }
                _ => {}
            }
            let cut = cuts.last_mut().ok_or(format!("`{head}` outside a cut"))?;
            match head {
                "k" => {
                    cut.kl = w[1].parse().map_err(|e| format!("{e}"))?;
                    cut.kr = w[2].parse().map_err(|e| format!("{e}"))?;
                }
                "vars" => {
                    for v in &w[1..] {
                        if regidx(v).is_some() {
                            return Err(format!("{v} is a register name"));
                        }
                        let i = match v.strip_prefix('v').and_then(|d| d.parse::<u64>().ok()) {
                            Some(i) if i >= 32 && v[1..].chars().all(|c| c.is_ascii_digit()) => i,
                            _ => {
                                nxt += 1;
                                nxt - 1
                            }
                        };
                        if i < 32 {
                            return Err("cut variables are at least 32".into());
                        }
                        names.insert(v.to_string(), i);
                        cut.vars.push(i);
                    }
                }
                "mem" => cut.mem = rest.parse().map_err(|e| format!("{e}"))?,
                "mem-r" => cut.mem_right = Some(rest.parse().map_err(|e| format!("{e}"))?),
                "keep-mem-l" if rest.is_empty() => cut.keep_mem_l = true,
                "keep-mem-r" if rest.is_empty() => cut.keep_mem_r = true,
                "L" | "R" if w.get(1) == Some(&"keep") => {}
                "L" | "R" if w.get(1) == Some(&"free") => {
                    for r in &w[2..] {
                        cut.free[side_ix(head)]
                            .push(regidx(r).ok_or(format!("unknown register {r}"))?);
                    }
                }
                "L" | "R" => {
                    let (r, e) = rest.split_once('=').ok_or("REG = EXPR")?;
                    let r = regidx(r.trim()).ok_or(format!("unknown register {}", r.trim()))?;
                    cut.regs[side_ix(head)].push((r, expr(e, &names)?));
                }
                "slot" => {
                    // slot L|R <address> <width> = <value>
                    let side = rest.chars().next().ok_or("slot L|R …")?;
                    if side != 'L' && side != 'R' {
                        return Err("slot L|R <address> <width> = <value>".into());
                    }
                    let body = rest[1..].trim_start();
                    let (lhs, val) = body
                        .split_once('=')
                        .ok_or("slot L|R <address> <width> = <value>")?;
                    let lhs = lhs.trim_end();
                    let (addr, width) = lhs
                        .rsplit_once(char::is_whitespace)
                        .ok_or("slot L|R <address> <width> = <value>")?;
                    let width: u64 = width
                        .parse()
                        .map_err(|_| "slot L|R <address> <width> = <value>".to_string())?;
                    cut.slots[side_ix(&side.to_string())].push((
                        expr(addr.trim(), &names)?,
                        width,
                        expr(val.trim(), &names)?,
                    ));
                }
                "fact" => cut.facts.push(expr(rest, &names)?),
                "uni" => {
                    let s = w.get(1).ok_or("uni L|R …")?;
                    cut.uni[side_ix(s)].push(expr(rest[1..].trim(), &names)?);
                }
                "flags" => {
                    for f in &w[1..] {
                        match *f {
                            "baseR" => cut.base_r = true,
                            "baseC" => cut.base_c = true,
                            "nostepL" => cut.step_l = false,
                            "nostepR" => cut.step_r = false,
                            "retL" => cut.ret_l = true,
                            _ => return Err(format!("unknown flag {f}")),
                        }
                    }
                }
                "carry" => {
                    let (v, e) = rest.split_once('=').ok_or("carry v = EXPR")?;
                    let v = v.trim();
                    let i = match names.get(v) {
                        Some(i) => *i,
                        None => v[1..].parse().map_err(|e| format!("{e}"))?,
                    };
                    cut.carry.push((i, expr(e, &names)?));
                }
                _ => return Err(format!("unknown line `{head}`")),
            }
            Ok(())
        })();
        if let Err(e) = res {
            return Err(format!("line {}: {e}: {}", ln + 1, raw.trim()));
        }
    }
    for cut in &mut cuts {
        // registers not mentioned keep their entry values (proved on arrival), unless `free`
        for s in 0..2 {
            let have: Vec<u64> = cut.regs[s].iter().map(|x| x.0).collect();
            for r in 1..32 {
                if !have.contains(&r) && !cut.free[s].contains(&r) {
                    cut.regs[s].push((r, T::Var(r)));
                }
            }
        }
        // the entry facts hold at every cut (they speak of the entry values only)
        let mut fs = pre.clone();
        fs.extend(cut.facts.iter().filter(|f| !pre.contains(f)).cloned());
        cut.facts = fs;
    }
    let lst = |xs: Vec<String>| format!("[{}]", xs.join(", "));
    let bl = |v: bool| if v { "true" } else { "false" };
    let cut_lean = |c: &Cut| {
        let regs = |s: usize| {
            lst(c.regs[s]
                .iter()
                .map(|(r, e)| format!("(({r} : Reg), ({} : Tm))", lean(e)))
                .collect())
        };
        let slots = |s: usize| {
            lst(c.slots[s]
                .iter()
                .map(|(a, w, v)| format!("(({} : Tm), {w}, ({} : Tm))", lean(a), lean(v)))
                .collect())
        };
        format!(
            "{{ pcL := 0x{:x}#64, pcR := 0x{:x}#64, kL := {}, kR := {}, vars := {}, mem := {}, {}{}{}regsL := {}, regsR := {}, \
             facts := {}, slotsL := {}, slotsR := {}, baseR := {}, baseC := {}, retL := {}, stepL := {}, stepR := {}, \
             carry := {}, uniL := {}, uniR := {} }}",
            c.pc_l,
            c.pc_r,
            c.kl,
            c.kr,
            lst(c.vars.iter().map(|v| v.to_string()).collect()),
            c.mem,
            c.mem_right
                .map(|id| format!("memRight := (.some {id}), "))
                .unwrap_or_default(),
            if c.keep_mem_l {
                "keepMemL := true, "
            } else {
                ""
            },
            if c.keep_mem_r {
                "keepMemR := true, "
            } else {
                ""
            },
            regs(0),
            regs(1),
            lst(c
                .facts
                .iter()
                .map(|t| format!("({} : Tm)", lean(t)))
                .collect()),
            slots(0),
            slots(1),
            bl(c.base_r),
            bl(c.base_c),
            bl(c.ret_l),
            bl(c.step_l),
            bl(c.step_r),
            lst(c
                .carry
                .iter()
                .map(|(v, e)| format!("({v}, {})", lean(e)))
                .collect()),
            lst(c.uni[0].iter().map(lean).collect()),
            lst(c.uni[1].iter().map(lean).collect()),
        )
    };
    let outs = c_outs.unwrap_or(vec![10]);
    let zone = c_zone.unwrap_or(0);
    let entry = if entry_mem_r == 0 {
        String::new()
    } else {
        format!("entryMemR := {entry_mem_r}, ")
    };
    let entry = if entry_zone == 0 {
        entry
    } else {
        format!("{entry}entryZone := {entry_zone}, ")
    };
    let entry = if lemmas.is_empty() {
        entry
    } else {
        let hs: Vec<String> = lemmas
            .iter()
            .map(|(n, ts)| {
                format!(
                    "{{ lem := .{n}, args := {} }}",
                    lst(ts.iter().map(|t| format!("({} : Tm)", lean(t))).collect())
                )
            })
            .collect();
        format!("{entry}lemmas := {}, ", lst(hs))
    };
    Ok(format!(
        "{{ outs := {}, zone := {zone}, {entry}pre := {}, cuts := {} }}",
        lst(outs.iter().map(|o| o.to_string()).collect()),
        lst(pre.iter().map(|t| format!("({} : Tm)", lean(t))).collect()),
        lst(cuts.iter().map(cut_lean).collect())
    ))
}

/// A rejection reason with its Lean terms written as text.
pub fn explain_text(line: &str) -> String {
    let none = BTreeMap::new();
    let c: Vec<char> = line.chars().collect();
    let mut out = String::new();
    let mut i = 0;
    while i < c.len() {
        let j = (i..c.len().saturating_sub(1)).find(|&j| c[j] == '(' && c[j + 1] == '.');
        let Some(j) = j else {
            out.extend(&c[i..]);
            break;
        };
        out.extend(&c[i..j]);
        let mut d = 0i32;
        let mut k = j;
        while k < c.len() {
            d += match c[k] {
                '(' => 1,
                ')' => -1,
                _ => 0,
            };
            if d == 0 {
                break;
            }
            k += 1;
        }
        let end = (k + 1).min(c.len());
        let piece: String = c[j..end].iter().collect();
        match LeanParser::new(&piece).value().and_then(|v| tm_of_lean(&v)) {
            Ok(t) => out.push_str(&text(&t, &none, 0)),
            Err(_) => out.push_str(&piece), // a truncated term: leave it as it is
        }
        i = k + 1;
    }
    out
}

/// `nocompiler-rel cert to-text|to-lean FILE [--labels L.json R.json]`
#[derive(Clone, clap::ValueEnum)]
enum CertMode {
    ToText,
    ToLean,
    Explain,
}

#[derive(clap::Args)]
pub struct CertArgs {
    mode: CertMode,
    file: String,
    #[arg(long)]
    labels_left: Option<String>,
    #[arg(long)]
    labels_right: Option<String>,
}

impl CertArgs {
    pub fn run(self) -> std::process::ExitCode {
        use std::process::ExitCode;

        let read_labels = |path: Option<&str>| -> Result<Option<Labels>, String> {
            path.map(|p| {
                let bytes = std::fs::read(p).map_err(|e| format!("{p}: {e}"))?;
                serde_json::from_slice(&bytes).map_err(|e| format!("{p}: {e}"))
            })
            .transpose()
        };
        let result = || {
            let src =
                std::fs::read_to_string(&self.file).map_err(|e| format!("{}: {e}", self.file))?;
            let left = read_labels(self.labels_left.as_deref())?;
            let right = read_labels(self.labels_right.as_deref())?;
            match self.mode {
                CertMode::ToText => cert_to_text(&src, left.as_ref(), right.as_ref()),
                CertMode::ToLean => {
                    text_to_cert(&src, None, None, left.as_ref(), right.as_ref()).map(|s| s + "\n")
                }
                CertMode::Explain => {
                    Ok(src.lines().map(explain_text).collect::<Vec<_>>().join("\n") + "\n")
                }
            }
        };
        match result() {
            Ok(text) => {
                print!("{text}");
                ExitCode::SUCCESS
            }
            Err(e) => {
                eprintln!("{e}");
                ExitCode::from(3)
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn expressions_round_trip() {
        let names = BTreeMap::new();
        for s in [
            "a0 + 8 * a1 - 8 * v200",
            "v200 <=u a1",
            "8 * a1 == 0 || a0 <=u a0 + 8 * a1 - 1",
            "a0 & 7 == 0",
            "a1 <u 2**62",
        ] {
            let t = parse_expr(s, &names).unwrap();
            let back = text(&tidy(t.clone()), &BTreeMap::new(), 0);
            assert_eq!(parse_expr(&back, &names).unwrap(), t, "{s} -> {back}");
        }
        assert_eq!(parse_expr("-1", &names).unwrap(), T::Lit(u64::MAX));
        assert_eq!(parse_expr("2**64", &names).unwrap(), T::Lit(0));
        assert!(parse_expr("a0 $ a1", &names).is_err());
        assert!(parse_expr("foo + 1", &names).is_err());
    }

    #[test]
    fn sep_is_an_entry_fact() {
        let names = BTreeMap::new();
        let with = text_to_cert("sep a0, 8*a2, a1, 64\n", None, None, None, None).unwrap();
        let by_hand = text_to_cert(
            "pre a0 <=u a0 + 8*a2\npre a1 <=u a1 + 64\npre a0 + 8*a2 <=u a1 || a1 + 64 <=u a0\n",
            None,
            None,
            None,
            None,
        )
        .unwrap();
        assert_eq!(with, by_hand);
        // with a cut: the fact is the cut's too (proved on arrival, assumed after)
        let cut = text_to_cert(
            "sep a0, 8, a1, 8\ncut L 0x1000 R 0x2000\n",
            None,
            None,
            None,
            None,
        )
        .unwrap();
        for f in sep_facts("a0, 8, a1, 8").unwrap() {
            let fact = lean(&parse_expr(&f, &names).unwrap());
            assert_eq!(cut.matches(&fact).count(), 2, "{cut}");
        }
        for bad in [
            "sep a0, 8, a1",
            "sep a0, 8, a1, 8, 9",
            "sep a0, , a1, 8",
            "sep a0 8 a1 8",
        ] {
            assert!(text_to_cert(bad, None, None, None, None).is_err(), "{bad}");
        }
        // commas inside calls are not separators
        assert!(text_to_cert("sep max(a0, a1), 8, a2, 8\n", None, None, None, None).is_ok());
    }

    #[test]
    fn use_is_a_lemma_hint() {
        // a row-major index bound, written in a cut with its variable names
        let src =
            "cut L 0x1000 R 0x2000\n  vars p oc\n  use rowMajor p, a2, oc, a3, 2**16, 2**16\n";
        let c = text_to_cert(src, None, None, None, None).unwrap();
        assert!(
            c.contains("lemmas := [{ lem := .rowMajor, args := ["),
            "{c}"
        );
        // printed back as a `use` line, and the same certificate again
        let back = cert_to_text(&c, None, None).unwrap();
        assert!(back.contains("use rowMajor "), "{back}");
        assert_eq!(text_to_cert(&back, None, None, None, None).unwrap(), c);
        assert!(text_to_cert("use mulBound a0, a1, 256, 256\n", None, None, None, None).is_ok());
        assert!(text_to_cert("use mulLe a0, a1, a2, a3, 8, 8\n", None, None, None, None).is_ok());
        for bad in [
            // unknown lemma, wrong number of terms
            "use rowMajr a0, a1, a2, a3, 8, 8",
            "use rowMajor a0, a1, a2, a3, 8",
            "use mulBound a0, a1, 256",
            // bounds not constants, or their product overflows
            "use rowMajor a0, a1, a2, a3, a4, 8",
            "use mulBound a0, a1, 2**32, 2**32",
            "use rowMajor",
        ] {
            assert!(text_to_cert(bad, None, None, None, None).is_err(), "{bad}");
        }
    }

    #[test]
    fn separate_cut_memory_round_trips() {
        let input = "entry-mem-r 7\ncut L 0x1000 R 0x2000\n  mem 4\n  mem-r 5\n  keep-mem-l\n  keep-mem-r\n";
        let encoded = text_to_cert(input, None, None, None, None).unwrap();
        assert!(encoded.contains("entryMemR := 7"));
        assert!(encoded.contains("memRight := (.some 5)"));
        let decoded = cert_to_text(&encoded, None, None).unwrap();
        assert!(decoded.contains("  mem 4\n  mem-r 5\n  keep-mem-l\n  keep-mem-r\n"));
        assert_eq!(
            text_to_cert(&decoded, None, None, None, None).unwrap(),
            encoded
        );
    }

    #[test]
    fn literals() {
        assert_eq!(lit_text(5), "5");
        assert_eq!(lit_text(1 << 20), "2**20");
        assert_eq!(lit_text(0x12345), "0x12345");
        assert_eq!(lit_text(u64::MAX), "-1");
    }

    #[test]
    fn lean_terms() {
        let v = LeanParser::new("(.rop NoCompiler.ROp.add (.var 10) (.lit 0x8#64))")
            .value()
            .unwrap();
        assert_eq!(
            text(&tm_of_lean(&v).unwrap(), &BTreeMap::new(), 0),
            "a0 + 8"
        );
        assert_eq!(
            explain_text("bad (.br .bltu (.var 11) (.lit 0x4#64)) here"),
            "bad a1 <u 4 here"
        );
    }
}
