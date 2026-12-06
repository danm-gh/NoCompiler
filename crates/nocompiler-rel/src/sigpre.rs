//! The precondition of a straight-line check, read off a `#:` typed signature (the one the
//! memory-safety checker reads, docs/reference/syntax.md) instead of command-line flags:
//!
//! * **regions**: each byte capability `p ↦ bytes[n]` whose base is an `in` register's
//!   `int(p)` (plus a constant) is a region of that register; a writable one misses every
//!   other capability, and no capability meets the stack (the signature's meaning,
//!   `Separated`);
//! * **input ranges**: a field `{k: int(f)}` with `0 ≤ f` and `f < N` (or `f ≤ M`) among the
//!   entry `where` facts makes the 8-byte word at `register + offset + k` at most `N − 1`.
//!
//! Example (five 51-bit limbs with headroom, the Fiat-Crypto loose bound):
//!
//! ```text
//! #: fn mul25519 [o, a, b, x0, x1, x2, x3, x4, y0, y1, y2, y3, y4]
//! #:   in     a0: int(o), a1: int(a), a2: int(b)
//! #:   borrow o ↦ bytes[40] rw
//! #:   borrow a ↦ bytes[40] ro {0: int(x0), 8: int(x1), 16: int(x2), 24: int(x3), 32: int(x4)}
//! #:   borrow b ↦ bytes[40] ro {0: int(y0), 8: int(y1), 16: int(y2), 24: int(y3), 32: int(y4)}
//! #:   where  0 ≤ x0 < 0x1a666666666664, …
//! ```
//!
//! Nothing here is trusted: the Rust checker is not, and the Lean side states the regions and
//! ranges it assumes in its theorem.

use nocompiler_typed::formula::Formula;
use nocompiler_typed::lin::{Lin, Var};
use nocompiler_typed::sig::{CapKind, Sig};
use nocompiler_typed::syntax::Mode;
use std::collections::HashMap;

#[derive(Clone, Debug, Default)]
pub struct SigPre {
    /// Byte capabilities: entry register, offset from it, length, writable.
    pub regions: Vec<(u8, u64, u64, bool)>,
    /// Inclusive upper bounds of the 8-byte input words at `register + offset`.
    pub bounds: HashMap<(u8, u64), u128>,
}

impl SigPre {
    /// The regions a byte range `[off, off + w)` from register `r` lies in.
    fn region_of(&self, r: u8, off: u64, w: u64) -> Option<&(u8, u64, u64, bool)> {
        self.regions.iter().find(|&&(rr, o, n, _)| {
            rr == r
                && off >= o
                && off
                    .checked_add(w)
                    .zip(o.checked_add(n))
                    .is_some_and(|(access, region)| access <= region)
        })
    }
    /// Do the `wa` bytes at register `ra` + `oa` and the `wb` bytes at `rb` + `ob` miss each
    /// other, by the signature? (Both inside capabilities of distinct registers, one of them
    /// writable; or one on the stack, `sp` below its entry value, the other in a capability.)
    pub fn disjoint(&self, ra: u8, oa: u64, wa: u64, rb: u8, ob: u64, wb: u64) -> bool {
        if ra == rb {
            return false;
        }
        let below_sp = |o: u64, w: u64| {
            (o as i64) < 0 && (o as i64).checked_add(w as i64).is_some_and(|e| e <= 0)
        };
        match (ra, rb) {
            (2, _) => below_sp(oa, wa) && self.region_of(rb, ob, wb).is_some(),
            (_, 2) => below_sp(ob, wb) && self.region_of(ra, oa, wa).is_some(),
            _ => match (self.region_of(ra, oa, wa), self.region_of(rb, ob, wb)) {
                (Some(x), Some(y)) => x.3 || y.3,
                _ => false,
            },
        }
    }
    /// The bound of the 8-byte input word at register `r` + `off`, if the signature gives one.
    pub fn bound(&self, r: u8, off: u64) -> Option<u128> {
        self.bounds.get(&(r, off)).copied()
    }
}

/// `x` when the expression is `x + c` (coefficient 1).
fn var_plus(e: &Lin) -> Option<(Var, i128)> {
    match e.terms.iter().collect::<Vec<_>>().as_slice() {
        [(v, 1)] => Some((**v, e.konst)),
        _ => None,
    }
}

fn flatten(f: &Formula, out: &mut Vec<Formula>) {
    match f {
        Formula::And(fs) => fs.iter().for_each(|g| flatten(g, out)),
        g => out.push(g.clone()),
    }
}

/// Lower and upper bounds of each variable that the facts state directly (`v + c ≥ 0`,
/// `−v + c ≥ 0`).
fn var_bounds(pre: &[Formula]) -> (HashMap<Var, i128>, HashMap<Var, i128>) {
    let mut facts = Vec::new();
    for f in pre {
        flatten(f, &mut facts);
    }
    let (mut lo, mut hi): (HashMap<Var, i128>, HashMap<Var, i128>) = Default::default();
    for f in &facts {
        if let Formula::Ge(e) = f {
            if let [(v, k)] = e.terms.iter().collect::<Vec<_>>().as_slice() {
                match **k {
                    1 => {
                        let b = -e.konst; // v ≥ −c
                        let x = lo.entry(**v).or_insert(b);
                        *x = (*x).max(b);
                    }
                    -1 => {
                        let b = e.konst; // v ≤ c
                        let x = hi.entry(**v).or_insert(b);
                        *x = (*x).min(b);
                    }
                    _ => {}
                }
            }
        }
    }
    (lo, hi)
}

/// The precondition from a resolved signature.
pub fn of_sig(s: &Sig) -> SigPre {
    let mut out = SigPre::default();
    // the variable each `in` register holds exactly
    let mut reg_of: HashMap<Var, u8> = HashMap::new();
    for (r, e) in &s.ins {
        if let Some((v, 0)) = var_plus(e) {
            reg_of.entry(v).or_insert(r.0);
        }
    }
    let (lo, hi) = var_bounds(&s.pre);
    for c in s.borrow.iter().chain(&s.take) {
        if c.guard != Formula::True {
            continue;
        }
        let CapKind::Bytes {
            base,
            len,
            mode,
            fields,
            ..
        } = &c.kind
        else {
            continue;
        };
        let (Some((p, off)), true) = (var_plus(base), len.terms.is_empty()) else {
            continue;
        };
        let Some(&r) = reg_of.get(&p) else { continue };
        if off < 0 || len.konst <= 0 {
            continue;
        }
        let (off, n) = (off as u64, len.konst as u64);
        out.regions.push((r, off, n, *mode == Mode::Rw));
        for (k, e) in fields {
            let Some((f, c)) = var_plus(e) else { continue };
            // the word is f + c modulo 2^64: exactly f + c when 0 ≤ f + c ≤ hi + c < 2^64
            if let (Some(&l), Some(&h)) = (lo.get(&f), hi.get(&f)) {
                if l + c >= 0 && h + c < (1i128 << 64) && *k >= 0 {
                    out.bounds.insert((r, off + *k as u64), (h + c) as u128);
                }
            }
        }
    }
    out
}

/// Read the signature of function `name` (or of the only/first one) from an assembly file.
pub fn from_asm(src: &str, name: Option<&str>) -> Result<SigPre, String> {
    let prog = nocompiler_typed::asm::parse(src).map_err(|e| format!("{e:?}"))?;
    let (ss, line) = match name {
        Some(n) => prog
            .sigs
            .iter()
            .find(|(s, _)| s.name == n)
            .ok_or(format!("no signature for {n}"))?,
        None => prog.sigs.first().ok_or("no signature")?,
    };
    let mut names = nocompiler_typed::lin::Names::default();
    let s = nocompiler_typed::sig::resolve(ss, *line, &mut names)?;
    Ok(of_sig(&s))
}
