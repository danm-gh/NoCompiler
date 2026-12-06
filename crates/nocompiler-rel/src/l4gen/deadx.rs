//! The dead map with exceptions (`Rel/ReplaceMixedDeadX`, `deadOkX`): as `dead_map`, but where
//! the walk from the return sites meets a dynamic jump with dead registers left it records the
//! pc as an exception instead of giving up, and continues at the jump's targets:
//! - `ret` (`jalr zero, 0(ra)`) of a function: the return sites of every call to that function
//!   (its `jal ra` and `auipc ra; jalr ra` call sites, plus 4);
//! - the `jalr ra` of an `auipc ra; jalr ra` call: the pair's target.
//!
//! Where an exception lands is the input contract H-deadjump (`DeadJumpHyp`): each reached step
//! from it lands at a pc the map lists with no more dead registers. The returns of the called
//! functions land at their call sites when the program follows the calling convention.

use std::collections::{BTreeMap, BTreeSet};

use nocompiler_rv::isa::{Instr, Reg, decode};

use super::{Text, rd, upper};

/// A dead map (pc, the registers that may differ) and the exception pcs.
pub(super) type DeadMapX = (Vec<(u64, Vec<u8>)>, Vec<u64>);

/// The function symbols of the ELF's `.symtab`: start and size.
pub(super) fn functions(b: &[u8]) -> Vec<(u64, u64)> {
    let mut out = Vec::new();
    let Ok(shoff) = rd(b, 40, 8) else { return out };
    let Ok(shnum) = rd(b, 60, 2) else { return out };
    for i in 0..shnum {
        let s = (shoff + 64 * i) as usize;
        if rd(b, s + 4, 4).ok() != Some(2) {
            continue;
        }
        let (Ok(off), Ok(size)) = (rd(b, s + 24, 8), rd(b, s + 32, 8)) else {
            continue;
        };
        for k in 0..size / 24 {
            let e = (off + 24 * k) as usize;
            if b.get(e + 4).is_some_and(|t| t & 0xf == 2)
                && let (Ok(v), Ok(n)) = (rd(b, e + 8, 8), rd(b, e + 16, 8))
                && n > 0
            {
                out.push((v, n));
            }
        }
    }
    out.sort_unstable();
    out
}

/// The return sites of the calls to `f` in `[a, b)`: each `jal ra, f` and each
/// `auipc ra; jalr ra` pair targeting `f`, plus 4.
fn returns_to(text: &Text, a: u64, b: u64, f: u64) -> BTreeSet<u64> {
    let mut out = BTreeSet::new();
    for pc in (a..b).step_by(2) {
        let Some(w1) = text.get(pc, 4).filter(|w| w & 3 == 3) else {
            continue;
        };
        match decode(w1) {
            Some(Instr::Jal(Reg(1), o)) if pc.wrapping_add(o.signed() as u64) == f => {
                out.insert(pc + 4);
            }
            Some(Instr::Auipc(Reg(1), i)) => {
                if let Some(w2) = text.get(pc + 4, 4).filter(|w| w & 3 == 3)
                    && let Some(Instr::Jalr(Reg(1), Reg(1), o)) = decode(w2)
                    && pc
                        .wrapping_add(upper(i.value) as u64)
                        .wrapping_add(o.signed() as u64)
                        & !1
                        == f
                {
                    out.insert(pc + 8);
                }
            }
            _ => {}
        }
    }
    out
}

/// The dead map with exceptions: `(K, Xs)`, or `None` when an instruction reads a dead register,
/// a dynamic jump that is neither a `ret` of a known function nor the `jalr ra` of an `auipc ra`
/// pair is met with dead registers left, a compressed or undecoded instruction is met with dead
/// registers left, or the walk enters the region `[lo, hi)`.
pub(super) fn dead_map_x(
    text: &Text,
    funcs: &[(u64, u64)],
    rets: &[u64],
    k0: &BTreeSet<u8>,
    lo: u64,
    hi: u64,
) -> Option<DeadMapX> {
    let (a, b) = (text.base, text.base + text.size);
    let mut map: BTreeMap<u64, BTreeSet<u8>> = BTreeMap::new();
    let mut xs: BTreeSet<u64> = BTreeSet::new();
    let mut work: Vec<u64> = Vec::new();
    let join =
        |map: &mut BTreeMap<u64, BTreeSet<u8>>, work: &mut Vec<u64>, q: u64, k: &BTreeSet<u8>| {
            let e = map.entry(q).or_default();
            if !k.is_subset(e) {
                e.extend(k.iter().copied());
                work.push(q);
            }
        };
    for &q in rets {
        join(&mut map, &mut work, q, k0);
    }
    let mut fuel = 100_000;
    while let Some(pc) = work.pop() {
        fuel -= 1;
        if fuel == 0 || (lo <= pc && pc < hi) {
            return None;
        }
        let k = map[&pc].clone();
        let w = match text.fetch(pc) {
            None => continue,
            Some((4, w)) => w,
            Some(_) => return None,
        };
        let i = decode(w)?;
        if let Instr::Ecall = i {
            join(&mut map, &mut work, pc + 4, &k);
            continue;
        }
        if i.srcs().iter().any(|r| k.contains(&r.0)) {
            return None;
        }
        let mut k2 = k.clone();
        if let Some(rd) = i.dest() {
            k2.remove(&rd.0);
        }
        if k2.is_empty() {
            continue;
        }
        let succs: Vec<u64> = match i {
            Instr::Jal(_, o) => vec![pc.wrapping_add(o.signed() as u64)],
            Instr::Branch(_, _, _, o) => vec![pc + 4, pc.wrapping_add(o.signed() as u64)],
            // `ret`: the return sites of the calls to the enclosing function.
            Instr::Jalr(Reg(0), Reg(1), o) if o.signed() == 0 => {
                let &(f, _) = funcs.iter().find(|(s, n)| *s <= pc && pc < s + n)?;
                xs.insert(pc);
                returns_to(text, a, b, f).into_iter().collect()
            }
            // The `jalr ra` of an `auipc ra` call: the pair's target.
            Instr::Jalr(Reg(1), Reg(1), o) => {
                let w0 = text.get(pc.wrapping_sub(4), 4).filter(|w| w & 3 == 3)?;
                let Some(Instr::Auipc(Reg(1), u)) = decode(w0) else {
                    return None;
                };
                xs.insert(pc);
                vec![
                    pc.wrapping_sub(4)
                        .wrapping_add(upper(u.value) as u64)
                        .wrapping_add(o.signed() as u64)
                        & !1,
                ]
            }
            Instr::Jalr(..) | Instr::Unimp | Instr::Ecall => return None,
            _ => vec![pc + 4],
        };
        for q in succs {
            join(&mut map, &mut work, q, &k2);
        }
    }
    Some((
        map.into_iter()
            .filter(|(_, k)| !k.is_empty())
            .map(|(pc, k)| (pc, k.into_iter().collect()))
            .collect(),
        xs.into_iter().collect(),
    ))
}
