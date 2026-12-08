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

use super::rv64::{cjump, fetch, upper};
use super::{Text, rd};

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
pub(super) fn returns_to(text: &Text, a: u64, b: u64, f: u64) -> BTreeSet<u64> {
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

/// What the walk needs of a compressed instruction: the registers it reads, the one it writes,
/// and where it goes.
struct Rvc {
    srcs: Vec<u8>,
    dest: Option<u8>,
    succ: RvcSucc,
}

enum RvcSucc {
    /// pc + 2.
    Next,
    /// `c.j`: the target only.
    Jump(u64),
    /// `c.beqz`/`c.bnez`: pc + 2 and the target.
    Branch(u64),
    /// `c.jr ra` (`ret`).
    Ret,
    /// Any other dynamic jump, `c.ebreak` or an unknown encoding.
    Stop,
}

/// The compressed instruction `h` at `pc` (RV64C, integer registers only; floating-point
/// loads and stores read their base register).
fn rvc(h: u32, pc: u64) -> Rvc {
    let b = |lo: u32, n: u32| (h >> lo) & ((1 << n) - 1);
    let rp = |lo: u32| 8 + b(lo, 3) as u8;
    let r5 = |lo: u32| b(lo, 5) as u8;
    let mk = |srcs: Vec<u8>, dest: Option<u8>| Rvc {
        srcs,
        dest,
        succ: RvcSucc::Next,
    };
    let stop = Rvc {
        srcs: vec![],
        dest: None,
        succ: RvcSucc::Stop,
    };
    match (h & 3, h >> 13) {
        (0, 0) if h != 0 => mk(vec![2], Some(rp(2))),
        (0, 1) => mk(vec![rp(7)], None),
        (0, 2 | 3) => mk(vec![rp(7)], Some(rp(2))),
        (0, 5) => mk(vec![rp(7)], None),
        (0, 6 | 7) => mk(vec![rp(7), rp(2)], None),
        (1, 0 | 1) => mk(vec![r5(7)], Some(r5(7))),
        (1, 2) => mk(vec![], Some(r5(7))),
        (1, 3) if r5(7) == 2 => mk(vec![2], Some(2)),
        (1, 3) => mk(vec![], Some(r5(7))),
        (1, 4) if b(10, 2) < 3 => mk(vec![rp(7)], Some(rp(7))),
        (1, 4) => mk(vec![rp(7), rp(2)], Some(rp(7))),
        (1, 5) => match cjump(h, pc) {
            Some(t) => Rvc {
                srcs: vec![],
                dest: None,
                succ: RvcSucc::Jump(t),
            },
            None => stop,
        },
        (1, 6 | 7) => match cjump(h, pc) {
            Some(t) => Rvc {
                srcs: vec![rp(7)],
                dest: None,
                succ: RvcSucc::Branch(t),
            },
            None => stop,
        },
        (2, 0) => mk(vec![r5(7)], Some(r5(7))),
        (2, 1) => mk(vec![2], None),
        (2, 2 | 3) => mk(vec![2], Some(r5(7))),
        (2, 4) => match (b(12, 1), r5(7), r5(2)) {
            (0, 1, 0) => Rvc {
                srcs: vec![1],
                dest: None,
                succ: RvcSucc::Ret,
            },
            (0, _, 0) => stop,
            (0, _, rs2) => mk(vec![rs2], Some(r5(7))),
            (1, _, 0) => stop,
            (1, rd, rs2) => mk(vec![rd, rs2], Some(rd)),
            _ => stop,
        },
        (2, 5) => mk(vec![2], None),
        (2, 6 | 7) => mk(vec![2, r5(2)], None),
        _ => stop,
    }
}

/// The dead map with exceptions: `(K, Xs)`, or `None` when an instruction reads a dead register,
/// a dynamic jump that is neither a `ret` (`jalr zero, 0(ra)` or `c.jr ra`) of a known function
/// nor the `jalr ra` of an `auipc ra` pair is met with dead registers left, an undecoded
/// instruction is met with dead registers left, or the walk enters the region `[lo, hi)` other
/// than at its entry `lo` (where it stops: `K` lists `lo` with the registers still dead when the
/// region is entered again, `Rel/Replacement/Mixed/DeadEntry`). Compressed instructions are read
/// by `rvc` (what they read, write and where they go), floating-point ones by `fp_int_regs`; the
/// kernel decodes them itself.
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
        if fuel == 0 {
            return None;
        }
        if pc == lo {
            // the region entered again: its run is the candidate's (`region_map`)
            continue;
        }
        if lo < pc && pc < hi {
            return None;
        }
        let k = map[&pc].clone();
        let w = match fetch(text, pc) {
            None => continue,
            Some((4, w)) => w,
            Some((_, h)) => {
                let c = rvc(h, pc);
                if c.srcs.iter().any(|r| k.contains(r)) {
                    return None;
                }
                let mut k2 = k.clone();
                if let Some(rd) = c.dest {
                    k2.remove(&rd);
                }
                if k2.is_empty() {
                    continue;
                }
                let succs: Vec<u64> = match c.succ {
                    RvcSucc::Next => vec![pc + 2],
                    RvcSucc::Jump(t) => vec![t],
                    RvcSucc::Branch(t) => vec![pc + 2, t],
                    RvcSucc::Ret => {
                        let &(f, _) = funcs.iter().find(|(s, n)| *s <= pc && pc < s + n)?;
                        xs.insert(pc);
                        returns_to(text, a, b, f).into_iter().collect()
                    }
                    RvcSucc::Stop => return None,
                };
                for q in succs {
                    join(&mut map, &mut work, q, &k2);
                }
                continue;
            }
        };
        if let Some((srcs, dest)) = fp_int_regs(w) {
            if srcs.iter().any(|r| k.contains(r)) {
                return None;
            }
            let mut k2 = k.clone();
            if let Some(d) = dest {
                k2.remove(&d);
            }
            if !k2.is_empty() {
                join(&mut map, &mut work, pc + 4, &k2);
            }
            continue;
        }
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

/// The integer registers an F/D instruction (LOAD-FP, STORE-FP, OP-FP, the fused multiply-adds)
/// reads and writes; `None` for another opcode. Its successor is `pc + 4`.
pub(super) fn fp_int_regs(w: u32) -> Option<(Vec<u8>, Option<u8>)> {
    let rd = ((w >> 7) & 31) as u8;
    let rs1 = ((w >> 15) & 31) as u8;
    match w & 0x7f {
        0x07 | 0x27 => Some((vec![rs1], None)),
        0x43 | 0x47 | 0x4b | 0x4f => Some((vec![], None)),
        0x53 => {
            let f5 = w >> 27;
            // to an integer register: fcmp (0x14), fcvt.int.fp (0x18), fmv.x/fclass (0x1c);
            // from one: fcvt.fp.int (0x1a), fmv.fp.x (0x1e)
            let to_int = matches!(f5, 0x14 | 0x18 | 0x1c);
            let from_int = matches!(f5, 0x1a | 0x1e);
            Some((
                if from_int { vec![rs1] } else { vec![] },
                (to_int && rd != 0).then_some(rd),
            ))
        }
        _ => None,
    }
}

/// The candidate's region `[lo, lo + 4 * words.len())` entered with the registers `kin` dead:
/// the registers that may differ at each of its pcs (`Rel/Replacement/Mixed/DeadEntry`,
/// `regionInOk`), or `None` when an instruction reads one of them, or a dynamic jump is met with
/// some left (the region's `ret` must leave none: its target is not known to be outside it).
pub(super) fn region_map(
    words: &[u32],
    lo: u64,
    kin: &BTreeSet<u8>,
) -> Option<Vec<(u64, Vec<u8>)>> {
    let hi = lo + 4 * words.len() as u64;
    let mut map: BTreeMap<u64, BTreeSet<u8>> = BTreeMap::new();
    let mut work = vec![lo];
    map.insert(lo, kin.clone());
    while let Some(pc) = work.pop() {
        let k = map[&pc].clone();
        if k.is_empty() {
            continue;
        }
        let w = *words.get(((pc - lo) / 4) as usize)?;
        if pc % 4 != lo % 4 || w & 3 != 3 {
            return None;
        }
        let (srcs, dest, succs): (Vec<u8>, Option<u8>, Vec<u64>) = match fp_int_regs(w) {
            Some((s, d)) => (s, d, vec![pc + 4]),
            None => {
                let i = decode(w)?;
                let succs = match i {
                    Instr::Jal(_, o) => vec![pc.wrapping_add(o.signed() as u64)],
                    Instr::Branch(_, _, _, o) => vec![pc + 4, pc.wrapping_add(o.signed() as u64)],
                    Instr::Jalr(..) | Instr::Unimp | Instr::Ecall => vec![],
                    _ => vec![pc + 4],
                };
                let dyn_jump = matches!(i, Instr::Jalr(..) | Instr::Unimp | Instr::Ecall);
                let s: Vec<u8> = i.srcs().iter().map(|r| r.0).collect();
                let d = i.dest().map(|r| r.0);
                if dyn_jump {
                    let mut k2 = k.clone();
                    if let Some(d) = d {
                        k2.remove(&d);
                    }
                    if s.iter().any(|r| k.contains(r)) || !k2.is_empty() {
                        return None;
                    }
                    continue;
                }
                (s, d, succs)
            }
        };
        if srcs.iter().any(|r| k.contains(r)) {
            return None;
        }
        let mut k2 = k.clone();
        if let Some(d) = dest {
            k2.remove(&d);
        }
        for q in succs {
            // Leaving the region other than by a dynamic jump: the target is outside the map
            // `regionInOk` reads here, so nothing may be dead.
            if !(lo..hi).contains(&q) {
                if !k2.is_empty() {
                    return None;
                }
                continue;
            }
            let e = map.entry(q).or_default();
            if !k2.is_subset(e) {
                e.extend(k2.iter().copied());
                work.push(q);
            }
        }
    }
    Some(
        map.into_iter()
            .filter(|(_, k)| !k.is_empty())
            .map(|(pc, k)| (pc, k.into_iter().collect()))
            .collect(),
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    fn set(rs: &[u8]) -> BTreeSet<u8> {
        rs.iter().copied().collect()
    }

    #[test]
    fn fp_int_regs_classifies() {
        // fld f0, 0(a0): reads a0
        assert_eq!(fp_int_regs(0x0005_3007), Some((vec![10], None)));
        // fmv.x.d a0, f0: writes a0
        assert_eq!(fp_int_regs(0xe200_0553), Some((vec![], Some(10))));
        // fcvt.d.l f0, a1: reads a1
        assert_eq!(fp_int_regs(0xd225f053), Some((vec![11], None)));
        // addi a3, zero, 1: not floating point
        assert_eq!(fp_int_regs(0x0010_0693), None);
    }

    const ADDI_A3: u32 = 0x0010_0693; // addi a3, zero, 1
    const ADD_A0_A3: u32 = 0x0006_8533; // add a0, a3, zero
    const RET: u32 = 0x0000_8067; // jalr zero, 0(ra)
    const JAL_8: u32 = 0x0080_006f; // jal zero, +8

    #[test]
    fn region_map_writes_before_ret() {
        let m = region_map(&[ADDI_A3, RET], 0x1000, &set(&[13]));
        assert_eq!(m, Some(vec![(0x1000, vec![13])]));
    }

    #[test]
    fn region_map_rejects() {
        // a register still dead at the `ret`
        assert_eq!(region_map(&[ADDI_A3, RET], 0x1000, &set(&[14])), None);
        // a dead register read
        assert_eq!(region_map(&[ADD_A0_A3, RET], 0x1000, &set(&[13])), None);
        // leaving the region by a static jump with a register still dead
        assert_eq!(region_map(&[JAL_8], 0x1000, &set(&[14])), None);
    }
}
