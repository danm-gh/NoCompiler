//! The stack map (`Replacement/Mixed/DeadStackScan`, `stackOk`): the bytes below `sp` the
//! region's stack zone may have left different, followed from the return sites as `sp`-relative
//! windows until the original program overwrites them.
//!
//! The walk starts at each return site with the window `[-N, 0)` (the region's zone, `zoneW N`,
//! below the `sp` the region restores, H-retsp). At each instruction:
//! - `sp` moves by `addi sp, sp, imm` only (`spStep`); an instruction writing `sp` otherwise, or
//!   an unmodelled one, ends the walk without a map (`None`);
//! - a read through `sp` must miss the window (`rdOk`); a read through another register, or one
//!   through `sp` that meets the window, makes the pc an exception of `Xr` (H-deadstack, reads:
//!   `DeadStackReadHyp`);
//! - an integer store through `sp` of a register that is not dead there (and `sp` not dead)
//!   removes its bytes from the window, when they lie in one range of it (`cut`);
//! - the window after it, moved to the new `sp` (`shiftW`), joins each static successor's;
//!   a `ret` of a known function (its return sites) and the `jalr ra` of an `auipc ra` pair (the
//!   pair's target) make the pc an exception of `Xj` (H-deadstack, jumps: `DeadStackJumpHyp`);
//!   any other dynamic jump ends the walk without a map;
//! - an `ecall` passes the window to `pc + 4` (H-deadstack, system calls: `SysStackHyp`).
//!
//! An empty window ends the walk; a pc that fetches or decodes nothing has no step.

use std::collections::{BTreeMap, BTreeSet};

use nocompiler_rv::isa::{IOp, Instr, Reg, decode};

use super::Text;
use super::rv64::{cjump, fetch, upper};

/// A window: sorted, disjoint, nonempty half-open `sp`-relative ranges `[s, e)`.
pub(super) type Window = Vec<(i64, i64)>;

/// The stack map and its exceptions.
#[derive(Debug, Default, PartialEq)]
pub(crate) struct StackMapX {
    /// At each pc, the window (nonempty).
    pub map: Vec<(u64, Window)>,
    /// The pcs whose reads the obligation H-deadstack (reads) covers.
    pub xr: Vec<u64>,
    /// The dynamic jumps the obligation H-deadstack (jumps) covers.
    pub xj: Vec<u64>,
}

/// Where an instruction goes.
#[derive(Debug, PartialEq)]
enum Succ {
    Next,
    Jump(i64),
    Branch(i64),
    /// `ret` (`jalr zero, 0(ra)` or `c.jr ra`).
    Ret,
    /// The `jalr ra` of an `auipc ra; jalr ra` call (4-byte only).
    CallPair(i64),
    Ecall,
    /// Any other dynamic jump.
    Stop,
}

/// What the walk needs of one instruction (as `spStep`, `rdSp`, `wrSp`, `staticSuccs` read the
/// decoded operation).
#[derive(Debug, PartialEq)]
struct Op {
    /// `spStep`: the move of `sp` (`None`: written otherwise).
    d: Option<i64>,
    /// `rdSp`: the reads, `sp`-relative (`None`: a read through another register).
    reads: Option<Vec<(i64, u64)>>,
    /// `wrSp`: an integer store through `sp` (offset, width, value register).
    wr: Option<(i64, u64, u8)>,
    succ: Succ,
}

fn op(d: Option<i64>, reads: Option<Vec<(i64, u64)>>) -> Op {
    Op {
        d,
        reads,
        wr: None,
        succ: Succ::Next,
    }
}

/// `spStep` of an instruction writing `rd` (not `addi`): `sp` unchanged unless it is `rd`.
fn keeps(rd: u8) -> Option<i64> {
    if rd == 2 { None } else { Some(0) }
}

fn sext(v: u32, bits: u32) -> i64 {
    let v = v as i64;
    if v & (1 << (bits - 1)) != 0 {
        v - (1 << bits)
    } else {
        v
    }
}

/// A 4-byte instruction (`decodeFetched` of an ordinary word): `None` when it does not decode,
/// or is not one the walk follows (floating-point arithmetic, CSR accesses, `fence`: unmodelled,
/// `spStep` gives up on them).
fn op32(w: u32) -> Option<Option<Op>> {
    if let Some(i) = decode(w) {
        let d = match i {
            Instr::IOp(IOp::Addi, rd, rs1, imm) if rd.0 == 2 => {
                if rs1.0 == 2 {
                    Some(imm.signed())
                } else {
                    None
                }
            }
            _ => i.dest().map_or(Some(0), |r| keeps(r.0)),
        };
        let reads = match i {
            Instr::Load(o, _, rs1, imm) => (rs1.0 == 2).then(|| vec![(imm.signed(), o.width())]),
            _ => Some(vec![]),
        };
        let wr = match i {
            Instr::Store(o, rs1, rs2, imm) if rs1.0 == 2 => Some((imm.signed(), o.width(), rs2.0)),
            _ => None,
        };
        let succ = match i {
            Instr::Jal(_, o) => Succ::Jump(o.signed()),
            Instr::Branch(_, _, _, o) => Succ::Branch(o.signed()),
            Instr::Jalr(Reg(0), Reg(1), o) if o.signed() == 0 => Succ::Ret,
            Instr::Jalr(Reg(1), Reg(1), o) => Succ::CallPair(o.signed()),
            Instr::Jalr(..) | Instr::Unimp => Succ::Stop,
            Instr::Ecall => Succ::Ecall,
            _ => Succ::Next,
        };
        return Some(Some(Op { d, reads, wr, succ }));
    }
    let b = |lo: u32, n: u32| (w >> lo) & ((1 << n) - 1);
    let (rd, rs1, f3) = (b(7, 5) as u8, b(15, 5) as u8, b(12, 3));
    match w & 0x7f {
        // flw / fld
        0x07 if f3 == 2 || f3 == 3 => {
            let n = if f3 == 2 { 4 } else { 8 };
            Some(Some(op(
                Some(0),
                (rs1 == 2).then(|| vec![(sext(b(20, 12), 12), n)]),
            )))
        }
        // fsw / fsd
        0x27 if f3 == 2 || f3 == 3 => Some(Some(op(Some(0), Some(vec![])))),
        // lr / sc / amo
        0x2f if f3 == 2 || f3 == 3 => {
            let n = if f3 == 2 { 4 } else { 8 };
            let sc = b(27, 5) == 3;
            let reads = if sc {
                Some(vec![])
            } else {
                (rs1 == 2).then(|| vec![(0, n)])
            };
            Some(Some(op(keeps(rd), reads)))
        }
        // Anything else the walk does not follow.
        _ => None,
    }
}

/// A 2-byte instruction, as `decodeCompressed` expands it: `Some(None)` when it does not decode.
fn op16(h: u32) -> Option<Op> {
    let b = |lo: u32, n: u32| (h >> lo) & ((1 << n) - 1);
    let (f, rd, rs2, bit) = (b(13, 3), b(7, 5) as u8, b(2, 5) as u8, b(12, 1));
    let imm6 = sext(bit * 32 + b(2, 5), 6);
    let load_stack = (b(2, 3) * 64 + bit * 32 + b(5, 2) * 8) as i64;
    let word_stack = (b(2, 2) * 64 + bit * 32 + b(4, 3) * 4) as i64;
    let store_stack = (b(7, 3) * 64 + b(10, 3) * 8) as i64;
    let word_store_stack = (b(7, 2) * 64 + b(9, 4) * 4) as i64;
    let next = |d: Option<i64>, reads: Option<Vec<(i64, u64)>>| Some(op(d, reads));
    match (h & 3, f) {
        (0, 0) => {
            let off = b(7, 4) * 64 + b(11, 2) * 16 + b(5, 1) * 8 + b(6, 1) * 4;
            if off == 0 {
                None
            } else {
                next(Some(0), Some(vec![]))
            }
        }
        // c.fld, c.lw, c.ld: through `rs1'` (never `sp`).
        (0, 1..=3) => next(Some(0), None),
        // c.fsd, c.sw, c.sd: through `rs1'`.
        (0, 5..=7) => next(Some(0), Some(vec![])),
        (1, 0) => next(if rd == 2 { Some(imm6) } else { Some(0) }, Some(vec![])),
        (1, 1) if rd == 0 => None,
        (1, 1 | 2) => next(keeps(rd), Some(vec![])),
        (1, 3) => {
            let off = bit * 512 + b(3, 2) * 128 + b(5, 1) * 64 + b(2, 1) * 32 + b(6, 1) * 16;
            if rd == 2 && off != 0 {
                next(Some(sext(off, 10)), Some(vec![]))
            } else if rd != 0 && rd != 2 && bit * 32 + b(2, 5) != 0 {
                next(Some(0), Some(vec![]))
            } else {
                None
            }
        }
        (1, 4) => {
            if b(10, 2) == 3 && bit == 1 && b(5, 2) >= 2 {
                None
            } else {
                next(Some(0), Some(vec![]))
            }
        }
        (1, 5) => cjump(h, 0).map(|t| Op {
            d: Some(0),
            reads: Some(vec![]),
            wr: None,
            succ: Succ::Jump(t as i64),
        }),
        (1, 6 | 7) => cjump(h, 0).map(|t| Op {
            d: Some(0),
            reads: Some(vec![]),
            wr: None,
            succ: Succ::Branch(t as i64),
        }),
        (2, 0) => next(keeps(rd), Some(vec![])),
        (2, 1) => next(Some(0), Some(vec![(load_stack, 8)])),
        (2, 2 | 3) if rd == 0 => None,
        (2, 2) => next(keeps(rd), Some(vec![(word_stack, 4)])),
        (2, 3) => next(keeps(rd), Some(vec![(load_stack, 8)])),
        (2, 4) => {
            if rs2 == 0 {
                if rd == 0 {
                    None
                } else {
                    Some(Op {
                        d: Some(0),
                        reads: Some(vec![]),
                        wr: None,
                        succ: if bit == 0 && rd == 1 {
                            Succ::Ret
                        } else {
                            Succ::Stop
                        },
                    })
                }
            } else {
                next(keeps(rd), Some(vec![]))
            }
        }
        (2, 5) => next(Some(0), Some(vec![])),
        (2, 6) => Some(Op {
            wr: Some((word_store_stack, 4, rs2)),
            ..op(Some(0), Some(vec![]))
        }),
        (2, 7) => Some(Op {
            wr: Some((store_stack, 8, rs2)),
            ..op(Some(0), Some(vec![]))
        }),
        _ => None,
    }
}

/// The union of two windows.
fn join_w(a: &Window, b: &Window) -> Window {
    let mut v: Vec<(i64, i64)> = a.iter().chain(b).copied().filter(|(s, e)| s < e).collect();
    v.sort_unstable();
    let mut out: Window = Vec::new();
    for (s, e) in v {
        match out.last_mut() {
            Some(l) if s <= l.1 => l.1 = l.1.max(e),
            _ => out.push((s, e)),
        }
    }
    out
}

/// `cut`: the window without `[c, c + m)`, where it lies in one range.
fn cut(w: &Window, c: i64, m: i64) -> Window {
    w.iter()
        .flat_map(|&(s, e)| {
            if s <= c && c + m <= e {
                vec![(s, c), (c + m, e)]
            } else {
                vec![(s, e)]
            }
        })
        .filter(|(s, e)| s < e)
        .collect()
}

/// `rdOk`: `[o, o + m)` misses the window.
fn misses(w: &Window, o: i64, m: i64) -> bool {
    w.iter().all(|&(s, e)| o + m <= s || e <= o)
}

/// The stack map from the return sites `rets` with the zone of `n` bytes, the dead map `dead`
/// (pc, the registers that may differ), and the function symbols `funcs` (for `ret`).
/// `None` when the walk gives up (see the module) or enters the region `[lo, hi)`.
pub(super) fn stack_map(
    text: &Text,
    funcs: &[(u64, u64)],
    rets: &[u64],
    dead: &[(u64, Vec<u8>)],
    n: u64,
    lo: u64,
    hi: u64,
) -> Option<StackMapX> {
    const BOUND: i64 = 1 << 40;
    let (a, b) = (text.base, text.base + text.size);
    let dead: BTreeMap<u64, &Vec<u8>> = dead.iter().map(|(pc, k)| (*pc, k)).collect();
    let mut map: BTreeMap<u64, Window> = BTreeMap::new();
    let (mut xr, mut xj) = (BTreeSet::new(), BTreeSet::new());
    let mut work: Vec<u64> = Vec::new();
    let join = |map: &mut BTreeMap<u64, Window>, work: &mut Vec<u64>, q: u64, w: &Window| {
        let e = map.entry(q).or_default();
        let j = join_w(e, w);
        if j != *e {
            *e = j;
            work.push(q);
        }
    };
    let w0: Window = vec![(-(n as i64), 0)];
    for &q in rets {
        join(&mut map, &mut work, q, &w0);
    }
    let mut fuel = 100_000;
    while let Some(pc) = work.pop() {
        fuel -= 1;
        if fuel == 0 || (lo <= pc && pc < hi) {
            return None;
        }
        let w = map[&pc].clone();
        if w.iter().any(|&(s, e)| s < -BOUND || e > BOUND) {
            return None;
        }
        let (len, o) = match fetch(text, pc) {
            None => continue,
            Some((4, x)) => match op32(x)? {
                Some(o) => (4, o),
                None => continue,
            },
            Some((_, h)) => match op16(h) {
                Some(o) => (2, o),
                None => continue,
            },
        };
        if o.succ == Succ::Ecall {
            join(&mut map, &mut work, pc + 4, &w);
            continue;
        }
        let d = o.d?;
        match &o.reads {
            Some(l) if l.iter().all(|&(c, m)| misses(&w, c, m as i64)) => {}
            _ => {
                xr.insert(pc);
            }
        }
        let live = |r: u8| !dead.get(&pc).is_some_and(|k| k.contains(&r));
        let w1 = match o.wr {
            Some((c, m, r)) if live(r) && live(2) => cut(&w, c, m as i64),
            _ => w,
        };
        let w2: Window = w1.iter().map(|&(s, e)| (s - d, e - d)).collect();
        let succs: Vec<u64> = match o.succ {
            Succ::Next => vec![pc + len],
            Succ::Jump(t) => vec![pc.wrapping_add(t as u64)],
            Succ::Branch(t) => vec![pc + len, pc.wrapping_add(t as u64)],
            Succ::Ret => {
                let &(f, _) = funcs.iter().find(|(s, n)| *s <= pc && pc < s + n)?;
                xj.insert(pc);
                super::deadx::returns_to(text, a, b, f)
                    .into_iter()
                    .collect()
            }
            Succ::CallPair(off) => {
                let w0 = text.get(pc.wrapping_sub(4), 4).filter(|w| w & 3 == 3)?;
                let Some(Instr::Auipc(Reg(1), u)) = decode(w0) else {
                    return None;
                };
                xj.insert(pc);
                vec![
                    pc.wrapping_sub(4)
                        .wrapping_add(upper(u.value) as u64)
                        .wrapping_add(off as u64)
                        & !1,
                ]
            }
            Succ::Ecall | Succ::Stop => return None,
        };
        if w2.is_empty() {
            continue;
        }
        for q in succs {
            join(&mut map, &mut work, q, &w2);
        }
    }
    Some(StackMapX {
        map: map.into_iter().filter(|(_, w)| !w.is_empty()).collect(),
        xr: xr.into_iter().collect(),
        xj: xj.into_iter().collect(),
    })
}

/// A window as Lean (`Win`): `(offset, length)` with the offset a 64-bit word.
pub(super) fn lean_win(w: &Window) -> String {
    format!(
        "[{}]",
        w.iter()
            .map(|&(s, e)| format!("({:#x}, {})", s as u64, e - s))
            .collect::<Vec<_>>()
            .join(", ")
    )
}

/// The stack map as Lean (`StackMap`).
pub(super) fn lean_map(s: &StackMapX) -> String {
    format!(
        "[{}]",
        s.map
            .iter()
            .map(|(pc, w)| format!("({pc:#x}, {})", lean_win(w)))
            .collect::<Vec<_>>()
            .join(", ")
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn windows() {
        assert_eq!(join_w(&vec![(-16, -8)], &vec![(-8, 0)]), vec![(-16, 0)]);
        assert_eq!(
            join_w(&vec![(-16, -12)], &vec![(-8, 0)]),
            vec![(-16, -12), (-8, 0)]
        );
        assert_eq!(cut(&vec![(-16, 0)], -8, 8), vec![(-16, -8)]);
        assert_eq!(cut(&vec![(-16, 0)], -12, 4), vec![(-16, -12), (-8, 0)]);
        // Not inside one range: kept (as `cut1`).
        assert_eq!(cut(&vec![(-16, 0)], -4, 8), vec![(-16, 0)]);
        assert!(misses(&vec![(-16, 0)], 0, 8));
        assert!(!misses(&vec![(-16, 0)], -4, 8));
        assert_eq!(lean_win(&vec![(-16, 0)]), "[(0xfffffffffffffff0, 16)]");
    }

    #[test]
    fn compressed() {
        // c.addi16sp sp, -48 (0x7179)
        assert_eq!(op16(0x7179).unwrap().d, Some(-48));
        // c.sdsp ra, 40(sp) (0xf406)
        assert_eq!(op16(0xf406).unwrap().wr, Some((40, 8, 1)));
        // c.ldsp ra, 40(sp) (0x70a2)
        assert_eq!(op16(0x70a2).unwrap().reads, Some(vec![(40, 8)]));
        // c.jr ra (0x8082)
        assert_eq!(op16(0x8082).unwrap().succ, Succ::Ret);
        // c.addi sp, 16 is `addi sp, sp, 16` (0x0141)
        assert_eq!(op16(0x0141).unwrap().d, Some(16));
        // c.mv sp, s0 (0x8122) writes sp: give up
        assert_eq!(op16(0x8122).unwrap().d, None);
    }

    #[test]
    fn ordinary() {
        // addi sp, sp, -32
        assert_eq!(op32(0xfe010113).unwrap().unwrap().d, Some(-32));
        // sd ra, 24(sp)
        assert_eq!(op32(0x00113c23).unwrap().unwrap().wr, Some((24, 8, 1)));
        // ld a0, 0(a1): a read through another register
        assert_eq!(op32(0x0005b503).unwrap().unwrap().reads, None);
        // fld fa0, 8(sp)
        assert_eq!(op32(0x00813507).unwrap().unwrap().reads, Some(vec![(8, 8)]));
        // fadd.d: not followed
        assert!(op32(0x02b57553).is_none());
    }

    fn text(words: &[u32]) -> Vec<u8> {
        words.iter().flat_map(|w| w.to_le_bytes()).collect()
    }

    const PROG: [u32; 6] = [
        0xff010113, // addi sp, sp, -16
        0x00113423, // sd ra, 8(sp)
        0x00813023, // sd s0, 0(sp)
        0x01010113, // addi sp, sp, 16
        0x0005b503, // ld a0, 0(a1)
        0x00000073, // ecall
    ];

    #[test]
    fn walk_overwritten() {
        let b = text(&PROG);
        let t = Text {
            bytes: &b,
            base: 0x1000,
            off: 0,
            size: b.len() as u64,
        };
        let s = stack_map(&t, &[], &[0x1000], &[], 16, 0x8000, 0x8010).unwrap();
        assert_eq!(
            s.map,
            vec![
                (0x1000, vec![(-16, 0)]),
                (0x1004, vec![(0, 16)]),
                (0x1008, vec![(0, 8)])
            ]
        );
        assert!(s.xr.is_empty() && s.xj.is_empty());
    }

    #[test]
    fn walk_left_and_read() {
        let b = text(&PROG);
        let t = Text {
            bytes: &b,
            base: 0x1000,
            off: 0,
            size: b.len() as u64,
        };
        let s = stack_map(&t, &[], &[0x1000], &[], 32, 0x8000, 0x8010).unwrap();
        assert_eq!(s.map[3], (0x100c, vec![(-16, 0)]));
        assert_eq!(s.map[4], (0x1010, vec![(-32, -16)]));
        // The ecall passes the window on.
        assert_eq!(s.map.last(), Some(&(0x1018, vec![(-32, -16)])));
        assert_eq!(s.xr, vec![0x1010]);
        // A store of a dead register leaves its bytes in the window.
        let s = stack_map(&t, &[], &[0x1000], &[(0x1004, vec![1])], 16, 0x8000, 0x8010).unwrap();
        assert_eq!(s.map[2], (0x1008, vec![(0, 16)]));
        assert_eq!(s.map[3], (0x100c, vec![(8, 16)]));
        // Entering the region gives up.
        assert!(stack_map(&t, &[], &[0x1000], &[], 32, 0x1008, 0x100c).is_none());
    }
}
