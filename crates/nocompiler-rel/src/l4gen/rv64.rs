//! RV64 implementation of [`super::isa::L4Isa`].
//!
//! Keeps RV64 instruction decoding, compressed-instruction checks, psABI registers,
//! `auipc+jalr` call-site discovery, dead-register/stack scans, and `Region.lean` formatting
//! isolated from the ISA-independent `l4gen` / `l4multi` driver.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

use nocompiler_rv::isa::{IOp, Instr, Reg, decode};

use super::isa::L4Isa;
use super::{Text, deadstack, deadx, hex, table_thms};

pub(crate) struct Rv64Isa;

pub(crate) static RV64_ISA: Rv64Isa = Rv64Isa;

/// The registers a caller sees after the call besides the results (RISC-V psABI): the
/// callee-saved `s0`–`s11`, and `ra`, `sp`, `gp`, `tp`.
const ABI_KEPT: &str = "ra,sp,gp,tp,s0,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11";
/// The caller-saved registers (`t0`–`t6`, `a0`–`a7`).
const CALLER_SAVED: [u8; 15] = [5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 28, 29, 30, 31];
/// All 31 registers, in the order the region certificate lists them.
const ALL_OUTS: &str = "a0,a1,a2,a3,a4,a5,a6,a7,ra,sp,gp,tp,t0,t1,t2,s0,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,t3,t4,t5,t6";

fn sext(v: u64, bits: u32) -> i64 {
    ((v << (64 - bits)) as i64) >> (64 - bits)
}

fn bit(x: u32, i: u32) -> u64 {
    ((x >> i) & 1) as u64
}

/// Fetch one RV64/RV64C instruction at `va`: its width (2 or 4) and raw bits.
pub(super) fn fetch(t: &Text, va: u64) -> Option<(u64, u32)> {
    let h = t.get(va, 2)?;
    if h & 3 != 3 {
        Some((2, h))
    } else if h & 0x1f == 0x1f {
        None
    } else {
        Some((4, t.get(va, 4)?))
    }
}

/// The static jump target of a compressed `c.j`, `c.beqz`, `c.bnez`.
pub(super) fn cjump(h: u32, pc: u64) -> Option<u64> {
    if h & 3 != 1 {
        return None;
    }
    let off = match h >> 13 {
        5 => sext(
            bit(h, 12) << 11
                | bit(h, 11) << 4
                | bit(h, 10) << 9
                | bit(h, 9) << 8
                | bit(h, 8) << 10
                | bit(h, 7) << 6
                | bit(h, 6) << 7
                | bit(h, 5) << 3
                | bit(h, 4) << 2
                | bit(h, 3) << 1
                | bit(h, 2) << 5,
            12,
        ),
        6 | 7 => sext(
            bit(h, 12) << 8
                | bit(h, 11) << 4
                | bit(h, 10) << 3
                | bit(h, 6) << 7
                | bit(h, 5) << 6
                | bit(h, 4) << 2
                | bit(h, 3) << 1
                | bit(h, 2) << 5,
            9,
        ),
        _ => return None,
    };
    Some(pc.wrapping_add(off as u64))
}

pub(super) fn upper(imm: u32) -> i64 {
    ((imm << 12) as i32) as i64
}

/// `auipc`/`lui rd` (ordinary, or compressed `c.lui`): destination and value.
fn upper_of(t: &Text, pc: u64) -> Option<(u8, u64)> {
    let (w, x) = fetch(t, pc)?;
    if w == 4 {
        match decode(x)? {
            Instr::Auipc(Reg(r), i) => Some((r, pc.wrapping_add(upper(i.value) as u64))),
            Instr::Lui(Reg(r), i) => Some((r, upper(i.value) as u64)),
            _ => None,
        }
    } else {
        let r = ((x >> 7) & 31) as u8;
        if x & 3 == 1 && x >> 13 == 3 && r != 0 && r != 2 {
            let v = sext(bit(x, 12) << 17 | (((x >> 2) & 31) as u64) << 12, 18);
            Some((r, v as u64))
        } else {
            None
        }
    }
}

/// An instruction adding an immediate to a base register: base, immediate, destination, `jalr`.
fn low_of(t: &Text, pc: u64) -> Option<(u8, i64, u8, bool)> {
    let (w, x) = fetch(t, pc)?;
    if w == 4 {
        return match decode(x)? {
            Instr::IOp(IOp::Addi, Reg(d), Reg(b), i) => Some((b, i.signed(), d, false)),
            Instr::Addiw(Reg(d), Reg(b), i) => Some((b, i.signed(), d, false)),
            Instr::Jalr(Reg(d), Reg(b), i) => Some((b, i.signed(), d, true)),
            Instr::Load(_, Reg(d), Reg(b), i) => Some((b, i.signed(), d, false)),
            _ => None,
        };
    }
    let r = ((x >> 7) & 31) as u8;
    let imm6 = sext(bit(x, 12) << 5 | ((x >> 2) & 31) as u64, 6);
    match (x & 3, x >> 13) {
        (1, 0) if r != 0 => Some((r, imm6, r, false)),
        (1, 1) if r != 0 => Some((r, imm6, r, false)),
        (2, 4) if r != 0 && (x >> 2) & 31 == 0 => Some((r, 0, bit(x, 12) as u8, true)),
        _ => None,
    }
}

/// The precheck of `addrOk` (Rel/ReplaceMixedAddr) at `pc`.
fn addr_ok(t: &Text, e: u64, sites: &BTreeSet<u64>, pc: u64) -> bool {
    let Some((r, hi)) = upper_of(t, pc) else {
        return true;
    };
    if r == 0 || e.wrapping_sub(hi).wrapping_add(2048) >= 4096 {
        return true;
    }
    let w = fetch(t, pc).map_or(4, |f| f.0);
    match low_of(t, pc + w) {
        Some((b, off, d, j)) => {
            b == r
                && d == r
                && (hi.wrapping_add(off as u64) & !1 != e
                    || (j && r == 1 && sites.contains(&(pc + w))))
        }
        None => false,
    }
}

/// The result registers of the candidate function's signature (its `out` list, from the typed
/// parser's structured signature), as numbers; `None` for a register other than `a0`–`a7`, or
/// when the file does not parse or has no signature for `fname` (then every register is observed).
pub(super) fn sig_outs(src: &str, fname: &str) -> Option<Vec<u8>> {
    let prog = nocompiler_typed::asm::parse(src).ok()?;
    let (sig, _) = prog.sigs.iter().find(|(s, _)| s.name == fname)?;
    sig.outs
        .iter()
        .map(|o| (10..=17).contains(&o.reg.0).then_some(o.reg.0))
        .collect()
}

/// The dead map (`Rel/ReplaceMixedDead`, `deadOk`): forward from each return site with the
/// registers `k0` (caller-saved, not results), each instruction dropping the register it writes, until none is left.
fn dead_map_inner(
    text: &Text,
    rets: &[u64],
    k0: &BTreeSet<u8>,
    lo: u64,
    hi: u64,
) -> Option<Vec<(u64, Vec<u8>)>> {
    let mut map: BTreeMap<u64, BTreeSet<u8>> = BTreeMap::new();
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
        let w = match fetch(text, pc) {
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
        let succs = match i {
            Instr::Jal(_, o) => vec![pc.wrapping_add(o.signed() as u64)],
            Instr::Branch(_, _, _, o) => vec![pc + 4, pc.wrapping_add(o.signed() as u64)],
            Instr::Jalr(..) | Instr::Unimp | Instr::Ecall => return None,
            _ => vec![pc + 4],
        };
        for q in succs {
            join(&mut map, &mut work, q, &k2);
        }
    }
    Some(
        map.into_iter()
            .filter(|(_, k)| !k.is_empty())
            .map(|(pc, k)| (pc, k.into_iter().collect()))
            .collect(),
    )
}

impl L4Isa for Rv64Isa {
    fn target_name(&self) -> &'static str {
        "riscv64"
    }

    fn all_outs(&self) -> &'static str {
        ALL_OUTS
    }

    fn abi_outs(&self, results: Option<&[u8]>) -> String {
        match results {
            Some(o) => {
                o.iter()
                    .map(|r| format!("a{},", r - 10))
                    .collect::<String>()
                    + ABI_KEPT
            }
            None => ALL_OUTS.into(),
        }
    }

    fn obs_list(&self, closed: bool, results: Option<&[u8]>) -> String {
        let v: Vec<u8> = match results {
            Some(r) if closed => r
                .iter()
                .copied()
                .chain([1, 2, 3, 4, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27])
                .collect(),
            _ => (1..32).collect(),
        };
        v.iter().map(u8::to_string).collect::<Vec<_>>().join(", ")
    }

    fn sig_outs(&self, src: &str, fname: &str) -> Option<Vec<u8>> {
        sig_outs(src, fname)
    }

    fn disassemble_region(
        &self,
        text: &Text,
        header: &[&str],
        fname: &str,
        lo: u64,
        hi: u64,
    ) -> Result<String, String> {
        let in_region = |x: u64| lo <= x && x < hi;
        let mut instrs = Vec::new();
        let mut targets = BTreeSet::new();
        for pc in (lo..hi).step_by(4) {
            let w = text.get(pc, 4).ok_or("region outside the text")?;
            let i = decode(w).filter(|_| w & 3 == 3).ok_or_else(|| {
                format!("{}: not a 4-byte integer instruction ({w:#010x})", hex(pc))
            })?;
            if let Instr::Jal(_, off) | Instr::Branch(_, _, _, off) = i {
                let t = pc.wrapping_add(off.signed() as u64);
                if !in_region(t) {
                    return Err(format!("{}: static jump out of the region", hex(pc)));
                }
                targets.insert(t);
            }
            instrs.push((pc, i));
        }
        let mut orig = String::new();
        for l in header {
            let _ = writeln!(orig, "{l}");
        }
        let _ = writeln!(orig, "\t.text\n\t.globl\t{fname}\n\t.p2align\t2\n{fname}:");
        for (pc, i) in &instrs {
            if targets.contains(pc) {
                let _ = writeln!(orig, ".Lt{pc:x}:");
            }
            let mut s = i.asm(*pc);
            if let Instr::Jal(_, off) | Instr::Branch(_, _, _, off) = i {
                let t = pc.wrapping_add(off.signed() as u64);
                let h = hex(t);
                s = format!("{}.Lt{t:x}", s.strip_suffix(&h).unwrap_or(&s));
            }
            let _ = writeln!(orig, "\t{s}");
        }
        Ok(orig)
    }

    fn check_linked_region(&self, image: &Text, lo: u64, hi: u64) -> Result<Vec<u32>, String> {
        let mut words = Vec::new();
        for pc in (lo..hi).step_by(4) {
            let word = image
                .get(pc, 4)
                .ok_or("linked candidate region is truncated")?;
            let instr = decode(word)
                .filter(|_| word & 3 == 3)
                .ok_or_else(|| format!("{}: invalid linked candidate word", hex(pc)))?;
            let dependency = match instr {
                Instr::Jal(_, off) | Instr::Branch(_, _, _, off) => {
                    Some((pc.wrapping_add(off.signed() as u64), "control flow"))
                }
                Instr::Auipc(Reg(reg), imm) if pc + 4 < hi => low_of(image, pc + 4)
                    .filter(|(base, ..)| *base == reg)
                    .map(|(_, low, _, jump)| {
                        let address = pc
                            .wrapping_add(upper(imm.value) as u64)
                            .wrapping_add(low as u64);
                        if jump {
                            (address & !1, "call or tail transfer")
                        } else {
                            (address, "data")
                        }
                    }),
                _ => None,
            };
            if let Some((address, kind)) = dependency.filter(|(addr, _)| !(lo..hi).contains(addr)) {
                return Err(format!(
                    "linked candidate requires external {kind} at {} (instruction {})",
                    hex(address),
                    hex(pc)
                ));
            }
            words.push(word);
        }
        Ok(words)
    }

    fn call_sites(&self, text: &Text, a: u64, b: u64, lo: u64) -> BTreeSet<u64> {
        let mut sites = BTreeSet::new();
        for pc in (a..b).step_by(2) {
            if let (Some(w1), Some(w2)) = (text.get(pc, 4), text.get(pc + 4, 4))
                && let (Some(Instr::Auipc(Reg(1), i)), Some(Instr::Jalr(Reg(1), Reg(1), o))) = (
                    decode(w1).filter(|_| w1 & 3 == 3),
                    decode(w2).filter(|_| w2 & 3 == 3),
                )
                && pc
                    .wrapping_add(upper(i.value) as u64)
                    .wrapping_add(o.signed() as u64)
                    & !1
                    == lo
            {
                sites.insert(pc + 4);
            }
        }
        sites
    }

    fn precheck_text(&self, text: &Text, lo: u64, hi: u64) -> (BTreeSet<u64>, Vec<String>) {
        let in_region = |x: u64| lo <= x && x < hi;
        let mut sites = BTreeSet::new();
        let mut problems = Vec::new();
        for pc in (text.base..text.base + text.size).step_by(2) {
            if let (Some(w1), Some(w2)) = (text.get(pc, 4), text.get(pc + 4, 4))
                && let (Some(Instr::Auipc(Reg(1), i)), Some(Instr::Jalr(Reg(1), Reg(1), o))) = (
                    decode(w1).filter(|_| w1 & 3 == 3),
                    decode(w2).filter(|_| w2 & 3 == 3),
                )
                && pc
                    .wrapping_add(upper(i.value) as u64)
                    .wrapping_add(o.signed() as u64)
                    & !1
                    == lo
            {
                if (pc + 8) % 4 != 0 {
                    problems.push(format!(
                        "call site {}: return address not 4-aligned (callOk)",
                        hex(pc + 4)
                    ));
                }
                sites.insert(pc + 4);
            }
            if in_region(pc) {
                continue;
            }
            let succ = match fetch(text, pc) {
                Some((4, w)) => match decode(w) {
                    Some(Instr::Jal(_, o) | Instr::Branch(_, _, _, o)) => {
                        Some(pc.wrapping_add(o.signed() as u64))
                    }
                    _ => None,
                },
                Some((_, h)) => cjump(h, pc),
                None => None,
            };
            let falls = match fetch(text, pc) {
                Some((4, w)) => {
                    in_region(pc + 4)
                        && !matches!(
                            decode(w),
                            None | Some(Instr::Jal(..) | Instr::Jalr(..) | Instr::Ecall)
                        )
                }
                Some((_, h)) => {
                    in_region(pc + 2)
                        && h != 0
                        && cjump(h, pc).is_none()
                        && !(h & 3 == 2 && h >> 13 == 4 && (h >> 2) & 31 == 0)
                }
                None => false,
            };
            if falls {
                problems.push(format!(
                    "{}: falls through into the region (cfiOk)",
                    hex(pc)
                ));
            }
            if succ.is_some_and(in_region) {
                problems.push(format!("{}: static jump into the region (cfiOk)", hex(pc)));
            }
            if !addr_ok(text, lo, &sites, pc) {
                problems.push(format!(
                    "{}: auipc/lui pair may materialize the entry (addrOk)",
                    hex(pc)
                ));
            }
        }
        (sites, problems)
    }

    fn dead_map(
        &self,
        text: &Text,
        rets: &[u64],
        outs: Option<&[u8]>,
        lo: u64,
        hi: u64,
    ) -> Option<Vec<(u64, Vec<u8>)>> {
        outs.and_then(|o| {
            let k0: BTreeSet<u8> = CALLER_SAVED
                .into_iter()
                .filter(|r| !o.contains(r))
                .collect();
            dead_map_inner(text, rets, &k0, lo, hi)
        })
    }

    fn dead_map_x(
        &self,
        text: &Text,
        elf_bytes: &[u8],
        rets: &[u64],
        outs: Option<&[u8]>,
        lo: u64,
        hi: u64,
    ) -> Option<Vec<String>> {
        outs.and_then(|o| {
            let k0: BTreeSet<u8> = CALLER_SAVED
                .into_iter()
                .filter(|r| !o.contains(r))
                .collect();
            deadx::dead_map_x(text, &deadx::functions(elf_bytes), rets, &k0, lo, hi)
                .map(|(_, xs)| xs.iter().map(|x| hex(*x)).collect())
        })
    }

    fn stack_map(
        &self,
        text: &Text,
        elf_bytes: &[u8],
        rets: &[u64],
        dead: &[(u64, Vec<u8>)],
        zone: u64,
        lo: u64,
        hi: u64,
    ) -> Result<deadstack::StackMapX, String> {
        deadstack::stack_map(
            text,
            &deadx::functions(elf_bytes),
            rets,
            dead,
            zone,
            lo,
            hi,
        )
        .ok_or_else(|| {
            "the stack map (--stack-zone) gave up: an instruction writes sp other than by `addi sp, sp, imm`, an unmodelled instruction, a dynamic jump other than a `ret` or an `auipc ra` call, or the region, is met with the window nonempty".into()
        })
    }

    fn stage1_exports(&self, stage1: &str, p: &str) -> Result<String, String> {
        let a = stage1
            .find("namespace NoCompiler.Typed.Export.left")
            .ok_or("Stage1.lean: no left export")?;
        let b = stage1
            .find("end NoCompiler.Typed.Export.right")
            .ok_or("Stage1.lean: no right export")?;
        Ok(stage1[a..b + "end NoCompiler.Typed.Export.right".len()]
            .replace("NoCompiler.Typed.Export.left", &format!("{p}.Left"))
            .replace("NoCompiler.Typed.Export.right", &format!("{p}.Right")))
    }

    fn region_module(
        &self,
        p: &str,
        stage1: &str,
        cert: Option<&str>,
        fname: &str,
        orig: &str,
        cand: &str,
        infer: &str,
    ) -> Result<String, String> {
        let exports = self.stage1_exports(stage1, p)?;
        let line = |pre: &str| {
            stage1
                .lines()
                .find(|l| l.starts_with(pre))
                .map(str::to_owned)
                .ok_or(format!("Stage1.lean: no `{pre}`"))
        };
        Ok(format!(
            "import NoCompiler.Rel.InferTyped\nimport NoCompiler.Typed.Sound.Main\nset_option maxRecDepth 200000\nset_option maxHeartbeats 0\n\n\
/-!\nGenerated by `nocompiler-rel l4` (crates/nocompiler-rel/src/l4gen.rs): `nocompiler-rel prove orig.s:{fname} {cand}:{fname} --outs <all 31> --zone 0 --infer {infer} --kernel`,\n\
both sides linked at the region's address (`orig.s`: the region of `{orig}`, disassembled).\nThe typed exports `Left` (the original's words)\n\
and `Right` (the candidate), and the region certificate `R.cert` (none when a hand-written region\n\
proof replaces it).\n-/\n\
{exports}\n\nnamespace {p}.R\nopen NoCompiler NoCompiler.Rel\n{code_l}\n{code_r}\nopen {p}.Left in\ndef fnL : Typed.Fn := fn_{fname}\nopen {p}.Right in\ndef fnR : Typed.Fn := fn_{fname}\n\
{tabs}\nend {p}.R\n",
            code_l = line("def codeL : Code")?,
            code_r = line("def codeR : Code")?,
            tabs = match cert {
                Some(c) => table_thms(c.trim())?,
                None => String::new(),
            },
        ))
    }

    fn straddle_prev(&self, r_lo: u64) -> Option<u64> {
        Some(r_lo.wrapping_sub(2))
    }
}
