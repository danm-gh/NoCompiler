//! RV64 implementation of [`super::isa::L4Isa`].
//!
//! Keeps RV64 instruction decoding, compressed-instruction checks, psABI registers,
//! `auipc+jalr` call-site discovery, dead-register/stack scans, and `Region.lean` formatting
//! isolated from the ISA-independent `l4gen` / `l4multi` driver.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

use nocompiler_rv::isa::{IOp, Instr, Reg, decode};

use super::isa::{IsaLean, L4Isa};
use super::{Text, deadstack, deadx, hex, pick_chain, split_list, table_thms};

pub(crate) struct Rv64Isa;

pub(crate) static RV64_ISA: Rv64Isa = Rv64Isa;

const RV64_LEAN: IsaLean = IsaLean {
    emachine: 243,
    isa_label: "RV64",
    page_rules: "linux4K",
    image_type: "RV64Mixed.Image",
    choice_type: "LinuxRV64.Choice",
    coupled_pred: "Linux.Coupled",
    fp_binder: "(fp : NoCompiler.Reg → Word) ",
    fp_imp_binder: " {fp : NoCompiler.Reg → Word}",
    fp_arg: " fp",
    init_l: "initM elfL inL chL fp",
    init_r: "initM elfR inR chR fp",
    agm_init: "agm_initial h aux entry_eq same_bytes fp",
    region_ok_imports: "import NoCompiler.Rel.Replacement.Context.RV64",
    region_ok_opens: "open NoCompiler NoCompiler.Rel NoCompiler.Rel.ReplaceCtxRV64",
    elf_imports: "import NoCompiler.Rel.Replacement.Mixed.L4\nimport NoCompiler.Rel.Replacement.Mixed.Instance\nimport NoCompiler.Rel.Replacement.Mixed.Dead",
    elf_opens: "open NoCompiler NoCompiler.Deployment NoCompiler.Rel NoCompiler.Rel.ReplaceCtxRV64\nopen NoCompiler.Rel.ReplaceMixed NoCompiler.Rel.ReplaceMixedElf",
    cfi_imports: "\nimport NoCompiler.Rel.Replacement.Mixed.Instance",
    cfi_opens: "open NoCompiler NoCompiler.Deployment NoCompiler.Rel NoCompiler.Rel.ReplaceCtxRV64\nopen NoCompiler.Rel.ReplaceMixed NoCompiler.Rel.ReplaceMixedElf",
    hyps_imports: "\nimport NoCompiler.Rel.Replacement.Mixed.Sys\nimport NoCompiler.Rel.Replacement.Mixed.Dead",
    hyps_opens: "open NoCompiler NoCompiler.Deployment NoCompiler.Rel NoCompiler.Rel.ReplaceCtxRV64\nopen NoCompiler.Rel.ReplaceMixed NoCompiler.Rel.ReplaceMixedElf",
    addr_imports: "\nimport NoCompiler.Rel.Replacement.Mixed.Addr",
    addr_opens: "open NoCompiler NoCompiler.Deployment NoCompiler.Rel NoCompiler.Rel.ReplaceCtxRV64\nopen NoCompiler.Rel.ReplaceMixed NoCompiler.Rel.ReplaceMixedElf",
    main_imports: "\nimport NoCompiler.Rel.Replacement.Mixed.Sys\nimport NoCompiler.Rel.Replacement.Mixed.Miss",
    main_opens: "open NoCompiler NoCompiler.Deployment NoCompiler.Rel NoCompiler.Rel.ReplaceCtxRV64\nopen NoCompiler.Rel.ReplaceMixed NoCompiler.Rel.ReplaceMixedElf",
    multi_elf_imports: "import NoCompiler.Rel.Replacement.Mixed.MultiElf
import NoCompiler.Rel.Replacement.Mixed.Instance
import NoCompiler.Rel.Replacement.Mixed.Sys
import NoCompiler.Rel.Replacement.Mixed.Miss",
    multi_elf_opens: "open NoCompiler NoCompiler.Deployment NoCompiler.Rel NoCompiler.Rel.ReplaceCtxRV64\nopen NoCompiler.Rel.ReplaceMixed NoCompiler.Rel.ReplaceMixedElf NoCompiler.Rel.ReplaceMixedMulti",
    no_sys_name: "noEcall",
    agm_pred: "AgM Z l r",
    seg_of_eq_name: "Seg.ofEq",
};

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

    fn lean(&self) -> &'static IsaLean {
        &RV64_LEAN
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
                if (pc - lo) % 4 == 0 {
                    match text.get(pc, 4).filter(|w| w & 3 == 3).and_then(decode) {
                        None => problems.push(format!(
                            "{}: undecodable or compressed word in region (regionOk)",
                            hex(pc)
                        )),
                        Some(Instr::Ecall) => {
                            problems.push(format!("{}: ecall inside the region (noEcall)", hex(pc)))
                        }
                        Some(Instr::Jal(_, o)) => {
                            let t = pc.wrapping_add(o.signed() as u64);
                            if !in_region(t) || (t - lo) % 4 != 0 {
                                problems.push(format!(
                                    "{}: jal target {} leaves region or is misaligned (regionOk)",
                                    hex(pc),
                                    hex(t)
                                ));
                            }
                        }
                        Some(Instr::Branch(_, _, _, o)) => {
                            let t = pc.wrapping_add(o.signed() as u64);
                            if !in_region(t) || (t - lo) % 4 != 0 || !in_region(pc + 4) {
                                problems.push(format!(
                                    "{}: branch leaves region or is misaligned (regionOk)",
                                    hex(pc)
                                ));
                            }
                        }
                        Some(Instr::Jalr(Reg(0), Reg(1), o)) if o.signed() == 0 => {}
                        Some(Instr::Jalr(..)) => problems.push(format!(
                            "{}: non-ret jalr inside the region (regionOk)",
                            hex(pc)
                        )),
                        Some(_) => {
                            if !in_region(pc + 4) {
                                problems.push(format!(
                                    "{}: instruction falls through past region end (regionOk)",
                                    hex(pc)
                                ));
                            }
                        }
                    }
                }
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

    fn dead_regs(
        &self,
        spec: Option<&str>,
        outs: Option<&[u8]>,
    ) -> Result<Option<BTreeSet<u8>>, String> {
        match spec {
            Some(list) => Ok(Some(
                list.split(',')
                    .map(|r| {
                        crate::prove::reg(r.trim())
                            .map_err(|_| format!("--dead-regs: unknown register `{r}`"))
                    })
                    .collect::<Result<_, _>>()?,
            )),
            None => Ok(outs.map(|o| {
                CALLER_SAVED
                    .into_iter()
                    .filter(|r| !o.contains(r))
                    .collect()
            })),
        }
    }

    fn dead_map(
        &self,
        text: &Text,
        rets: &[u64],
        k0: &BTreeSet<u8>,
        lo: u64,
        hi: u64,
    ) -> Option<Vec<(u64, Vec<u8>)>> {
        dead_map_inner(text, rets, k0, lo, hi)
    }

    fn dead_map_x(
        &self,
        text: &Text,
        elf_bytes: &[u8],
        rets: &[u64],
        k0: &BTreeSet<u8>,
        lo: u64,
        hi: u64,
    ) -> Option<(Vec<(u64, Vec<u8>)>, Vec<u64>)> {
        deadx::dead_map_x(text, &deadx::functions(elf_bytes), rets, k0, lo, hi)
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
            "import NoCompiler.Rel.Certificate.InferTyped\nimport NoCompiler.Typed.Checker.Soundness\nset_option maxRecDepth 200000\nset_option maxHeartbeats 0\n\n\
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

    fn sig_pre_thms(&self, cert: &str) -> Result<String, String> {
        let dec = nocompiler_typed::prove::decide_tactic();
        let (_, pres) = split_list(cert, "pre := [", "pre")?;
        let mut t = String::new();
        let mut names = Vec::new();
        for k in 0..pres.len() {
            t += &format!(
                "theorem pre_ok_{k} : (sigEntails fnL.sig pre_{k} || sigEntails fnR.sig pre_{k}) = true := by\n  {dec}\n\n"
            );
            names.push(format!("pre_ok_{k}"));
        }
        let list: Vec<String> = (0..pres.len()).map(|k| format!("pre_{k}")).collect();
        t += &format!(
            "theorem sig_pre : sigPreOk2 fnL.sig fnR.sig cert.pre = true := by\n  unfold sigPreOk2\n  rw [show cert.pre = [{}] from rfl]\n  simp only [List.all_cons, List.all_nil{}{}]\n",
            list.join(", "),
            names.iter().map(|n| format!(", {n}")).collect::<String>(),
            ", Bool.and_true"
        );
        Ok(t)
    }

    fn region_ok_body(&self, sig_pre: &str) -> String {
        let dec = nocompiler_typed::prove::decide_tactic();
        format!(
            "theorem left_ok : fnL.check codeL = true := by {dec}\n\n\
theorem left_leaf : (fnL.check codeL && fnL.callees.isEmpty && !fnL.sig.isPartial &&\n    (cert.uniOkL fnL || (fnR.callees.isEmpty && cert.uniOkWith fnL fnR))) = true := by\n  rw [left_ok]; {dec}\n\n\
theorem right_ok : Typed.Prog.check codeR [] ([] ++ [fnR]) = true := by {dec}\n\n\
theorem rel_ok : checkV codeL (regionDL fnL []) fnL.entry codeR (regionDR fnR []) fnR.entry cert =\n    true := by\n  {dec}\n\n\
{sig_pre}\n\
theorem sig_ok : sigPreOk2 fnL.sig fnR.sig cert.pre = true ∧ sigWeaker fnL.sig fnR.sig = true ∧\n    fnR.sig.memFree = true := by\n  refine ⟨sig_pre, ?_, ?_⟩ <;> {dec}\n\n\
theorem region_ok : regionChecks codeL codeR fnL fnR cert = true := by\n  unfold regionChecks\n  rw [left_leaf, Bool.true_or, right_ok, rel_ok, sig_ok.1, sig_ok.2.1, sig_ok.2.2]\n  rfl"
        )
    }

    fn elf_fetch_before(&self, base: u64, lo: u64) -> String {
        format!(
            "/-- The fetch that straddles the region's start. -/\n\
theorem fetch_before : fetchG getL {} ({} - 2) = fetchG getR {} ({} - 2) := by\n  decide +kernel\n\n",
            hex(base),
            hex(lo),
            hex(base),
            hex(lo)
        )
    }

    fn elf_hfetch_proof(&self, jlo: u64, len: u64) -> String {
        format!(
            "  rw [region_eq] at h; rw [fetchL, fetchR]\n  exact fetchG_eq_outside (JLO := {}) (len := {len}) (by decide) (by decide) (by decide)\n    (by decide) (fun _ hj => getL_getR hj) fetch_before pc h",
            hex(jlo)
        )
    }

    fn elf_invm_expr(&self, _p: &str) -> String {
        "InvM E imgL fullDom (initM elfL inL chL fp) (regionDL fnL []) fnL.entry Z".into()
    }

    fn elf_l4_proof(&self, p: &str, rd_arg: &str) -> String {
        format!(
            "  ⟨imageLoaded_of (img := imgL) fun i hi => byteL i (imgL_size ▸ hi),\n    imageLoaded_of (img := imgR) fun i hi => byteR i (imgR_size ▸ hi),\n    refineMR T {p}.RegionOk.region_ok tab_ok outs_ok zone_ok bindL bindR dom_ok\n      entry_ok hfetch (fun _ _ => fullDom_mem _) (agm_initial h aux entry_eq same_bytes fp)\n      hsafe hterm hcfi hentry {rd_arg} hmiss hsys⟩"
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn cfi_body(
        &self,
        tcs: &[(u64, u64)],
        base: u64,
        t0: u64,
        tsz: u64,
        fsize: u64,
        d: u64,
        _lo: u64,
        _sites_l: &str,
    ) -> String {
        let mut walks = String::new();
        for (i, (a, b)) in tcs.iter().enumerate() {
            let _ = writeln!(
                walks,
                "theorem walk_{i} : walkT (chkLeaf {} {} {} {fsize} D 0 {a2} {b2}) {a2} {b2} {d} origTree 0 0 = true := by\n  decide +kernel\n",
                hex(base),
                hex(t0),
                hex(tsz),
                a2 = hex(*a),
                b2 = hex(*b)
            );
        }
        let _ = writeln!(
            walks,
            "theorem walks (x : Nat) (h1 : {} ≤ x) (h2 : x < {} + {}) : ∃ lo hi, lo ≤ x ∧ x < hi ∧\n    walkT (chkLeaf {} {} {} {fsize} D 0 lo hi) lo hi {d} origTree 0 0 = true := by",
            hex(t0),
            hex(t0),
            hex(tsz),
            hex(base),
            hex(t0),
            hex(tsz)
        );
        pick_chain(&mut walks, tcs, "walk");
        let _ = write!(
            walks,
            "\n\ntheorem getL_tree : getL = treeGet {d} origTree {} {} {fsize} := by\n  funext j; rfl\n\n\
/-- **The strict scan**: no static successor of any pc of the original's text lies in the\n    region. -/\n\
theorem scan_strict (pc : Word) : cfiOk imgL.fetch (regionDL fnL []) 0 pc = true := by\n  \
rw [regD, fetchL, getL_tree]\n  \
exact cfiOk_of_walks (by decide) (by decide) (by decide) (by decide) (by decide) walks pc\n\n\
theorem scan (pc : Word) : cfiOk imgL.fetch (regionDL fnL []) fnL.entry pc = true :=\n  \
cfiOk_strict _ (by rw [regD]; decide) (scan_strict pc)",
            hex(t0),
            hex(tsz)
        );
        walks
    }

    #[allow(clippy::too_many_arguments)]
    fn hyps_body(
        &self,
        p: &str,
        base: u64,
        lo: u64,
        len: u64,
        nw: u64,
        nh: u64,
        sites_l: &str,
        entry: u64,
        free: &str,
        pre_param: &str,
        pre_arg: &str,
    ) -> String {
        format!(
            "/-- The call sites: the `jalr ra` of each `auipc ra` + `jalr ra` pair targeting the entry. -/\n\
def callSites : List Word := {sites_l}\n\n\
theorem fnL_entry : fnL.entry = {lo_h} := by decide +kernel\n\n\
theorem calls_all : callSites.all (callOk (fetchG getL {base_h}) [({lo_h}, {len})]) = true := by\n  \
decide +kernel\n\n\
theorem calls_ok : ∀ pc ∈ callSites, callOk imgL.fetch (regionDL fnL []) pc = true := by\n  \
rw [region_eq, fetchL]; exact List.all_eq_true.mp calls_all\n\n\
theorem region_scan : scan4 (regionOk (fetchG getL {base_h}) [({lo_h}, {len})] {lo_h}) {lo_h} {nw} = true := by\n  \
decide +kernel\n\n\
theorem region_ok' : ∀ pc, (regionDL fnL []).mem pc → (pc - fnL.entry).toNat % 4 = 0 →\n    \
regionOk imgL.fetch (regionDL fnL []) fnL.entry pc = true := by\n  \
rw [region_eq, fetchL, fnL_entry]; exact scan4_region region_scan (by decide)\n\n\
{free}\n\
theorem entry_mem : (regionDL fnL []).mem fnL.entry := by rw [region_eq, fnL_entry]; decide\n\n\
theorem zero_out : ¬ (regionDL fnL []).mem 0 := by rw [region_eq]; decide\n\n\
/-- The process starts outside the region. -/\n\
theorem entry_out : ¬ (regionDL fnL []).mem elfL.entry := by\n  \
rw [region_eq, show elfL.entry = {entry_h} from rfl]; decide\n\n\
theorem init_out {{inL : Linux.Input}} {{chL : LinuxRV64.Choice}} {{fp : NoCompiler.Reg → Word}} :\n    \
EntInv (regionDL fnL []) fnL.entry (initM elfL inL chL fp) :=\n  \
entInv_of_out entry_out\n\n\
/-- **H-entry**, from the checks, the strict scan, H-dyn and the input contracts H-call and\n    H-callsp. -/\n\
theorem entry (E : SysEnv) {{inL : Linux.Input}} {{chL : LinuxRV64.Choice}}\n    \
(fp : NoCompiler.Reg → Word) (T : Typed.TokEnv)\n    \
(hdyn : DynHyp E imgL fullDom (initM elfL inL chL fp) (regionDL fnL []) fnL.entry)\n    \
(hcall : CallHyp E imgL fullDom (initM elfL inL chL fp) (regionDL fnL []) fnL.entry callSites)\n    \
(hsp : CallSpHyp E imgL fullDom (initM elfL inL chL fp) callSites){pre_param} :\n    \
EntryHypM E imgL fullDom (initM elfL inL chL fp) fnL T :=\n  \
entryHyp_of_scanP T (cfiHyp_of_scan {p}.Cfi.scan ({p}.Cfi.atEntry0 inL chL fp) hdyn)\n    \
{p}.Cfi.scan_strict zero_out region_ok' calls_ok {pre_arg} entry_mem init_out hcall hsp\n\n\
theorem noEcall_scan : scan2 (noEcall (fetchG getL {base_h})) {lo_h} {nh} = true := by\n  \
decide +kernel\n\n\
theorem noEcall_ok : ∀ pc, (regionDL fnL []).mem pc → noEcall imgL.fetch pc = true := by\n  \
rw [region_eq, fetchL]\n  \
exact scan2_region noEcall_scan (by decide) (by decide) fun _ => noEcall_fetchG_odd\n\n\
/-- **H-sys**, from environment locality (environment assumption) and the input contract\n    H-sysmiss. -/\n\
theorem sys (E : SysEnv) {{inL : Linux.Input}} {{chL : LinuxRV64.Choice}}\n    \
(fp : NoCompiler.Reg → Word) (hloc : EnvLocal E linuxFoot)\n    \
(hmiss : SysMissHyp E imgL fullDom (initM elfL inL chL fp) linuxFoot Z) :\n    \
SysHypM E imgL imgR fullDom (initM elfL inL chL fp) Z :=\n  \
sysHyp_of_local hloc hmiss noEcall_ok hfetch",
            lo_h = hex(lo),
            base_h = hex(base),
            entry_h = hex(entry),
        )
    }

    fn multi_hfetch_proof(
        &self,
        p1: &str,
        base: u64,
        rs: &[(u64, u64)],
        prevs: &[String],
    ) -> String {
        let win = rs
            .iter()
            .map(|(lo, hi)| format!("({}, {})", hex(lo - base), hi - lo))
            .collect::<Vec<_>>()
            .join(", ");
        let ps = prevs.join(", ");
        let fetch_l = if p1.is_empty() {
            "fetchL".to_owned()
        } else {
            format!("{p1}.Elf.fetchL")
        };
        format!(
            "  rw [{fetch_l}, fetchR]\n  refine fetchG_eq_outside_list (ps := [{ps}]) (by decide) (by decide) (by decide)\n    (win := [{win}]) (by decide) (fun j hj => ?_) ?_ pc h\n  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hj\n    apply getL_getR <;> omega\n  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,\n      implies_true, and_true]\n    all_goals decide +kernel"
        )
    }

    fn straddle_prev(&self, r_lo: u64) -> Option<u64> {
        Some(r_lo.wrapping_sub(2))
    }

    fn cfi_scan_ty(&self, fn_l: &str, _sites: &str) -> String {
        format!("∀ pc, cfiOk imgL.fetch (regionDL {fn_l} []) 0 pc = true")
    }

    fn call_scan_ty(&self, fn_l: &str, sites: &str) -> String {
        format!("∀ pc ∈ {sites}, callOk imgL.fetch (regionDL {fn_l} []) pc = true")
    }

    fn cfi_from_scan(&self, zero_out: &str, hscan_cfi: &str) -> String {
        format!("(fun pc => cfiOk_strict _ {zero_out} ({hscan_cfi} pc))")
    }

    fn entry_from_scan(
        &self,
        hcfi_term: &str,
        hscan_cfi: &str,
        zero_out: &str,
        hscan_reg: &str,
        hscan_calls: &str,
        pre_arg: &str,
        entry_mem: &str,
        init_out: &str,
        hcall: &str,
        hcallsp: &str,
    ) -> String {
        format!(
            "entryHyp_of_scanP T {hcfi_term} {hscan_cfi} {zero_out} {hscan_reg} {hscan_calls} {pre_arg} {entry_mem} {init_out} {hcall} {hcallsp}"
        )
    }

    fn static_succs(&self, text: &Text, pc: u64) -> Option<(u64, Vec<u64>)> {
        match fetch(text, pc)? {
            (4, w) => {
                let mut out = Vec::new();
                // Recognize `auipc rd, hi; jalr rd, rd, lo` static calls.
                if let Some(Instr::Auipc(rd, i)) = decode(w)
                    && rd.0 != 0
                    && let Some(w2) = text.get(pc + 4, 4).filter(|x| x & 3 == 3)
                    && let Some(Instr::Jalr(d2, b2, o2)) = decode(w2)
                    && b2 == rd
                {
                    let target = pc
                        .wrapping_add(upper(i.value) as u64)
                        .wrapping_add(o2.signed() as u64)
                        & !1;
                    out.push(target);
                    if d2.0 != 0 {
                        out.push(pc + 8);
                    }
                    return Some((8, out));
                }
                match decode(w) {
                    Some(Instr::Jal(rd, o)) => {
                        out.push(pc.wrapping_add(o.signed() as u64));
                        if rd.0 != 0 {
                            out.push(pc + 4);
                        }
                    }
                    Some(Instr::Branch(_, _, _, o)) => {
                        out.push(pc + 4);
                        out.push(pc.wrapping_add(o.signed() as u64));
                    }
                    Some(Instr::Jalr(rd, _, _)) => {
                        if rd.0 != 0 {
                            out.push(pc + 4);
                        }
                    }
                    Some(Instr::Ecall) => {
                        out.push(pc + 4);
                    }
                    Some(_) => {
                        out.push(pc + 4);
                    }
                    None => {}
                }
                Some((4, out))
            }
            (2, h) => {
                let mut out = Vec::new();
                if let Some(t) = cjump(h, pc) {
                    out.push(t);
                    // Conditional compressed branches (`c.beqz`/`c.bnez`: op=1, f3=6 or 7) also fall through.
                    if h & 3 == 1 && (h >> 13 == 6 || h >> 13 == 7) {
                        out.push(pc + 2);
                    }
                } else if h != 0 && !(h & 3 == 2 && h >> 13 == 4 && (h >> 2) & 31 == 0) {
                    out.push(pc + 2);
                }
                Some((2, out))
            }
            _ => None,
        }
    }

    fn max_jump_range(&self) -> u64 {
        0x10_0000
    }

    fn encode_jump(&self, from: u64, to: u64) -> Result<Vec<u8>, String> {
        let diff = to as i128 - from as i128;
        if diff % 2 != 0 {
            return Err(format!(
                "RV64 jump target {} from {} is not 2-aligned",
                hex(to),
                hex(from)
            ));
        }
        if !(-(0x10_0000i128)..0x10_0000i128).contains(&diff) {
            return Err(format!(
                "RV64 jump target {} is out of ±1 MiB range from {}",
                hex(to),
                hex(from)
            ));
        }
        let imm = (diff as i32) as u32;
        let b20 = (imm >> 20) & 1;
        let b10_1 = (imm >> 1) & 0x3ff;
        let b11 = (imm >> 11) & 1;
        let b19_12 = (imm >> 12) & 0xff;
        let w = (b20 << 31) | (b10_1 << 21) | (b11 << 20) | (b19_12 << 12) | 0x6f;
        match decode(w) {
            Some(Instr::Jal(Reg(0), o)) if from.wrapping_add(o.signed() as u64) == to => {
                Ok(w.to_le_bytes().to_vec())
            }
            other => Err(format!(
                "internal error: encoded RV64 jump {w:#010x} decoded to {other:?}"
            )),
        }
    }

    fn nop_pad(&self, bytes: u64) -> Result<Vec<u8>, String> {
        if bytes % 2 != 0 {
            return Err(format!("RV64 NOP pad length {bytes} is not 2-aligned"));
        }
        let mut out = Vec::with_capacity(bytes as usize);
        let mut rem = bytes;
        while rem >= 4 {
            out.extend_from_slice(&0x0000_0013u32.to_le_bytes()); // addi x0, x0, 0
            rem -= 4;
        }
        if rem == 2 {
            out.extend_from_slice(&0x0001u16.to_le_bytes()); // c.nop
        }
        Ok(out)
    }

    fn displaced_prefix(
        &self,
        text: &Text,
        slot_lo: u64,
        slot_hi: u64,
        min_bytes: u64,
    ) -> Result<(u64, Vec<u8>), String> {
        let mut pc = slot_lo;
        let mut bytes = Vec::new();
        while pc - slot_lo < min_bytes {
            if pc >= slot_hi {
                return Err(format!(
                    "slot [{}, {}) is too small for hot-patch jump ({min_bytes} bytes)",
                    hex(slot_lo),
                    hex(slot_hi)
                ));
            }
            match fetch(text, pc) {
                Some((4, w)) => {
                    if pc + 4 > slot_hi {
                        return Err(format!("instruction at {} crosses slot end", hex(pc)));
                    }
                    match decode(w) {
                        None => return Err(format!("{}: undecodable displaced word", hex(pc))),
                        Some(
                            Instr::Auipc(..)
                            | Instr::Jal(..)
                            | Instr::Jalr(..)
                            | Instr::Branch(..)
                            | Instr::Ecall,
                        ) => {
                            return Err(format!(
                                "{}: displaced prologue instruction is PC-relative or control-flow",
                                hex(pc)
                            ));
                        }
                        Some(_) => {
                            bytes.extend_from_slice(&w.to_le_bytes());
                            pc += 4;
                        }
                    }
                }
                Some((2, h)) => {
                    if cjump(h, pc).is_some() || (h & 3 == 2 && h >> 13 == 4 && (h >> 2) & 31 == 0)
                    {
                        return Err(format!(
                            "{}: displaced compressed prologue instruction is control-flow",
                            hex(pc)
                        ));
                    }
                    bytes.extend_from_slice(&(h as u16).to_le_bytes());
                    pc += 2;
                }
                _ => return Err(format!("{}: truncated displaced prologue", hex(pc))),
            }
        }
        Ok((pc - slot_lo, bytes))
    }

    fn precheck_placement(&self, text: &Text, place_lo: u64, place_hi: u64) -> Vec<String> {
        let in_place = |x: u64| place_lo <= x && x < place_hi;
        let empty = BTreeSet::new();
        let mut problems = Vec::new();
        for pc in (text.base..text.base + text.size).step_by(2) {
            if in_place(pc) {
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
                    in_place(pc + 4)
                        && !matches!(
                            decode(w),
                            None | Some(Instr::Jal(..) | Instr::Jalr(..) | Instr::Ecall)
                        )
                }
                Some((_, h)) => {
                    in_place(pc + 2)
                        && h != 0
                        && cjump(h, pc).is_none()
                        && !(h & 3 == 2 && h >> 13 == 4 && (h >> 2) & 31 == 0)
                }
                None => false,
            };
            if falls {
                problems.push(format!("{}: falls through into placement", hex(pc)));
            }
            if succ.is_some_and(in_place) {
                problems.push(format!("{}: static jump into placement", hex(pc)));
            }
            if !addr_ok(text, place_lo, &empty, pc) {
                problems.push(format!(
                    "{}: auipc/lui pair may materialize placement",
                    hex(pc)
                ));
            }
        }
        problems
    }

    fn oop_ns(&self) -> &'static str {
        "NoCompiler.Rel.ReplaceMixedOutOfPlaceRV64"
    }

    fn oop_cfi_scan_ty(&self, dom: &str, _fn_l: &str, _sites: &str) -> String {
        format!("∀ pc, cfiOk imgL.fetch ({dom}) 0 pc = true")
    }

    fn oop_call_scan_ty(&self, dom: &str, _fn_l: &str, sites: &str) -> String {
        format!("∀ pc ∈ {sites}, callOk imgL.fetch ({dom}) pc = true")
    }

    fn oop_pre_param(&self, fn_l: &str, _dom: &str, binder: &str) -> String {
        format!("\n    ({binder} : PreHyp E imgL fullDom (initM elfL inL chL fp) {fn_l} T)")
    }

    fn oop_pre_arg(&self, free: bool, free_ok: &str, binder: &str) -> String {
        if free {
            format!("(preHyp_of_free {free_ok})")
        } else {
            binder.to_owned()
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn oop_inv_term(
        &self,
        disj: &str,
        ent_mem: &str,
        hcfi: &str,
        hscan_cfi: &str,
        zero_out: &str,
        hscan_reg: &str,
        hscan_calls: &str,
        entry_out: &str,
        hcall: &str,
        hcallsp: &str,
        reach: &str,
    ) -> String {
        format!(
            "NoCompiler.Rel.ReplaceMixedOutOfPlaceRV64.entInvOOP_reached {disj} {ent_mem} {hcfi} {hscan_cfi} {zero_out} {hscan_reg} {hscan_calls} {entry_out} {hcall} {hcallsp} {reach}"
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn oop_entry_term(
        &self,
        disj: &str,
        ent_mem: &str,
        hcfi: &str,
        hscan_cfi: &str,
        zero_out: &str,
        hscan_reg: &str,
        hscan_calls: &str,
        pre_arg: &str,
        entry_out: &str,
        hcall: &str,
        hcallsp: &str,
    ) -> String {
        format!(
            "NoCompiler.Rel.ReplaceMixedOutOfPlaceRV64.entryHypOOP_of_scanP T {disj} {ent_mem} {hcfi} {hscan_cfi} {zero_out} {hscan_reg} {hscan_calls} {pre_arg} {entry_out} {hcall} {hcallsp}"
        )
    }

    fn live_pred(&self) -> &'static str {
        "live"
    }

    fn pc_of(&self) -> &'static str {
        "l.integer.pc"
    }
}
