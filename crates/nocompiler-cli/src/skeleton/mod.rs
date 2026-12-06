//! `nocompiler typed skeleton | annotate | verify-text`: compiled code as assembly text that
//! re-assembles to the same bytes, `#:` annotations added to it from a spec file, and the
//! check that an annotated file is still exactly that code (docs/reference/cli.md).
//!
//! The text comes from the repository's decoders: `nocompiler-rv` for RISC-V (llvm-objdump's
//! `-M no-aliases` spelling) and `nocompiler-arch` for AArch64 (its LLVM spelling). The
//! relocations come from the object itself. Re-assembly in `verify-text` uses clang's
//! integrated assembler, as `safe prove` does.

pub mod annotate;
pub mod cli;
pub mod elf;
pub mod verify;

use elf::{EM_AARCH64, EM_RISCV, Object, SHT_NOBITS};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;

/// The instruction sets a skeleton can be written for.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Isa {
    Riscv64,
    Aarch64,
}

impl Isa {
    pub fn parse(s: &str) -> Option<Isa> {
        match s {
            "riscv64" => Some(Isa::Riscv64),
            "aarch64" => Some(Isa::Aarch64),
            _ => None,
        }
    }
    pub fn of_machine(machine: u16) -> Option<Isa> {
        match machine {
            EM_RISCV => Some(Isa::Riscv64),
            EM_AARCH64 => Some(Isa::Aarch64),
            _ => None,
        }
    }
    pub fn name(self) -> &'static str {
        match self {
            Isa::Riscv64 => "riscv64",
            Isa::Aarch64 => "aarch64",
        }
    }
}

/// One function of an object: its bytes and the relocations that apply to them, with
/// offsets from the function's first byte.
pub struct Function<'a> {
    pub name: String,
    pub bytes: &'a [u8],
    pub relocs: Vec<elf::Reloc>,
    section: usize,
    start: u64,
}

/// The function `name` of `obj`: its symbol's range (the rest of the section when the
/// symbol has no size).
pub fn function<'a>(obj: &Object<'a>, name: &str) -> Result<Function<'a>, String> {
    let sym = obj
        .defined(name)
        .ok_or_else(|| format!("no defined symbol `{name}` in the object"))?;
    let section = sym.section.unwrap_or_default();
    let all = obj.bytes(section);
    let start = sym.value;
    let size = if sym.size == 0 {
        (all.len() as u64).saturating_sub(start)
    } else {
        sym.size
    };
    let end = start
        .checked_add(size)
        .ok_or_else(|| format!("`{name}` lies outside its section"))?;
    let bytes = all
        .get(start as usize..end as usize)
        .ok_or_else(|| format!("`{name}` lies outside its section"))?;
    if bytes.len() % 4 != 0 {
        return Err(format!(
            "`{name}` is {} bytes, not a whole number of 4-byte instructions",
            bytes.len()
        ));
    }
    let relocs = obj.relocs[section]
        .iter()
        .filter(|r| r.offset >= start && r.offset < end)
        .map(|r| elf::Reloc {
            offset: r.offset - start,
            ..r.clone()
        })
        .collect();
    Ok(Function {
        name: name.to_owned(),
        bytes,
        relocs,
        section,
        start,
    })
}

fn words(bytes: &[u8]) -> impl Iterator<Item = (u64, u32)> + '_ {
    bytes
        .chunks_exact(4)
        .enumerate()
        .map(|(i, w)| (4 * i as u64, u32::from_le_bytes(w.try_into().unwrap())))
}

/// The skeleton of `name` in `obj`.
pub fn skeleton(obj: &Object, name: &str, isa: Isa) -> Result<String, String> {
    let f = function(obj, name)?;
    match isa {
        Isa::Riscv64 => riscv(obj, &f),
        Isa::Aarch64 => aarch64(obj, &f),
    }
}

fn header(sym: &str) -> Vec<String> {
    vec![
        format!("\t.section .text.{sym},\"ax\",@progbits"),
        format!("\t.globl {sym}"),
        "\t.p2align 2".into(),
        format!("\t.type {sym},@function"),
        format!("{sym}:"),
    ]
}

fn symbol_text(obj: &Object, r: &elf::Reloc) -> String {
    let name = &obj.symbols[r.symbol].name;
    match r.addend {
        0 => name.clone(),
        a if a > 0 => format!("{name}+{a:#x}"),
        a => format!("{name}-{:#x}", a.unsigned_abs()),
    }
}

// RISC-V relocation types the skeleton writes through symbols.
const R_RISCV_BRANCH: u32 = 16;
const R_RISCV_JAL: u32 = 17;
const R_RISCV_CALL: u32 = 18;
const R_RISCV_CALL_PLT: u32 = 19;
const R_RISCV_PCREL_HI20: u32 = 23;
const R_RISCV_PCREL_LO12_I: u32 = 24;
const R_RISCV_PCREL_LO12_S: u32 = 25;
const R_RISCV_RELAX: u32 = 51;

fn is_riscv_pcrel_lo(r: &elf::Reloc) -> bool {
    matches!(r.ty, R_RISCV_PCREL_LO12_I | R_RISCV_PCREL_LO12_S)
}

/// LO12 names the address of the HI20 relocation in this section. Normalize
/// that anchor to a function-relative offset so local names and section placement
/// can change between the original and reassembled objects.
fn riscv_pcrel_anchor(obj: &Object, f: &Function, r: &elf::Reloc) -> Result<u64, String> {
    let anchor = &obj.symbols[r.symbol];
    let error = |reason: &str| {
        format!(
            "{}+{:#x}: {} anchor `{}` (addend {}): {reason}",
            f.name,
            r.offset,
            elf::reloc_name(EM_RISCV, r.ty),
            anchor.name,
            r.addend
        )
    };
    if anchor.section != Some(f.section) {
        return Err(error("does not refer to the function's section"));
    }
    let off = anchor
        .value
        .checked_add_signed(r.addend)
        .and_then(|addr| addr.checked_sub(f.start))
        .filter(|&off| off < f.bytes.len() as u64 && off % 4 == 0)
        .ok_or_else(|| error("does not refer to an instruction in the function"))?;
    let mut hi = f
        .relocs
        .iter()
        .filter(|h| h.offset == off && h.ty != R_RISCV_RELAX);
    if !matches!(hi.next(), Some(h) if h.ty == R_RISCV_PCREL_HI20) || hi.next().is_some() {
        return Err(error("does not identify a unique PCREL_HI20 relocation"));
    }
    Ok(off)
}

/// RISC-V: llvm-objdump's `-M no-aliases` text; `call`/`tail` for an R_RISCV_CALL pair;
/// `%pcrel_hi`/`%pcrel_lo` through a `.Lpcrel_<offset>` label at each `auipc`; the data
/// sections of the referenced local symbols copied after the function. Each line ends in
/// `# <offset>: <word>`.
fn riscv(obj: &Object, f: &Function) -> Result<String, String> {
    use nocompiler_rv::isa::{Instr, decode};
    let sym = &f.name;
    let relocs: BTreeMap<u64, &elf::Reloc> = f
        .relocs
        .iter()
        .filter(|r| r.ty != R_RISCV_RELAX)
        .map(|r| (r.offset, r))
        .collect();
    let mut insns = vec![];
    for (off, w) in words(f.bytes) {
        let i = decode(w).ok_or_else(|| {
            format!("{sym}+{off:#x}: {w:08x} is not an instruction of RV64IM+Zba+Zbb")
        })?;
        insns.push((off, w, i));
    }
    let target = |off: u64, i: &Instr| match *i {
        Instr::Jal(_, imm) | Instr::Branch(_, _, _, imm) => {
            Some(off.wrapping_add(imm.signed() as u64))
        }
        _ => None,
    };
    let end = f.bytes.len() as u64;
    let mut targets = BTreeSet::new();
    for (off, _, i) in &insns {
        if let Some(t) = target(*off, i)
            && !relocs.contains_key(off)
        {
            if t >= end || t % 4 != 0 {
                return Err(format!(
                    "{sym}+{off:#x}: a jump to {t:#x}, outside the function, without a relocation"
                ));
            }
            targets.insert(t);
        }
    }
    let label = |t: u64| format!(".L{sym}_{t:x}");
    let mut data = BTreeSet::new();
    let mut out = header(sym);
    let mut k = 0;
    while k < insns.len() {
        let (off, w, i) = &insns[k];
        let (off, w) = (*off, *w);
        if targets.contains(&off) {
            out.push(format!("{}:", label(off)));
        }
        let asm = i.asm(off);
        let (mn, ops) = asm.split_once(' ').unwrap_or((asm.as_str(), ""));
        let line = |text: String| format!("\t{mn}\t{text:<24}# {off:x}: {w:08x}");
        match relocs.get(&off) {
            Some(r) if matches!(r.ty, R_RISCV_CALL | R_RISCV_CALL_PLT) => {
                let Some((_, w2, Instr::Jalr(rd, _, _))) = insns.get(k + 1) else {
                    return Err(format!("{sym}+{off:#x}: R_RISCV_CALL without its jalr"));
                };
                let pseudo = if rd.to_string() == "ra" {
                    "call"
                } else {
                    "tail"
                };
                out.push(format!(
                    "\t{pseudo}\t{:<24}# {off:x}: {w:08x} {w2:08x}",
                    symbol_text(obj, r)
                ));
                k += 2;
                continue;
            }
            Some(r) if r.ty == R_RISCV_PCREL_HI20 => {
                let Instr::Auipc(rd, _) = i else {
                    return Err(format!("{sym}+{off:#x}: PCREL_HI20 without its auipc"));
                };
                out.push(format!(".Lpcrel_{off:x}:"));
                out.push(line(format!("{rd}, %pcrel_hi({})", symbol_text(obj, r))));
                data.insert(r.symbol);
            }
            Some(r) if is_riscv_pcrel_lo(r) => {
                let hi = riscv_pcrel_anchor(obj, f, r)?;
                let lo = format!("%pcrel_lo(.Lpcrel_{hi:x})");
                let ops = match ops.rfind('(') {
                    // `rd, imm(rs1)`
                    Some(p) if ops.ends_with(')') => {
                        let head = &ops[..p];
                        let cut = head.rfind(' ').map_or(0, |c| c + 1);
                        format!("{}{lo}{}", &head[..cut], &ops[p..])
                    }
                    // `rd, rs1, imm`
                    _ => match ops.rfind(", ") {
                        Some(c) => format!("{}, {lo}", &ops[..c]),
                        None => {
                            return Err(format!("{sym}+{off:#x}: unexpected %pcrel_lo operand"));
                        }
                    },
                };
                out.push(line(ops));
            }
            Some(r) if matches!(r.ty, R_RISCV_BRANCH | R_RISCV_JAL) => {
                let c = ops.rfind(' ').map_or(0, |c| c + 1);
                out.push(line(format!("{}{}", &ops[..c], symbol_text(obj, r))));
            }
            Some(r) => {
                return Err(format!(
                    "{sym}+{off:#x}: {} is not supported",
                    elf::reloc_name(obj.machine, r.ty)
                ));
            }
            None => {
                let ops = match target(off, i) {
                    Some(t) => {
                        let c = ops.rfind(' ').map_or(0, |c| c + 1);
                        format!("{}{}", &ops[..c], label(t))
                    }
                    None => ops.to_owned(),
                };
                out.push(line(ops));
            }
        }
        k += 1;
    }
    out.push(format!("\t.size {sym}, .-{sym}"));
    // The data sections holding the referenced local symbols, with their labels.
    let referenced: BTreeSet<&str> = data.iter().map(|&s| obj.symbols[s].name.as_str()).collect();
    let mut by_section: BTreeMap<usize, BTreeMap<u64, &str>> = BTreeMap::new();
    for s in &obj.symbols {
        if let Some(si) = s.section
            && !s.is_section
            && referenced.contains(s.name.as_str())
        {
            by_section.entry(si).or_default().insert(s.value, &s.name);
        }
    }
    for (si, labels) in by_section {
        let sec = &obj.sections[si];
        out.push(String::new());
        if sec.ty == SHT_NOBITS {
            out.push(format!(
                "\t.section {},{}",
                sec.name,
                elf::section_flags(sec)
            ));
            for o in 0..sec.size {
                if let Some(l) = labels.get(&o) {
                    out.push(format!("{l}:"));
                }
                out.push("\t.zero\t1".into());
            }
            continue;
        }
        let raw = obj.bytes(si);
        out.push(format!(
            "\t.section {},{}",
            sec.name,
            elf::section_flags(sec)
        ));
        let whole = raw.len() % 8 == 0;
        out.push(if whole {
            "\t.p2align 3".into()
        } else {
            String::new()
        });
        let step = if whole && labels.keys().all(|o| o % 8 == 0) {
            8
        } else {
            1
        };
        for o in (0..raw.len()).step_by(step) {
            if let Some(l) = labels.get(&(o as u64)) {
                out.push(format!("{l}:"));
            }
            if step == 8 {
                let v = u64::from_le_bytes(raw[o..o + 8].try_into().unwrap());
                out.push(format!("\t.quad\t{v:#018x}"));
            } else {
                out.push(format!("\t.byte\t{:#04x}", raw[o]));
            }
        }
    }
    Ok(out.join("\n") + "\n")
}

// AArch64 relocation types the skeleton writes through symbols.
const R_AARCH64_ADR_PREL_PG_HI21: u32 = 275;
const R_AARCH64_ADD_ABS_LO12_NC: u32 = 277;
const R_AARCH64_JUMP26: u32 = 282;
const R_AARCH64_CALL26: u32 = 283;
const R_AARCH64_LDST: [u32; 5] = [278, 284, 285, 286, 299];

/// The label for a local data section `.rodata.X` / `.data.X` / `.bss.X` (dots made `_`),
/// which the skeleton defines in its copy of the section.
fn data_label(section: &str) -> Option<String> {
    let rest = [".rodata.", ".data.", ".bss."]
        .iter()
        .find_map(|p| section.strip_prefix(p))?;
    (!rest.is_empty()
        && rest
            .chars()
            .all(|c| c.is_ascii_alphanumeric() || c == '_' || c == '.'))
    .then(|| rest.replace('.', "_"))
}

/// `[base]` or `[base, #imm]` with the offset replaced by `:lo12:sym`.
fn lo12_mem(text: &str, sym: &str) -> String {
    let mut out = String::new();
    let mut rest = text;
    while let Some(open) = rest.find('[') {
        out.push_str(&rest[..=open]);
        rest = &rest[open + 1..];
        let Some(close) = rest.find(']') else { break };
        let inner = &rest[..close];
        let (base, disp) = inner.split_once(", ").unwrap_or((inner, ""));
        let plain =
            |s: &str| !s.is_empty() && s.chars().all(|c| c.is_ascii_alphanumeric() || c == '_');
        let imm = disp.is_empty()
            || disp
                .strip_prefix('#')
                .is_some_and(|d| !d.is_empty() && d.chars().all(|c| c.is_ascii_digit()));
        if plain(base) && imm {
            let _ = write!(out, "{base}, :lo12:{sym}");
        } else {
            out.push_str(inner);
        }
        rest = &rest[close..];
    }
    out.push_str(rest);
    out
}

/// AArch64: LLVM's spelling; `bl sym`/`b sym` for CALL26/JUMP26; `sym` and `:lo12:sym` for
/// ADR_PREL_PG_HI21 and the *_ABS_LO12_NC kinds; a reference to a local data section through
/// a label in a copy of that section after the function. Each line ends in
/// `// <offset>: <word>`.
fn aarch64(obj: &Object, f: &Function) -> Result<String, String> {
    use nocompiler_arch::aarch64::{decode_word, text};
    use nocompiler_arch::insn::Operand;
    use nocompiler_core::Addr;
    let sym = &f.name;
    let style = text::Style {
        llvm: true,
        ..Default::default()
    };
    let relocs: BTreeMap<u64, &elf::Reloc> = f.relocs.iter().map(|r| (r.offset, r)).collect();
    let mut insns = vec![];
    for (off, w) in words(f.bytes) {
        let i = decode_word(w, Addr(off)).ok_or_else(|| {
            format!("{sym}+{off:#x}: {w:08x} is not a decoded AArch64 instruction")
        })?;
        let target = i.operands().iter().find_map(|o| match o {
            Operand::Addr(a) => Some(a.get()),
            _ => None,
        });
        insns.push((off, w, text::format(&i, style), target));
    }
    let end = f.bytes.len() as u64;
    let mut targets = BTreeSet::new();
    for (off, _, _, t) in &insns {
        if let Some(t) = *t
            && !relocs.contains_key(off)
        {
            if t >= end || t % 4 != 0 {
                return Err(format!(
                    "{sym}+{off:#x}: a reference to {t:#x}, outside the function, without a relocation"
                ));
            }
            targets.insert(t);
        }
    }
    let mut data: Vec<(usize, String)> = vec![];
    let mut out = header(sym);
    for (off, w, text, t) in &insns {
        let off = *off;
        if targets.contains(&off) {
            out.push(format!(".Lo{off:x}:"));
        }
        let (mn, ops) = text.split_once('\t').unwrap_or((text.as_str(), ""));
        let line = match relocs.get(&off) {
            Some(r) => {
                let s = &obj.symbols[r.symbol];
                let name = match s.section.filter(|_| s.is_section) {
                    Some(si) => match data_label(&s.name) {
                        Some(label) => {
                            if !data.iter().any(|(d, _)| *d == si) {
                                data.push((si, label.clone()));
                            }
                            label
                        }
                        None => s.name.clone(),
                    },
                    None => s.name.clone(),
                };
                let name = match r.addend {
                    0 => name,
                    a if a > 0 => format!("{name}+{a}"),
                    a => format!("{name}-{}", a.unsigned_abs()),
                };
                let operands: Vec<&str> = ops.split(", ").collect();
                match r.ty {
                    R_AARCH64_CALL26 | R_AARCH64_JUMP26 => format!("{mn}\t{name}"),
                    R_AARCH64_ADR_PREL_PG_HI21 => format!("{mn}\t{}, {name}", operands[0]),
                    R_AARCH64_ADD_ABS_LO12_NC if operands.len() >= 2 => {
                        format!("{mn}\t{}, {}, :lo12:{name}", operands[0], operands[1])
                    }
                    ty if R_AARCH64_LDST.contains(&ty) => lo12_mem(text, &name),
                    ty => {
                        return Err(format!(
                            "{sym}+{off:#x}: {} is not supported",
                            elf::reloc_name(obj.machine, ty)
                        ));
                    }
                }
            }
            None => match t {
                Some(t) => {
                    let hex = format!("0x{t:x}");
                    let mut s = String::new();
                    let mut rest = text.as_str();
                    while let Some(p) = rest.find(&hex) {
                        let whole = !rest[..p].ends_with('#')
                            && !rest[p + hex.len()..].starts_with(|c: char| c.is_ascii_hexdigit());
                        s.push_str(&rest[..p]);
                        s.push_str(if whole { "" } else { &hex });
                        if whole {
                            let _ = write!(s, ".Lo{t:x}");
                        }
                        rest = &rest[p + hex.len()..];
                    }
                    s + rest
                }
                None => text.clone(),
            },
        };
        out.push(format!("\t{line:<40}// {off:x}: {w:08x}"));
    }
    out.push(format!("\t.size {sym}, .-{sym}"));
    // The copies of the data sections the function refers to.
    for (si, label) in data {
        let sec = &obj.sections[si];
        let flags = elf::section_flags(sec);
        let p2 = 63 - sec.align.max(1).leading_zeros();
        out.push(format!("\t.section {},{flags}", sec.name));
        out.push(format!("\t.p2align {p2}"));
        out.push(format!("\t.type {label},@object"));
        out.push(format!("{label}:"));
        if sec.ty == SHT_NOBITS {
            out.push(format!("\t.zero {}", sec.size));
        } else {
            for chunk in obj.bytes(si).chunks(16) {
                let bytes: Vec<String> = chunk.iter().map(u8::to_string).collect();
                out.push(format!("\t.byte {}", bytes.join(", ")));
            }
        }
        out.push(format!("\t.size {label}, {}", sec.size));
    }
    Ok(out.join("\n") + "\n")
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn lo12_operands() {
        assert_eq!(lo12_mem("ldr\tx0, [x8]", "t"), "ldr\tx0, [x8, :lo12:t]");
        assert_eq!(
            lo12_mem("ldrb\tw0, [x8, #16]", "t"),
            "ldrb\tw0, [x8, :lo12:t]"
        );
        assert_eq!(lo12_mem("ldr\tx0, [x8, x9]", "t"), "ldr\tx0, [x8, x9]");
    }

    #[test]
    fn data_labels() {
        assert_eq!(data_label(".rodata.digits").as_deref(), Some("digits"));
        assert_eq!(data_label(".bss.l64a.s").as_deref(), Some("l64a_s"));
        assert_eq!(data_label(".rodata"), None);
        assert_eq!(data_label(".text.f"), None);
    }
}
