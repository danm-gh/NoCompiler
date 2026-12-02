//! Just enough of an ELF64 little-endian relocatable object: sections, symbols and the
//! RELA relocations of each section, with their raw numbers. The toolkit's loader
//! (`nocompiler-format`) applies relocations to give a picture of the program; here the
//! relocations themselves are the subject, so they are read as they are.

/// `e_machine` values.
pub const EM_RISCV: u16 = 243;
pub const EM_AARCH64: u16 = 183;

pub const SHT_NOBITS: u32 = 8;
const SHT_SYMTAB: u32 = 2;
const SHT_RELA: u32 = 4;
const SHT_REL: u32 = 9;
pub const SHF_WRITE: u64 = 1;
pub const SHF_ALLOC: u64 = 2;
pub const SHF_EXECINSTR: u64 = 4;
const SHF_MERGE: u64 = 0x10;
const SHF_STRINGS: u64 = 0x20;
const STT_SECTION: u8 = 3;
const SHN_UNDEF: u16 = 0;
const SHN_LORESERVE: u16 = 0xff00;

#[derive(Debug, Clone)]
pub struct Section {
    pub name: String,
    pub ty: u32,
    pub flags: u64,
    pub offset: usize,
    pub size: u64,
    pub align: u64,
    pub entsize: u64,
}

#[derive(Debug, Clone)]
pub struct Symbol {
    /// The name; a section symbol is named after its section, as objdump shows it.
    pub name: String,
    pub value: u64,
    pub size: u64,
    /// The defining section, `None` when undefined or absolute.
    pub section: Option<usize>,
    pub is_section: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Reloc {
    pub offset: u64,
    pub ty: u32,
    /// Index into `Object::symbols`.
    pub symbol: usize,
    pub addend: i64,
}

pub struct Object<'a> {
    data: &'a [u8],
    pub machine: u16,
    pub sections: Vec<Section>,
    pub symbols: Vec<Symbol>,
    /// Relocations by the index of the section they apply to.
    pub relocs: Vec<Vec<Reloc>>,
}

fn get<const N: usize>(d: &[u8], o: usize) -> Result<[u8; N], String> {
    o.checked_add(N)
        .and_then(|end| d.get(o..end))
        .map(|s| s.try_into().unwrap())
        .ok_or_else(|| format!("truncated ELF file (offset {o:#x})"))
}
fn u16_at(d: &[u8], o: usize) -> Result<u16, String> {
    get::<2>(d, o).map(u16::from_le_bytes)
}
fn u32_at(d: &[u8], o: usize) -> Result<u32, String> {
    get::<4>(d, o).map(u32::from_le_bytes)
}
fn u64_at(d: &[u8], o: usize) -> Result<u64, String> {
    get::<8>(d, o).map(u64::from_le_bytes)
}
fn cstr(d: &[u8], o: usize) -> Result<String, String> {
    let rest = d.get(o..).ok_or("string table offset out of range")?;
    let end = rest
        .iter()
        .position(|&b| b == 0)
        .ok_or("unterminated name")?;
    Ok(String::from_utf8_lossy(&rest[..end]).into_owned())
}

impl<'a> Object<'a> {
    pub fn parse(data: &'a [u8]) -> Result<Self, String> {
        if data.get(..4) != Some(b"\x7fELF".as_slice()) {
            return Err("not an ELF file".into());
        }
        if data.get(4) != Some(&2) || data.get(5) != Some(&1) {
            return Err("not a 64-bit little-endian ELF file".into());
        }
        if u16_at(data, 16)? != 1 {
            return Err("not a relocatable object (ET_REL); give the .o the compiler wrote".into());
        }
        let machine = u16_at(data, 18)?;
        let shoff = usize::try_from(u64_at(data, 0x28)?).map_err(|e| e.to_string())?;
        let shentsize = usize::from(u16_at(data, 0x3a)?);
        let shnum = usize::from(u16_at(data, 0x3c)?);
        let shstrndx = usize::from(u16_at(data, 0x3e)?);
        if shentsize < 64 {
            return Err("unexpected section header size".into());
        }
        let header = |i: usize| shoff + i * shentsize;
        let names_off =
            usize::try_from(u64_at(data, header(shstrndx) + 24)?).map_err(|e| e.to_string())?;
        let mut sections = Vec::with_capacity(shnum);
        let mut links = Vec::with_capacity(shnum);
        for i in 0..shnum {
            let h = header(i);
            let name = cstr(data, names_off + u32_at(data, h)? as usize)?;
            sections.push(Section {
                name,
                ty: u32_at(data, h + 4)?,
                flags: u64_at(data, h + 8)?,
                offset: usize::try_from(u64_at(data, h + 24)?).map_err(|e| e.to_string())?,
                size: u64_at(data, h + 32)?,
                align: u64_at(data, h + 48)?,
                entsize: u64_at(data, h + 56)?,
            });
            links.push((
                u32_at(data, h + 40)? as usize,
                u32_at(data, h + 44)? as usize,
            ));
        }
        let mut symbols = vec![];
        if let Some(si) = sections.iter().position(|s| s.ty == SHT_SYMTAB) {
            let strtab = sections
                .get(links[si].0)
                .ok_or("symbol table without a string table")?
                .offset;
            let s = &sections[si];
            for k in 0..(s.size as usize / 24) {
                let o = s.offset + k * 24;
                let info = *data.get(o + 4).ok_or("truncated symbol table")?;
                let shndx = u16_at(data, o + 6)?;
                let section =
                    (shndx != SHN_UNDEF && shndx < SHN_LORESERVE).then_some(usize::from(shndx));
                let is_section = info & 0xf == STT_SECTION;
                let name = match (is_section, section) {
                    (true, Some(i)) => sections.get(i).map(|s| s.name.clone()).unwrap_or_default(),
                    _ => cstr(data, strtab + u32_at(data, o)? as usize)?,
                };
                symbols.push(Symbol {
                    name,
                    value: u64_at(data, o + 8)?,
                    size: u64_at(data, o + 16)?,
                    section,
                    is_section,
                });
            }
        }
        let mut relocs = vec![vec![]; sections.len()];
        for (i, s) in sections.iter().enumerate() {
            if s.ty == SHT_REL {
                return Err(format!(
                    "{}: REL relocations are not supported (only RELA)",
                    s.name
                ));
            }
            if s.ty != SHT_RELA {
                continue;
            }
            let target = links[i].1;
            for k in 0..(s.size as usize / 24) {
                let o = s.offset + k * 24;
                let info = u64_at(data, o + 8)?;
                let symbol = (info >> 32) as usize;
                if symbol >= symbols.len() {
                    return Err(format!("{}: relocation names symbol {symbol}", s.name));
                }
                relocs
                    .get_mut(target)
                    .ok_or("relocation section for a missing section")?
                    .push(Reloc {
                        offset: u64_at(data, o)?,
                        ty: info as u32,
                        symbol,
                        addend: u64_at(data, o + 16)? as i64,
                    });
            }
        }
        Ok(Object {
            data,
            machine,
            sections,
            symbols,
            relocs,
        })
    }

    /// The bytes of a section (empty for NOBITS).
    pub fn bytes(&self, i: usize) -> &'a [u8] {
        let s = &self.sections[i];
        if s.ty == SHT_NOBITS {
            return &[];
        }
        self.data
            .get(s.offset..s.offset + s.size as usize)
            .unwrap_or_default()
    }

    /// A defined, non-section symbol by name.
    pub fn defined(&self, name: &str) -> Option<&Symbol> {
        self.symbols
            .iter()
            .find(|s| !s.is_section && s.section.is_some() && s.name == name)
    }

    pub fn section_index(&self, name: &str) -> Option<usize> {
        self.sections.iter().position(|s| s.name == name)
    }
}

/// The `.section NAME,FLAGS` operand that recreates a data section: its flags, type and,
/// for a mergeable section, its entry size.
pub fn section_flags(s: &Section) -> String {
    let mut f = String::new();
    for (bit, c) in [
        (SHF_ALLOC, 'a'),
        (SHF_WRITE, 'w'),
        (SHF_EXECINSTR, 'x'),
        (SHF_MERGE, 'M'),
        (SHF_STRINGS, 'S'),
    ] {
        if s.flags & bit != 0 {
            f.push(c);
        }
    }
    let ty = if s.ty == SHT_NOBITS {
        "@nobits"
    } else {
        "@progbits"
    };
    if s.flags & SHF_MERGE != 0 {
        format!("\"{f}\",{ty},{}", s.entsize)
    } else {
        format!("\"{f}\",{ty}")
    }
}

/// The name of a relocation type, as llvm-objdump spells it.
pub fn reloc_name(machine: u16, ty: u32) -> String {
    let name = match (machine, ty) {
        (EM_RISCV, 1) => "R_RISCV_32",
        (EM_RISCV, 2) => "R_RISCV_64",
        (EM_RISCV, 16) => "R_RISCV_BRANCH",
        (EM_RISCV, 17) => "R_RISCV_JAL",
        (EM_RISCV, 18) => "R_RISCV_CALL",
        (EM_RISCV, 19) => "R_RISCV_CALL_PLT",
        (EM_RISCV, 23) => "R_RISCV_PCREL_HI20",
        (EM_RISCV, 24) => "R_RISCV_PCREL_LO12_I",
        (EM_RISCV, 25) => "R_RISCV_PCREL_LO12_S",
        (EM_RISCV, 26) => "R_RISCV_HI20",
        (EM_RISCV, 27) => "R_RISCV_LO12_I",
        (EM_RISCV, 28) => "R_RISCV_LO12_S",
        (EM_RISCV, 51) => "R_RISCV_RELAX",
        (EM_AARCH64, 257) => "R_AARCH64_ABS64",
        (EM_AARCH64, 258) => "R_AARCH64_ABS32",
        (EM_AARCH64, 275) => "R_AARCH64_ADR_PREL_PG_HI21",
        (EM_AARCH64, 277) => "R_AARCH64_ADD_ABS_LO12_NC",
        (EM_AARCH64, 278) => "R_AARCH64_LDST8_ABS_LO12_NC",
        (EM_AARCH64, 279) => "R_AARCH64_TSTBR14",
        (EM_AARCH64, 280) => "R_AARCH64_CONDBR19",
        (EM_AARCH64, 282) => "R_AARCH64_JUMP26",
        (EM_AARCH64, 283) => "R_AARCH64_CALL26",
        (EM_AARCH64, 284) => "R_AARCH64_LDST16_ABS_LO12_NC",
        (EM_AARCH64, 285) => "R_AARCH64_LDST32_ABS_LO12_NC",
        (EM_AARCH64, 286) => "R_AARCH64_LDST64_ABS_LO12_NC",
        (EM_AARCH64, 299) => "R_AARCH64_LDST128_ABS_LO12_NC",
        _ => return format!("relocation type {ty}"),
    };
    name.into()
}
