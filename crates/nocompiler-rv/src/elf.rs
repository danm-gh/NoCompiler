//! A minimal ELF64 little-endian reader: section headers, section names and
//! the symbol table. That is all the profile tooling needs, and reading only
//! that keeps the reader short enough to review against the gABI.
//!
//! Every offset and size is bounds-checked; a malformed file is an error, not
//! a panic.

use std::fmt;

#[derive(Debug)]
pub struct Error(pub String);

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.0)
    }
}

impl std::error::Error for Error {}

fn err<T>(m: impl Into<String>) -> Result<T, Error> {
    Err(Error(m.into()))
}

pub const EM_RISCV: u16 = 243;
pub const SHT_PROGBITS: u32 = 1;
pub const SHT_SYMTAB: u32 = 2;
pub const SHT_NOBITS: u32 = 8;
pub const SHF_WRITE: u64 = 1;
pub const SHF_ALLOC: u64 = 2;
pub const SHF_EXECINSTR: u64 = 4;
pub const STT_FUNC: u8 = 2;

#[derive(Debug, Clone)]
pub struct Section {
    pub name: String,
    pub kind: u32,
    pub flags: u64,
    pub addr: u64,
    pub offset: u64,
    pub size: u64,
    pub link: u32,
    pub entsize: u64,
    /// sh_addralign.
    pub align: u64,
}

#[derive(Debug, Clone)]
pub struct Symbol {
    pub name: String,
    pub value: u64,
    pub size: u64,
    pub kind: u8,
    pub shndx: u16,
}

#[derive(Debug)]
pub struct Elf<'a> {
    pub data: &'a [u8],
    pub machine: u16,
    pub entry: u64,
    /// ELF header `e_flags`; for RISC-V, bit 0 is RVC (compressed code).
    pub flags: u32,
    pub sections: Vec<Section>,
    pub symbols: Vec<Symbol>,
}

fn u16_at(d: &[u8], o: usize) -> Result<u16, Error> {
    d.get(o..o + 2)
        .map(|b| u16::from_le_bytes([b[0], b[1]]))
        .ok_or_else(|| Error(format!("truncated at {o:#x}")))
}

fn u32_at(d: &[u8], o: usize) -> Result<u32, Error> {
    d.get(o..o + 4)
        .map(|b| u32::from_le_bytes(b.try_into().unwrap()))
        .ok_or_else(|| Error(format!("truncated at {o:#x}")))
}

fn u64_at(d: &[u8], o: usize) -> Result<u64, Error> {
    d.get(o..o + 8)
        .map(|b| u64::from_le_bytes(b.try_into().unwrap()))
        .ok_or_else(|| Error(format!("truncated at {o:#x}")))
}

fn cstr(d: &[u8], o: usize) -> Result<String, Error> {
    let tail = d
        .get(o..)
        .ok_or_else(|| Error(format!("string at {o:#x} out of range")))?;
    let end = tail
        .iter()
        .position(|&b| b == 0)
        .ok_or_else(|| Error(format!("unterminated string at {o:#x}")))?;
    String::from_utf8(tail[..end].to_vec()).map_err(|_| Error(format!("non-UTF-8 name at {o:#x}")))
}

impl<'a> Elf<'a> {
    /// Bytes backed by exactly one readable, non-writable PT_LOAD mapping.
    /// This records link-time contents, including in a shared object. Runtime
    /// byte equality after relocation is a separate proof premise.
    pub fn readonly_load_bytes(&self, address: u64, length: usize) -> Option<&'a [u8]> {
        self.load_bytes(address, length, 4, 2)
    }

    /// File bytes for a range backed by an executable PT_LOAD.
    pub fn executable_load_bytes(&self, address: u64, length: usize) -> Option<&'a [u8]> {
        self.load_bytes(address, length, 1, 0)
    }

    fn load_bytes(
        &self,
        address: u64,
        length: usize,
        required: u32,
        forbidden: u32,
    ) -> Option<&'a [u8]> {
        let end = address.checked_add(u64::try_from(length).ok()?)?;
        if end == address {
            return None;
        }
        let phoff = usize::try_from(u64_at(self.data, 32).ok()?).ok()?;
        let entsize = usize::from(u16_at(self.data, 54).ok()?);
        let count = usize::from(u16_at(self.data, 56).ok()?);
        if entsize < 56 || count == 0xffff {
            return None;
        }
        let table_end = phoff.checked_add(entsize.checked_mul(count)?)?;
        let table = self.data.get(phoff..table_end)?;
        let mut found = None;
        for header in table.chunks_exact(entsize) {
            if u32_at(header, 0).ok()? != 1 {
                // PT_LOAD
                continue;
            }
            let base = u64_at(header, 16).ok()?;
            let memory_size = u64_at(header, 40).ok()?;
            let memory_end = base.checked_add(memory_size)?;
            if end <= base || memory_end <= address || memory_size == 0 {
                continue;
            }
            // Reject partial and competing mappings, even if one is read-only.
            let flags = u32_at(header, 4).ok()?;
            let file_size = u64_at(header, 32).ok()?;
            if found.is_some()
                || flags & required != required
                || flags & forbidden != 0
                || file_size > memory_size
                || address < base
                || end > base.checked_add(file_size)?
            {
                return None;
            }
            let file_offset = u64_at(header, 8).ok()?;
            let file_end = usize::try_from(file_offset.checked_add(file_size)?).ok()?;
            if file_end > self.data.len() {
                return None;
            }
            let offset = usize::try_from(file_offset.checked_add(address - base)?).ok()?;
            found = Some(self.data.get(offset..offset.checked_add(length)?)?);
        }
        found
    }

    pub fn parse(data: &'a [u8]) -> Result<Self, Error> {
        if data.len() < 64 || &data[..4] != b"\x7fELF" {
            return err("not an ELF file");
        }
        if data[4] != 2 {
            return err("not ELF64");
        }
        if data[5] != 1 {
            return err("not little-endian");
        }
        let machine = u16_at(data, 18)?;
        let entry = u64_at(data, 24)?;
        let shoff = u64_at(data, 40)? as usize;
        let flags = u32_at(data, 48)?;
        let shentsize = u16_at(data, 58)? as usize;
        let shnum = u16_at(data, 60)? as usize;
        let shstrndx = u16_at(data, 62)? as usize;
        if shnum > 0 && shentsize < 64 {
            return err("section header entries too small");
        }
        let mut raw = Vec::with_capacity(shnum);
        for i in 0..shnum {
            let o = shoff
                .checked_add(
                    i.checked_mul(shentsize)
                        .ok_or_else(|| Error("overflow".into()))?,
                )
                .ok_or_else(|| Error("section header offset overflows".into()))?;
            raw.push((
                u32_at(data, o)?,
                u32_at(data, o + 4)?,
                u64_at(data, o + 8)?,
                u64_at(data, o + 16)?,
                u64_at(data, o + 24)?,
                u64_at(data, o + 32)?,
                u32_at(data, o + 40)?,
                u64_at(data, o + 56)?,
                u64_at(data, o + 48)?,
            ));
        }
        let strtab = raw.get(shstrndx).map(|r| r.4 as usize);
        let mut sections = Vec::with_capacity(shnum);
        for &(name, kind, flags, addr, offset, size, link, entsize, align) in &raw {
            let name = match strtab {
                Some(base) => cstr(data, base + name as usize)?,
                None => String::new(),
            };
            if kind != SHT_NOBITS && (offset as u128 + size as u128) > data.len() as u128 {
                return err(format!("section {name} extends past the end of the file"));
            }
            sections.push(Section {
                name,
                kind,
                flags,
                addr,
                offset,
                size,
                link,
                entsize,
                align,
            });
        }
        let mut symbols = Vec::new();
        if let Some(st) = sections.iter().find(|s| s.kind == SHT_SYMTAB) {
            let names = sections
                .get(st.link as usize)
                .ok_or_else(|| Error("symbol table has no string table".into()))?
                .offset as usize;
            let ent = if st.entsize == 0 {
                24
            } else {
                st.entsize as usize
            };
            if ent < 24 {
                return err("symbol entries too small");
            }
            for i in 0..(st.size as usize / ent) {
                let o = st.offset as usize + i * ent;
                let name = cstr(data, names + u32_at(data, o)? as usize)?;
                symbols.push(Symbol {
                    name,
                    kind: data[o + 4] & 0xf,
                    shndx: u16_at(data, o + 6)?,
                    value: u64_at(data, o + 8)?,
                    size: u64_at(data, o + 16)?,
                });
            }
        }
        Ok(Elf {
            data,
            machine,
            entry,
            flags,
            sections,
            symbols,
        })
    }

    pub fn section(&self, name: &str) -> Option<&Section> {
        self.sections.iter().find(|s| s.name == name)
    }

    pub fn bytes(&self, s: &Section) -> &'a [u8] {
        if s.kind == SHT_NOBITS {
            return &[];
        }
        &self.data[s.offset as usize..(s.offset + s.size) as usize]
    }

    /// Function symbols, by address, one per address, each with its size. A
    /// function symbol of size 0 in an executable section (assembly without a
    /// `.size` directive: musl's `__set_thread_area`, `__syscall_cp_asm`) runs
    /// to the next function symbol or the end of its section, whichever is
    /// first; one with nothing after it is left out.
    pub fn functions(&self) -> Vec<Symbol> {
        let mut f: Vec<&Symbol> = self.symbols.iter().filter(|s| s.kind == STT_FUNC).collect();
        f.sort_by_key(|s| (s.value, s.name.clone()));
        // At one address, a sized symbol is preferred to an unsized one.
        f.sort_by_key(|s| (s.value, s.size == 0));
        f.dedup_by_key(|s| s.value);
        let starts: Vec<u64> = f.iter().map(|s| s.value).collect();
        f.iter()
            .enumerate()
            .filter_map(|(k, s)| {
                if s.size > 0 {
                    return Some((*s).clone());
                }
                let sec = self.sections.iter().find(|x| {
                    x.flags & SHF_EXECINSTR != 0
                        && x.kind != SHT_NOBITS
                        && s.value >= x.addr
                        && s.value < x.addr + x.size
                })?;
                let end = starts
                    .get(k + 1)
                    .copied()
                    .unwrap_or(u64::MAX)
                    .min(sec.addr + sec.size);
                (end > s.value).then(|| Symbol {
                    size: end - s.value,
                    ..(*s).clone()
                })
            })
            .collect()
    }
}

#[cfg(test)]
mod readonly_load_tests {
    use super::*;

    fn header(data: &mut [u8], index: usize, flags: u32, base: u64) {
        let start = 64 + 56 * index;
        data[start..start + 4].copy_from_slice(&1u32.to_le_bytes());
        data[start + 4..start + 8].copy_from_slice(&flags.to_le_bytes());
        data[start + 8..start + 16].copy_from_slice(&192u64.to_le_bytes());
        data[start + 16..start + 24].copy_from_slice(&base.to_le_bytes());
        data[start + 32..start + 40].copy_from_slice(&8u64.to_le_bytes());
        data[start + 40..start + 48].copy_from_slice(&16u64.to_le_bytes());
    }

    fn extract(data: &[u8], address: u64, length: usize) -> Option<&[u8]> {
        Elf {
            data,
            machine: EM_RISCV,
            entry: 0,
            flags: 0,
            sections: Vec::new(),
            symbols: Vec::new(),
        }
        .readonly_load_bytes(address, length)
    }

    #[test]
    fn only_unambiguous_file_backed_readonly_data() {
        let mut data = vec![0; 200];
        data[32..40].copy_from_slice(&64u64.to_le_bytes());
        data[54..56].copy_from_slice(&56u16.to_le_bytes());
        data[56..58].copy_from_slice(&1u16.to_le_bytes());
        data[192..].copy_from_slice(b"12345678");
        header(&mut data, 0, 4, 0x1000);
        assert_eq!(extract(&data, 0x1002, 3), Some(b"345".as_slice()));
        assert_eq!(extract(&data, 0x1006, 3), None); // spans into zero fill
        header(&mut data, 0, 6, 0x1000);
        assert_eq!(extract(&data, 0x1002, 3), None);
        header(&mut data, 0, 4, 0x1000);
        header(&mut data, 1, 6, 0x1004);
        data[56..58].copy_from_slice(&2u16.to_le_bytes());
        assert_eq!(extract(&data, 0x1002, 3), None); // overlaps writable mapping
    }
}
