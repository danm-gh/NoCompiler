//! ARMv7E-M (Cortex-M4/M7) Thumb-2 ranges for `typed image-proof`.
//!
//! The ELF loader decides that an `EM_ARM` image holds T32 (M profile or Thumb
//! symbols) and records the `.ARM.attributes` architecture. The range is split
//! into 16- and 32-bit instructions exactly as the Lean fetch does
//! (`isWidePrefix`: first halfword `>= 0xE800`), and every decode, fetch and
//! step fact is left to the Lean kernel.

use std::fmt::Write;

use nocompiler_core::Arch;
use nocompiler_format::{Binding, LoadOptions, SymbolKind};

pub(super) fn generate(
    data: &[u8],
    start: u64,
    end: u64,
    namespace: &str,
) -> Result<String, String> {
    let obj = nocompiler_format::load(data, &LoadOptions::default()).map_err(|e| e.to_string())?;
    if obj.arch != Arch::Thumb {
        return Err("expected a Thumb (T32) ARM image".into());
    }
    let arch = obj.metadata.get("arm.cpu_arch").map(String::as_str);
    if !matches!(arch, Some("armv7e-m" | "armv7-m")) {
        return Err(format!(
            "expected an ARMv7-M or ARMv7E-M image, found {}",
            arch.unwrap_or("no .ARM.attributes architecture")
        ));
    }
    if end <= start || start % 2 != 0 || end % 2 != 0 || end > u64::from(u32::MAX) + 1 {
        return Err(
            "expected a nonempty halfword-aligned 32-bit range (clear the Thumb bit)".into(),
        );
    }
    let section = obj
        .sections
        .iter()
        .filter(|s| {
            s.exec
                && s.file_size > 0
                && start >= s.range.start().get()
                && end <= s.range.end().get()
        })
        .collect::<Vec<_>>();
    let [section] = section[..] else {
        return Err("range is not inside exactly one file-backed executable section".into());
    };
    if end - section.range.start().get() > section.file_size {
        return Err("executable range exceeds the file-backed data".into());
    }
    // ARM ELF mapping symbols mark transitions between Thumb code, ARM code and data.
    // Start the width scan at the Thumb mapping symbol, so a wide instruction's
    // second halfword cannot be reinterpreted as an instruction at the range start.
    let mappings: Vec<_> = obj
        .symbols
        .iter()
        .filter(|s| {
            s.kind == SymbolKind::Other
                && s.binding == Binding::Local
                && !s.dynamic
                && section.range.contains(s.addr)
        })
        .filter_map(|s| match s.name.split('.').next()? {
            "$t" => Some((s.addr.get(), true)),
            "$a" | "$d" => Some((s.addr.get(), false)),
            _ => None,
        })
        .collect();
    let anchor = mappings
        .iter()
        .map(|&(addr, _)| addr)
        .filter(|&addr| addr <= start)
        .max()
        .ok_or("range has no preceding Thumb mapping symbol")?;
    if anchor % 2 != 0
        || mappings
            .iter()
            .any(|&(addr, thumb)| !thumb && anchor <= addr && addr < end)
    {
        return Err("range is not within one Thumb code span".into());
    }
    let offset = section
        .file_offset
        .checked_add(anchor - section.range.start().get())
        .and_then(|offset| usize::try_from(offset).ok())
        .ok_or("executable range exceeds the file")?;
    let file_end = usize::try_from(end - anchor)
        .ok()
        .and_then(|len| offset.checked_add(len))
        .ok_or("executable range exceeds the file")?;
    let span = data
        .get(offset..file_end)
        .ok_or("executable range exceeds the file")?;
    let prefix_len = (start - anchor) as usize;
    let mut prefix = 0;
    while prefix < prefix_len {
        let hw = u16::from_le_bytes([span[prefix], span[prefix + 1]]);
        prefix += if hw >= 0xE800 { 4 } else { 2 };
    }
    if prefix != prefix_len {
        return Err("range start is in the middle of a 32-bit Thumb instruction".into());
    }
    let bytes = &span[prefix_len..];
    let halfwords: Vec<u16> = bytes
        .chunks_exact(2)
        .map(|c| u16::from_le_bytes([c[0], c[1]]))
        .collect();
    let mut instrs = Vec::new();
    let mut k = 0;
    while k < halfwords.len() {
        let pc = start + 2 * k as u64;
        if halfwords[k] >= 0xE800 {
            let second = *halfwords
                .get(k + 1)
                .ok_or_else(|| format!("32-bit instruction at {pc:#x} crosses the range end"))?;
            instrs.push((
                pc,
                format!(".wide hw_{k} hw_{}", k + 1),
                halfwords[k],
                Some(second),
            ));
            k += 2;
        } else {
            instrs.push((pc, format!(".narrow hw_{k}"), halfwords[k], None));
            k += 1;
        }
    }
    Ok(render(&obj.metadata, start, &halfwords, &instrs, namespace))
}

type Raw = (u64, String, u16, Option<u16>);

fn render(
    meta: &std::collections::BTreeMap<String, String>,
    start: u64,
    halfwords: &[u16],
    instrs: &[Raw],
    namespace: &str,
) -> String {
    let attr = |k: &str| meta.get(k).map_or("-", String::as_str).to_owned();
    let mut m = format!(
        "import NoCompiler.ISA.Armv7EM.ImageStep\n\n/-! ARMv7E-M Thumb-2 range [{start:#x}, {:#x}) of a linked ELF\n\
         (`.ARM.attributes`: cpu {}, arch {}, dsp {}, fp {}, float ABI {}). -/\n\n\
         namespace «{namespace}»\nopen NoCompiler NoCompiler.Armv7em\n\n",
        start + 2 * halfwords.len() as u64,
        attr("arm.cpu"),
        attr("arm.cpu_arch"),
        attr("arm.dsp_ext"),
        attr("arm.fp_arch"),
        attr("arm.float_abi"),
    );
    for (i, hw) in halfwords.iter().enumerate() {
        let _ = writeln!(m, "def hw_{i} : Halfword := {hw:#x}#16");
    }
    let list = (0..halfwords.len())
        .map(|i| format!("hw_{i}"))
        .collect::<Vec<_>>()
        .join(", ");
    let _ = writeln!(m, "\ndef image : Code := ⟨{start:#x}#32, #[{list}]⟩");
    let _ = writeln!(
        m,
        "def domain : Dom32 := [({start:#x}#32, {})]\n",
        2 * halfwords.len()
    );
    for (i, (_, raw, _, _)) in instrs.iter().enumerate() {
        let _ = writeln!(m, "def raw_{i} : RawInstr := {raw}");
    }
    let entries = instrs
        .iter()
        .enumerate()
        .map(|(i, (pc, ..))| format!("({pc:#x}#32, raw_{i})"))
        .collect::<Vec<_>>()
        .join(", ");
    let _ = write!(
        m,
        r#"
def entries : List (Addr32 × RawInstr) := [{entries}]

abbrev binds (c : Code) : Prop := c.Binds entries

theorem imageBinds : binds image := by decide +kernel
"#
    );
    for (i, (pc, _, hw1, hw2)) in instrs.iter().enumerate() {
        let enc = match hw2 {
            Some(h2) => format!("{hw1:04x} {h2:04x}"),
            None => format!("{hw1:04x}"),
        };
        let _ = write!(
            m,
            r#"
/-- `{pc:#x}`: `{enc}`. -/
theorem bound_{i} {{c : Code}} (h : binds c) : c.fetchRaw {pc:#x}#32 = some raw_{i} :=
  h.fetchRaw (by decide +kernel)

private theorem decoded_{i} : (decodeRaw raw_{i}).isSome := by decide +kernel
def instruction_{i} : Instr := (decodeRaw raw_{i}).get decoded_{i}
theorem decode_{i} : decodeRaw raw_{i} = some instruction_{i} :=
  (Option.some_get decoded_{i}).symm

theorem step_{i} {{prof : Profile}} {{c : Code}} {{P : Perm32}} {{D : Dom32}} {{s t : State}}
    (fetch : c.fetchRaw {pc:#x}#32 = some raw_{i}) (pc : s.pc = {pc:#x}#32)
    (inside : D.mem {pc:#x}#32) (live : s.halted = false)
    (allowed : InstrOk prof P instruction_{i} s) (run : exec prof instruction_{i} s = some t) :
    Reach prof c P D (· = t) s ∧ Frame P s.mem t.mem :=
  step_of_raw fetch decode_{i} pc inside live allowed run
"#
        );
    }
    let _ = writeln!(m, "\nend «{namespace}»");
    m
}
