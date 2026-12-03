//! Generate Lean instruction lemmas from a linked ELF address range.

use std::fmt::Write;
use std::path::PathBuf;
use std::process::ExitCode;

use clap::Args;
use nocompiler_rv::elf::{Elf, SHF_ALLOC, SHF_EXECINSTR, SHT_PROGBITS};
use nocompiler_typed::target::Target;

use crate::{exit, parse_u64};

#[derive(Args)]
#[command(about = "Generate Lean step lemmas for an executable address range of a linked ELF")]
pub struct ImageProofArgs {
    /// Little-endian RV64 or AArch64 executable.
    elf: PathBuf,
    /// First instruction's link-time virtual address.
    #[arg(long, value_parser = parse_u64)]
    start: u64,
    /// Exclusive end address.
    #[arg(long, value_parser = parse_u64)]
    end: u64,
    /// Lean namespace for the generated declarations.
    #[arg(long, default_value = "ElfRange", value_parser = namespace)]
    namespace: String,
    /// Write the generated Lean module to this file.
    #[arg(short, long)]
    output: Option<PathBuf>,
}

impl ImageProofArgs {
    pub fn run(self) -> ExitCode {
        match self.generate() {
            Ok(()) => ExitCode::SUCCESS,
            Err(message) => {
                eprintln!("nocompiler safe image-proof: {message}");
                ExitCode::from(exit::BAD_INPUT)
            }
        }
    }

    fn generate(self) -> Result<(), String> {
        let bytes = std::fs::read(&self.elf).map_err(|e| format!("{}: {e}", self.elf.display()))?;
        let elf = Elf::parse(&bytes).map_err(|e| e.to_string())?;
        if !matches!(u16::from_le_bytes(bytes[16..18].try_into().unwrap()), 2 | 3) {
            return Err("expected a linked executable or shared ELF".into());
        }
        let target =
            Target::from_elf_machine(elf.machine).ok_or("expected an RV64 or AArch64 ELF")?;
        let words = executable_words(&elf, target, self.start, self.end)?;
        let module = render(target, self.start, &words, &self.namespace);
        match self.output {
            Some(path) => {
                std::fs::write(&path, module).map_err(|e| format!("{}: {e}", path.display()))
            }
            None => {
                print!("{module}");
                Ok(())
            }
        }
    }
}

fn namespace(name: &str) -> Result<String, String> {
    let mut bytes = name.bytes();
    if bytes
        .next()
        .is_some_and(|b| b.is_ascii_alphabetic() || b == b'_')
        && bytes.all(|b| b.is_ascii_alphanumeric() || b == b'_')
    {
        Ok(name.to_owned())
    } else {
        Err("expected a single Lean namespace identifier".into())
    }
}

fn executable_words(
    elf: &Elf<'_>,
    target: Target,
    start: u64,
    end: u64,
) -> Result<Vec<u32>, String> {
    if end <= start || start % 4 != 0 || end % 4 != 0 {
        return Err("expected a nonempty four-byte-aligned address range".into());
    }
    let flags = SHF_ALLOC | SHF_EXECINSTR;
    let mut sections = elf.sections.iter().filter(|section| {
        section.flags & flags == flags
            && section.kind == SHT_PROGBITS
            && start >= section.addr
            && section
                .addr
                .checked_add(section.size)
                .is_some_and(|limit| end <= limit)
    });
    let section = sections
        .next()
        .ok_or("range is outside a file-backed executable section")?;
    if sections.next().is_some() {
        return Err("range is in more than one executable section".into());
    }
    let start_offset = (start - section.addr) as usize;
    let end_offset = (end - section.addr) as usize;
    let mut words = Vec::with_capacity((end_offset - start_offset) / 4);
    for (i, chunk) in elf.bytes(section)[start_offset..end_offset]
        .chunks_exact(4)
        .enumerate()
    {
        let word = u32::from_le_bytes(chunk.try_into().unwrap());
        if target == Target::Riscv64 && (word & 3 != 3 || word & 0x1f == 0x1f) {
            return Err(format!(
                "unsupported RV64 instruction width at {:#x}",
                start + 4 * i as u64
            ));
        }
        words.push(word);
    }
    Ok(words)
}

fn render(target: Target, start: u64, words: &[u32], namespace: &str) -> String {
    let mut module =
        format!("import NoCompiler.Rel.ImageStep\n\nnamespace «{namespace}»\nopen NoCompiler\n");
    let (ty, decoder) = match target {
        Target::Riscv64 => ("Instr", "NoCompiler.decode"),
        Target::Aarch64 => {
            module.push_str("open NoCompiler.A64\n");
            ("Arm64.Instr ⊕ Ext.Instr", "decodeAll")
        }
    };
    for (i, word) in words.iter().enumerate() {
        let _ = writeln!(module, "def word_{i} : BitVec 32 := {word:#x}#32");
    }
    let list = (0..words.len())
        .map(|i| format!("word_{i}"))
        .collect::<Vec<_>>()
        .join(", ");
    let _ = writeln!(module, "\ndef image : Code := ⟨{start:#x}#64, #[{list}]⟩\n");
    let entries = (0..words.len())
        .map(|i| format!("({:#x}#64, word_{i})", start + 4 * i as u64))
        .collect::<Vec<_>>()
        .join(", ");
    let _ = write!(
        module,
        r#"def entries : List (Word × BitVec 32) := [{entries}]

abbrev binds (c : Code) : Prop := c.Binds entries

theorem imageBinds : binds image := by decide +kernel
"#
    );
    for (i, _) in words.iter().enumerate() {
        let pc = start + 4 * i as u64;
        let _ = write!(
            module,
            r#"
theorem bound_{i} {{c : Code}} (h : binds c) : c.fetch {pc:#x}#64 = some word_{i} :=
  h.fetch (by decide +kernel)

theorem fetch_{i} : image.fetch {pc:#x}#64 = some word_{i} := bound_{i} imageBinds

private theorem decoded_{i} : ({decoder} word_{i}).isSome := by decide +kernel
def instruction_{i} : {ty} := ({decoder} word_{i}).get decoded_{i}
theorem decode_{i} : {decoder} word_{i} = some instruction_{i} :=
  (Option.some_get decoded_{i}).symm
"#
        );
        match target {
            Target::Riscv64 => {
                let _ = write!(
                    module,
                    r#"
theorem step_{i} {{c : Code}} {{P : Perm}} {{D : Dom}} {{s t : State}}
    (fetch : c.fetch {pc:#x}#64 = some word_{i}) (pc : s.pc = {pc:#x}#64)
    (inside : D.mem {pc:#x}#64) (live : s.exit = none)
    (allowed : InstrOk P instruction_{i} s) (run : exec instruction_{i} s = some t) :
    Reach c P D (· = t) s ∧ Rel.ImageStep.Preserves instruction_{i} s t :=
  Rel.ImageStep.rv64 fetch decode_{i} pc inside live allowed run
"#
                );
            }
            Target::Aarch64 => {
                let _ = write!(
                    module,
                    r#"
theorem step_{i} {{c : Code}} {{P : Perm}} {{D : Dom}} {{s : Arm64.State}}
    (fetch : c.fetch {pc:#x}#64 = some word_{i}) (pc : s.pc = {pc:#x}#64)
    (inside : D.mem {pc:#x}#64) (live : s.status = .Running)
    (allowed : A64.Rel.ImageStep.ok P instruction_{i} s)
    (next : (A64.Rel.ImageStep.run instruction_{i} s).status = .Running) :
    A64.Reach c P D (· = A64.Rel.ImageStep.run instruction_{i} s) s ∧
      A64.Rel.ImageStep.Preserves instruction_{i} s (A64.Rel.ImageStep.run instruction_{i} s) :=
  A64.Rel.ImageStep.aarch64 fetch decode_{i} pc inside live allowed next
"#
                );
            }
        }
    }
    let _ = writeln!(module, "\nend «{namespace}»");
    module
}
