//! Generate Lean instruction lemmas from a linked ELF address range.

use std::fmt::Write;
use std::path::PathBuf;
use std::process::ExitCode;

use clap::Args;
use nocompiler_rv::elf::{Elf, SHF_ALLOC, SHF_EXECINSTR, SHT_PROGBITS};
use nocompiler_rv::isa::{IOp, Instr, RA, decode};
use nocompiler_typed::target::Target;

use crate::{exit, parse_u64};

mod thumb;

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
                eprintln!("nocompiler typed image-proof: {message}");
                ExitCode::from(exit::BAD_INPUT)
            }
        }
    }

    fn generate(self) -> Result<(), String> {
        let bytes = std::fs::read(&self.elf).map_err(|e| format!("{}: {e}", self.elf.display()))?;
        if bytes.get(4) == Some(&1) && bytes.get(18..20) == Some(&[40, 0]) {
            // Thumb-2 firmware is a statically linked ET_EXEC image. A relocatable object
            // (ET_REL) has unrelocated section addresses and bytes, and ET_DYN is not a
            // Cortex-M deployment, so refuse both before reading any section.
            if bytes.get(16..18) != Some(&[2, 0]) {
                return Err("expected a linked ET_EXEC ARM executable".into());
            }
            let module = thumb::generate(&bytes, self.start, self.end, &self.namespace)?;
            return self.write(module);
        }
        let elf = Elf::parse(&bytes).map_err(|e| e.to_string())?;
        if !matches!(u16::from_le_bytes(bytes[16..18].try_into().unwrap()), 2 | 3) {
            return Err("expected a linked executable or shared ELF".into());
        }
        let target = match Target::from_elf_machine(elf.machine) {
            Some(t @ (Target::Riscv64 | Target::Aarch64)) => t,
            _ => return Err("expected an RV64 or AArch64 ELF".into()),
        };
        let bytes = executable_bytes(
            &elf,
            self.start,
            self.end,
            if target == Target::Riscv64 { 2 } else { 4 },
        )?;
        let mixed = target == Target::Riscv64
            && (self.start % 4 != 0
                || bytes.len() % 4 != 0
                || bytes.chunks_exact(4).any(|chunk| {
                    let word = u32::from_le_bytes(chunk.try_into().unwrap());
                    word & 3 != 3 || matches!(word & 0x707f, 0x3007 | 0x3027)
                }));
        let module = if mixed {
            render_mixed(self.start, bytes, &self.namespace)?
        } else {
            let words = executable_words(bytes, target, self.start)?;
            render(target, &elf, self.start, &words, &self.namespace)
        };
        self.write(module)
    }

    fn write(self, module: String) -> Result<(), String> {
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

fn executable_bytes<'a>(
    elf: &'a Elf<'_>,
    start: u64,
    end: u64,
    alignment: u64,
) -> Result<&'a [u8], String> {
    if end <= start || start % alignment != 0 || end % alignment != 0 {
        let width = if alignment == 2 { "two" } else { "four" };
        return Err(format!(
            "expected a nonempty {width}-byte-aligned address range"
        ));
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
    let section_bytes = elf
        .bytes(section)
        .get(start_offset..end_offset)
        .ok_or("executable range exceeds the file-backed section data")?;
    let loaded_bytes = elf
        .executable_load_bytes(start, section_bytes.len())
        .ok_or("range is not backed by one executable PT_LOAD")?;
    if loaded_bytes != section_bytes {
        return Err("executable section and PT_LOAD bytes disagree".into());
    }
    Ok(loaded_bytes)
}

fn executable_words(bytes: &[u8], target: Target, start: u64) -> Result<Vec<u32>, String> {
    let mut words = Vec::with_capacity(bytes.len() / 4);
    for (i, chunk) in bytes.chunks_exact(4).enumerate() {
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

fn render(target: Target, elf: &Elf<'_>, start: u64, words: &[u32], namespace: &str) -> String {
    let imports = match target {
        Target::Riscv64 => {
            "import NoCompiler.Rel.Composition.LinkedBranch\nimport NoCompiler.Rel.Composition.LinkedRegion\nimport NoCompiler.Rel.Composition.LinkedData\nimport NoCompiler.ISA.RV64.Rel.Runtime.Memcpy"
        }
        Target::Aarch64 => {
            "import NoCompiler.Rel.Composition.LinkedBranch\nimport NoCompiler.Rel.Composition.LinkedRegion"
        }
        Target::Thumb => unreachable!("Thumb ELF32 is handled by thumb::generate"),
    };
    let mut module = format!(
        "import NoCompiler.Rel.Composition.RegionSlice\n{imports}\n\nnamespace «{namespace}»\nopen NoCompiler\n"
    );
    let (ty, decoder) = match target {
        Target::Riscv64 => ("Instr", "NoCompiler.decode"),
        Target::Aarch64 => {
            module.push_str("open NoCompiler.A64\n");
            ("Arm64.Instr ⊕ Ext.Instr", "decodeAll")
        }
        Target::Thumb => unreachable!("Thumb ELF32 is handled by thumb::generate"),
    };
    for (i, word) in words.iter().enumerate() {
        let _ = writeln!(module, "def word_{i} : BitVec 32 := {word:#x}#32");
    }
    let list = (0..words.len())
        .map(|i| format!("word_{i}"))
        .collect::<Vec<_>>()
        .join(", ");
    let byte_len = 4 * words.len();
    let _ = writeln!(module, "\ndef image : Code := ⟨{start:#x}#64, #[{list}]⟩");
    let _ = writeln!(
        module,
        "def domain : Dom := [({start:#x}#64, {byte_len})]\n"
    );
    let entries = (0..words.len())
        .map(|i| format!("({:#x}#64, word_{i})", start + 4 * i as u64))
        .collect::<Vec<_>>()
        .join(", ");
    let _ = write!(
        module,
        r#"def entries : List (Word × BitVec 32) := [{entries}]

abbrev binds (c : Code) : Prop := c.Binds entries

theorem imageBinds : binds image := by decide +kernel

/-- The range as a proof domain. -/
def dom : Dom := [({start:#x}#64, {size})]

theorem imageEntries : image.entries = entries := by decide +kernel

/-- Every image that binds these ELF words contains the range as a slice: proofs about
    `image` on `dom` lift to it (`Slice.a64Reach`, `Slice.rv64Reach`). -/
theorem slice {{c : Code}} {{D : Dom}} (h : binds c) (inside : dom.sub D) : Slice c D image dom :=
  Slice.ofBinds inside (imageEntries ▸ h)
"#,
        size = 4 * words.len()
    );
    let (state, execution, reuse) = match target {
        Target::Riscv64 => ("State", "Exec", "NoCompiler.Rel.reuseLinkedEntries"),
        Target::Aarch64 => (
            "Arm64.State",
            "A64.Exec",
            "NoCompiler.A64.Rel.reuseLinkedEntries",
        ),
        Target::Thumb => unreachable!("Thumb ELF32 is handled by thumb::generate"),
    };
    let _ = write!(
        module,
        r#"
theorem reuse_linked_entries {{c : Code}} {{P : Perm}} {{s : {state}}}
    {{Q : {state} → Prop}} (same : binds c)
    (checked : {execution} image P (Code.entryDomain entries) Q s) :
    {execution} c P (Code.entryDomain entries) Q s :=
  {reuse} imageBinds same checked
"#
    );
    for (i, &word) in words.iter().enumerate() {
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
                if let Some(Instr::Branch(op, rs1, rs2, offset)) = decode(word) {
                    let op = op.lean();
                    let rs1 = rs1.0;
                    let rs2 = rs2.0;
                    let offset = offset.lean();
                    let _ = write!(
                        module,
                        r#"
-- Both edges are premises checked against the address map of the linked pair.
theorem linked_branch_{i} {{maps : Word → Word → Prop}} {{L R : Code}}
    {{rightPc : Word}} {{rightWord : BitVec 32}} {{rightOffset : BitVec 13}}
    (left : L.fetch {pc:#x}#64 = some word_{i})
    (right : R.fetch rightPc = some rightWord)
    (decodeRight : decode rightWord = some (.branch .{op} {rs1} {rs2} rightOffset))
    (fallthrough : maps ({pc:#x}#64 + 4) (rightPc + 4))
    (taken : maps ({pc:#x}#64 + ({offset}).signExtend 64)
      (rightPc + rightOffset.signExtend 64))
    (alignLeft : aligned ({pc:#x}#64 + ({offset}).signExtend 64) 4)
    (alignRight : aligned (rightPc + rightOffset.signExtend 64) 4) :
    Rel.LinkedBranch.Corresponds maps L R {pc:#x}#64 rightPc .{op} {rs1} {rs2} {offset} rightOffset :=
  Rel.LinkedBranch.Corresponds.ofWords left right (by decide +kernel) decodeRight
    fallthrough taken alignLeft alignRight
"#
                    );
                }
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
                if word & 0xff00_0010 == 0x5400_0000 {
                    let cond = word & 15;
                    let imm19 = (word >> 5) & 0x7ffff;
                    let offset = (((imm19 << 13) as i32 >> 13) as i64 * 4) as u64;
                    let _ = write!(
                        module,
                        r#"
theorem linked_branch_{i} {{maps : Word → Word → Prop}} {{L R : Code}}
    {{rightPc rightOffset : Word}} {{rightWord : BitVec 32}}
    (left : L.fetch {pc:#x}#64 = some word_{i})
    (right : R.fetch rightPc = some rightWord)
    (decodeRight : Arm64.decode rightWord = some (.bCond (Arm64.CondCode.ofBits {cond}#4) rightOffset))
    (fallthrough : maps ({pc:#x}#64 + 4#64) (rightPc + 4#64))
    (taken : maps ({pc:#x}#64 + {offset:#x}#64) (rightPc + rightOffset)) :
    NoCompiler.A64.Rel.LinkedBranch.Corresponds maps L R {pc:#x}#64 rightPc
      (Arm64.CondCode.ofBits {cond}#4) {offset:#x}#64 rightOffset :=
  NoCompiler.A64.Rel.LinkedBranch.Corresponds.ofWords left right
    (by decide +kernel) decodeRight fallthrough taken
"#
                    );
                }
            }
            Target::Thumb => unreachable!("Thumb ELF32 is handled by thumb::generate"),
        }
    }
    if target == Target::Riscv64 {
        render_rv64_load_references(&mut module, elf, start, words);
        render_rv64_call_facts(&mut module, start, words);
        render_rv64_runtime_bindings(&mut module, start, words);
    }
    let pcs: Vec<_> = (0..words.len()).map(|i| start + 4 * i as u64).collect();
    render_path(
        &mut module,
        &pcs,
        match target {
            Target::Riscv64 => PathModel::Rv64,
            Target::Aarch64 => PathModel::A64,
            Target::Thumb => unreachable!("Thumb ELF32 is handled by thumb::generate"),
        },
    );
    let _ = writeln!(module, "\nend «{namespace}»");
    module
}

/// Candidates resolved in the regular RV64 profile. The emitted theorem
/// checks the two exact decodes and the address calculation in Lean. The
/// extracted bytes still have to be bound to runtime memory by the caller.
fn render_rv64_load_references(module: &mut String, elf: &Elf<'_>, start: u64, words: &[u32]) {
    for (i, pair) in words.windows(2).enumerate() {
        let (Some(Instr::Auipc(base, high)), Some(Instr::Load(op, dest, source, low))) =
            (decode(pair[0]), decode(pair[1]))
        else {
            continue;
        };
        if base != source || base.0 == 0 {
            continue;
        }
        let pc = start + 4 * i as u64;
        let next = i + 1;
        let address = pc
            .wrapping_add_signed(high.signed() << 12)
            .wrapping_add_signed(low.signed());
        let Some(bytes) = elf.readonly_load_bytes(address, op.width() as usize) else {
            continue;
        };
        let bytes = bytes
            .iter()
            .map(|byte| format!("{byte:#x}#8"))
            .collect::<Vec<_>>()
            .join(", ");
        let base = base.0;
        let dest = dest.0;
        let op = op.lean();
        let high = high.lean();
        let low = low.lean();
        let _ = write!(
            module,
            r#"
def linked_data_{i} : Array Byte := #[{bytes}]

abbrev linked_data_loaded_{i} (s : State) : Prop :=
  Rel.LinkedData.LoadedBytes s.mem {address:#x}#64 linked_data_{i}

theorem linked_data_load_decode_{i} :
    decode word_{next} = some (.load .{op} {dest} {base} {low}) := by decide +kernel

theorem linked_data_address_{i} {{c : Code}} {{P : Perm}} {{s : State}}
    (fetch : c.fetch {pc:#x}#64 = some word_{i}) (pc : s.pc = {pc:#x}#64)
    (live : s.exit = none) :
    ∃ t, Step c P s t ∧ t.pc = {pc:#x}#64 + 4 ∧ t.mem = s.mem ∧
      ea t {base} {low} = {address:#x}#64 := by
  have decoded : c.instr s.pc = some (.auipc {base} {high}) := by
    rw [Code.instr, pc]
    simp only [fetch]
    decide +kernel
  obtain ⟨t, step, next, memory, address⟩ :=
    Rel.LinkedData.auipcAddress {low} decoded live (by decide)
  rw [pc] at next address
  have literal : {pc:#x}#64 + (((({high}).setWidth 32) <<< 12).signExtend 64) +
      ({low}).signExtend 64 = {address:#x}#64 := by decide +kernel
  exact ⟨t, step, next, memory, address.trans literal⟩
"#
        );
    }
}

/// Derive the transfer and link only. Callee-entry and continuation obligations
/// stay with the existing call composition logic.
fn render_rv64_call_facts(module: &mut String, start: u64, words: &[u32]) {
    for (i, &word) in words.iter().enumerate() {
        let pc = start + 4 * i as u64;
        if let Some(Instr::IOp(IOp::Addi, dest, source, offset)) = decode(word)
            && (10..18).contains(&dest.0)
        {
            let next = pc + 4;
            let dest = dest.0;
            let source = source.0;
            let offset = offset.lean();
            let _ = write!(
                module,
                r#"
theorem linked_addi_{i} {{c : Code}} {{P : Perm}} {{D : Dom}} {{s : State}}
    (fetch : c.fetch {pc:#x}#64 = some word_{i}) (pc : s.pc = {pc:#x}#64)
    (inside : D.mem {pc:#x}#64) (live : s.exit = none) :
    Reach c P D
      (· = (s.setReg {dest} (s.reg {source} + ({offset}).signExtend 64)).setPc {next:#x}#64) s :=
  (Rel.ImageStep.rv64 (i := .iop .addi {dest} {source} {offset}) fetch
    (by decide +kernel) pc inside live trivial
    (by simp only [exec, evalI, pc] <;> rfl)).1
"#
            );
        }
        if let Some(Instr::Jal(RA, offset)) = decode(word) {
            let dest = pc.wrapping_add_signed(offset.signed());
            if dest % 4 != 0 {
                continue;
            }
            let next = pc + 4;
            let offset = offset.lean();
            let _ = write!(
                module,
                r#"
theorem linked_jal_{i} {{c : Code}} {{P : Perm}} {{D : Dom}} {{s : State}}
    (fetch : c.fetch {pc:#x}#64 = some word_{i}) (pc : s.pc = {pc:#x}#64)
    (inside : D.mem {pc:#x}#64) (live : s.exit = none) :
    Reach c P D (· = (s.setReg 1 {next:#x}#64).setPc {dest:#x}#64) s :=
  (Rel.ImageStep.rv64 (i := .jal 1 {offset}) fetch (by decide +kernel) pc inside live trivial (by
    have alignedTarget : aligned {dest:#x}#64 4 := by decide
    simp only [exec, jumpTo, pc]
    change (if aligned {dest:#x}#64 4 then some ((s.setReg 1 {next:#x}#64).setPc {dest:#x}#64) else none) = _
    rw [ite_eq_left alignedTarget])).1
"#
            );
        }
        let Some(&word2) = words.get(i + 1) else {
            continue;
        };
        let (Some(Instr::Auipc(base, high)), Some(Instr::Jalr(RA, source, low))) =
            (decode(word), decode(word2))
        else {
            continue;
        };
        if base != source || base.0 == 0 {
            continue;
        }
        let target_base = pc.wrapping_add_signed(high.signed() << 12);
        let target = target_base.wrapping_add_signed(low.signed()) & !1;
        if target % 4 != 0 {
            continue;
        }
        let base = base.0;
        let next = i + 1;
        let transfer = pc + 4;
        let link = pc + 8;
        let high = high.lean();
        let low = low.lean();
        let _ = write!(
            module,
            r#"
theorem linked_auipc_jalr_{i} {{c : Code}} {{P : Perm}} {{D : Dom}} {{s : State}}
    (fetch : c.fetch {pc:#x}#64 = some word_{i})
    (fetchNext : c.fetch {transfer:#x}#64 = some word_{next})
    (pc : s.pc = {pc:#x}#64) (inside : D.mem {pc:#x}#64)
    (insideNext : D.mem {transfer:#x}#64) (live : s.exit = none) :
    Reach c P D
      (· = ((s.setReg {base} {target_base:#x}#64).setReg 1 {link:#x}#64).setPc {target:#x}#64) s := by
  let mid := (s.setReg {base} {target_base:#x}#64).setPc {transfer:#x}#64
  have first : Reach c P D (· = mid) s :=
    (Rel.ImageStep.rv64 (i := .auipc {base} {high}) fetch (by decide +kernel) pc inside live trivial
      (by simp only [exec, pc]; rfl)).1
  have midLive : mid.exit = none := by simp [mid, live]
  have atMid : mid.reg {base} = {target_base:#x}#64 := by
    simp only [mid, State.setPc_reg, State.reg_setReg_same _ _ _ (by decide : ({base} : Reg) ≠ 0)]
  have landed : ((mid.reg {base} + ({low}).signExtend 64) &&& ~~~1) = {target:#x}#64 := by
    rw [atMid]
    decide +kernel
  have second : Reach c P D
      (· = ((s.setReg {base} {target_base:#x}#64).setReg 1 {link:#x}#64).setPc {target:#x}#64) mid :=
    (Rel.ImageStep.rv64 (i := .jalr 1 {base} {low})
      fetchNext (by decide +kernel) (show mid.pc = {transfer:#x}#64 from rfl) insideNext midLive trivial
      (by
        have alignedTarget : aligned {target:#x}#64 4 := by decide
        simp only [exec, jumpTo, landed, ite_eq_left alignedTarget] <;> rfl)).1
  exact first.trans (fun _ eq => eq.symm ▸ second)
"#
        );
    }
}

fn render_rv64_runtime_bindings(module: &mut String, start: u64, words: &[u32]) {
    // lwu t0, 0(a1); sw t0, 0(a0); ret
    const WORD_COPY: [u32; 3] = [0x0005e283, 0x00552023, 0x00008067];
    for (i, window) in words.windows(3).enumerate() {
        if window != WORD_COPY {
            continue;
        }
        let pc = start + 4 * i as u64;
        let store = i + 1;
        let ret = i + 2;
        let _ = write!(
            module,
            r#"
theorem linked_memcpy_word_{i} {{c : Code}} (h : binds c) :
    Rel.Runtime.Memcpy.WordLeaf c {pc:#x}#64 :=
  Rel.Runtime.Memcpy.WordLeaf.ofWords (bound_{i} h) (bound_{store} h) (bound_{ret} h)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
"#
        );
    }
}

fn render_mixed(start: u64, bytes: &[u8], namespace: &str) -> Result<String, String> {
    let mut module = format!(
        "import NoCompiler.ISA.RV64.Mixed\n\nnamespace «{namespace}»\nopen NoCompiler NoCompiler.Rel NoCompiler.Rel.RV64Mixed\n"
    );
    let array = bytes
        .iter()
        .map(|b| format!("{b:#x}#8"))
        .collect::<Vec<_>>()
        .join(", ");
    let _ = writeln!(module, "def image : Image := ⟨{start:#x}#64, #[{array}]⟩");
    let _ = writeln!(
        module,
        "def domain : Dom := [({start:#x}#64, {})]",
        bytes.len()
    );
    let mut pcs = Vec::new();
    let mut offset = 0;
    while offset < bytes.len() {
        let pc = start + offset as u64;
        let i = pcs.len();
        pcs.push(pc);
        let low = bytes[offset];
        let len = if low & 3 != 3 {
            2
        } else if low & 31 != 31 {
            4
        } else {
            return Err(format!("unsupported RV64 instruction width at {pc:#x}"));
        };
        let chunk = bytes
            .get(offset..offset + len)
            .ok_or_else(|| format!("truncated instruction at {pc:#x}"))?;
        let mut word = [0; 4];
        word[..len].copy_from_slice(chunk);
        let word = u32::from_le_bytes(word);
        let width = if len == 2 { "compressed" } else { "ordinary" };
        let _ = writeln!(
            module,
            r#"
def raw_{i} : Width × BitVec 32 := (.{width}, {word:#x}#32)
theorem fetch_{i} : image.fetch {pc:#x}#64 = some raw_{i} := by decide +kernel
private theorem decoded_{i} : (decodeFetched raw_{i}).isSome := by decide +kernel
def operation_{i} : Operation := (decodeFetched raw_{i}).get decoded_{i}
theorem decode_{i} : decodeFetched raw_{i} = some operation_{i} :=
  (Option.some_get decoded_{i}).symm

theorem step_{i} {{c : Image}} {{P : Perm}} {{D : Dom}} {{s t : RV64Mixed.State}}
    (fetch : c.fetch {pc:#x}#64 = some raw_{i}) (pc : s.integer.pc = {pc:#x}#64)
    (inside : D.mem {pc:#x}#64) (live : s.integer.exit = none)
    (allowed : Allowed P operation_{i} s) (run : RV64Mixed.exec raw_{i}.1 operation_{i} s = some t) :
    RV64Mixed.Reach c P D (· = t) s :=
  RV64Mixed.step (pc ▸ fetch) decode_{i} (pc ▸ inside) live allowed run
"#
        );
        offset += len;
    }
    let entries = pcs
        .iter()
        .enumerate()
        .map(|(i, pc)| format!("({pc:#x}#64, raw_{i})"))
        .collect::<Vec<_>>()
        .join(", ");
    let _ = writeln!(
        module,
        r#"
def entries : List (Word × (Width × BitVec 32)) := [{entries}]
abbrev binds (c : Image) : Prop := c.Binds entries
theorem imageBinds : binds image := by decide +kernel
"#
    );
    for (i, pc) in pcs.iter().enumerate() {
        let _ = writeln!(
            module,
            r#"
theorem bound_{i} {{c : Image}} (h : binds c) : c.fetch {pc:#x}#64 = some raw_{i} :=
  h.fetch (by decide +kernel)
"#
        );
    }
    render_path(&mut module, &pcs, PathModel::Mixed);
    let _ = writeln!(module, "\nend «{namespace}»");
    Ok(module)
}

enum PathModel {
    Rv64,
    A64,
    Mixed,
}

fn render_path(module: &mut String, pcs: &[u64], model: PathModel) {
    let (state, reach, image, pc, live) = match model {
        PathModel::Rv64 => (
            "NoCompiler.State",
            "NoCompiler.Reach",
            "Code",
            "pc",
            "exit = none",
        ),
        PathModel::A64 => (
            "Arm64.State",
            "A64.Reach",
            "Code",
            "pc",
            "status = .Running",
        ),
        PathModel::Mixed => (
            "RV64Mixed.State",
            "RV64Mixed.Reach",
            "Image",
            "integer.pc",
            "integer.exit = none",
        ),
    };
    let n = pcs.len();
    let _ = writeln!(
        module,
        "\nstructure PathConditions (c : {image}) (P : Perm) (D : Dom) (s : Nat → {state}) : Prop where"
    );
    for (i, addr) in pcs.iter().enumerate() {
        let j = i + 1;
        let raw = if matches!(model, PathModel::Mixed) {
            "raw"
        } else {
            "word"
        };
        let _ = writeln!(
            module,
            "  fetch_{addr:x} : c.fetch {addr:#x}#64 = some {raw}_{i}\n  pc_{addr:x} : (s {i}).{pc} = {addr:#x}#64\n  domain_{addr:x} : D.mem {addr:#x}#64\n  live_{addr:x} : (s {i}).{live}"
        );
        let (allowed, run) = match model {
            PathModel::Rv64 => (
                format!("InstrOk P instruction_{i} (s {i})"),
                format!("exec instruction_{i} (s {i}) = some (s {j})"),
            ),
            PathModel::A64 => (
                format!("A64.Rel.ImageStep.ok P instruction_{i} (s {i})"),
                format!("A64.Rel.ImageStep.run instruction_{i} (s {i}) = s {j}"),
            ),
            PathModel::Mixed => (
                format!("Allowed P operation_{i} (s {i})"),
                format!("RV64Mixed.exec raw_{i}.1 operation_{i} (s {i}) = some (s {j})"),
            ),
        };
        let _ = writeln!(
            module,
            "  access_{addr:x} : {allowed}\n  run_{addr:x} : {run}"
        );
    }
    if matches!(model, PathModel::A64) {
        let _ = writeln!(module, "  finalLive : (s {n}).status = .Running");
    }
    for (i, addr) in pcs.iter().enumerate() {
        let j = i + 1;
        let _ = writeln!(
            module,
            "\nprivate theorem pathStep_{i} {{c P D s}} (h : PathConditions c P D s) :\n    {reach} c P D (· = s {j}) (s {i}) := by"
        );
        let args = format!(
            "h.fetch_{addr:x} h.pc_{addr:x} h.domain_{addr:x} h.live_{addr:x} h.access_{addr:x}"
        );
        match model {
            PathModel::Rv64 => {
                let _ = writeln!(module, "  exact (step_{i} {args} h.run_{addr:x}).1");
            }
            PathModel::Mixed => {
                let _ = writeln!(module, "  exact step_{i} {args} h.run_{addr:x}");
            }
            PathModel::A64 => {
                let live = pcs
                    .get(j)
                    .map_or_else(|| "h.finalLive".into(), |next| format!("h.live_{next:x}"));
                let _ = writeln!(
                    module,
                    "  have next : (A64.Rel.ImageStep.run instruction_{i} (s {i})).status = .Running := h.run_{addr:x}.symm ▸ {live}\n  exact h.run_{addr:x} ▸ (step_{i} {args} next).1"
                );
            }
        }
    }
    let _ = writeln!(
        module,
        "\ntheorem path {{c P D s}} (h : PathConditions c P D s) :\n    {reach} c P D (· = s {n}) (s 0) := by"
    );
    for i in 0..n - 1 {
        let _ = writeln!(module, "  refine (pathStep_{i} h).trans ?_\n  rintro _ rfl");
    }
    let _ = writeln!(module, "  exact pathStep_{} h", n - 1);
}
