//! The instruction set a typed assembly file is written for.
//!
//! Annotations, signatures, the solver and the ledger are shared; the target decides only how
//! registers are named, which registers the calling convention fixes, and which checker and
//! Lean module a file goes to. A file's target is given (`--target`) or recognised from its
//! text; an ELF image's from its header.

use crate::isa::Reg;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Target {
    /// RV64IM + Zba + Zbb, LP64.
    Riscv64,
    /// A64, AAPCS64. Registers are numbered as the Lean model numbers them: x0 to x30 are 0 to
    /// 30, sp is 31.
    Aarch64,
    /// ARMv7E-M / Thumb-2, AAPCS32. Registers are numbered as the Lean model numbers them: r0 to
    /// r12 are 0 to 12, sp is 13, lr is 14.
    Thumb,
}

const A64_NAMES: [&str; 32] = [
    "x0", "x1", "x2", "x3", "x4", "x5", "x6", "x7", "x8", "x9", "x10", "x11", "x12", "x13", "x14",
    "x15", "x16", "x17", "x18", "x19", "x20", "x21", "x22", "x23", "x24", "x25", "x26", "x27",
    "x28", "x29", "x30", "sp",
];

const THUMB_NAMES: [&str; 16] = [
    "r0", "r1", "r2", "r3", "r4", "r5", "r6", "r7", "r8", "r9", "r10", "r11", "r12", "sp", "lr",
    "pc",
];

impl Target {
    pub fn parse(s: &str) -> Option<Target> {
        match s {
            "riscv64" | "rv64" | "riscv" => Some(Target::Riscv64),
            "aarch64" | "arm64" | "a64" => Some(Target::Aarch64),
            "thumb" | "thumbv7em" | "thumbv7m" | "armv7em" | "armv7-m" | "armv7e-m"
            | "cortex-m" | "cortex-m4" | "cortex-m7" => Some(Target::Thumb),
            _ => None,
        }
    }

    pub fn as_str(self) -> &'static str {
        match self {
            Target::Riscv64 => "riscv64",
            Target::Aarch64 => "aarch64",
            Target::Thumb => "thumb",
        }
    }

    /// A register named in an annotation.
    pub fn parse_reg(self, s: &str) -> Option<Reg> {
        match self {
            Target::Riscv64 => Reg::parse(s),
            Target::Aarch64 => match s {
                "sp" => Some(Reg(31)),
                "lr" => Some(Reg(30)),
                "fp" => Some(Reg(29)),
                _ => {
                    let n: u8 = s.strip_prefix('x')?.parse().ok()?;
                    (n < 31 && (!s[1..].starts_with('0') || s == "x0")).then_some(Reg(n))
                }
            },
            Target::Thumb => match s {
                "sp" | "r13" => Some(Reg(13)),
                "lr" | "r14" => Some(Reg(14)),
                "ip" => Some(Reg(12)),
                "fp" => Some(Reg(11)),
                "sl" => Some(Reg(10)),
                "sb" => Some(Reg(9)),
                _ => {
                    let n: u8 = s.strip_prefix('r')?.parse().ok()?;
                    (n < 15 && (!s[1..].starts_with('0') || s == "r0")).then_some(Reg(n))
                }
            },
        }
    }

    pub fn reg_name(self, r: Reg) -> &'static str {
        match self {
            Target::Riscv64 => r.name(),
            Target::Aarch64 => A64_NAMES[(r.0 & 31) as usize],
            Target::Thumb => THUMB_NAMES[(r.0 & 15) as usize],
        }
    }

    /// Registers an `in` clause may not type: the calling convention fixes them at a call.
    pub fn fixed_at_call(self, r: Reg) -> bool {
        match self {
            // x0 is 0, `jal` writes ra, sp is the caller's
            Target::Riscv64 => r == Reg(0) || r == Reg(1) || r == Reg(2),
            // `bl` writes x30, sp is the caller's
            Target::Aarch64 => r == Reg(30) || r == Reg(31),
            // `bl`/`blx` writes lr (r14), sp (r13) is the caller's
            Target::Thumb => r == Reg(13) || r == Reg(14),
        }
    }

    /// The ELF machine number (`e_machine`).
    pub fn elf_machine(self) -> u16 {
        match self {
            Target::Riscv64 => 243,
            Target::Aarch64 => 183,
            Target::Thumb => 40,
        }
    }

    pub fn from_elf_machine(m: u16) -> Option<Target> {
        match m {
            243 => Some(Target::Riscv64),
            183 => Some(Target::Aarch64),
            40 => Some(Target::Thumb),
            _ => None,
        }
    }

    /// The target of an ELF file, from its header (ELF32 or ELF64).
    pub fn of_elf(bytes: &[u8]) -> Option<Target> {
        if bytes.len() < 20 || &bytes[..4] != b"\x7fELF" {
            return None;
        }
        Target::from_elf_machine(u16::from_le_bytes([bytes[18], bytes[19]]))
    }

    /// Recognises the target of an assembly file from its directives, registers, or instructions.
    /// `None` when nothing decides it.
    pub fn detect(src: &str) -> Option<Target> {
        const THUMB_ONLY: &[&str] = &[
            "bx", "blx", "bxeq", "bxne", "bxcs", "bxcc", "bxmi", "bxpl", "bxvs", "bxvc", "bxhi",
            "bxls", "bxge", "bxlt", "bxgt", "bxle", "it", "ite", "itt", "itee", "itet", "itte",
            "ittt", "iteee", "iteet", "itete", "itett", "ittee", "ittet", "ittte", "itttt", "push",
            "pop", "ldrd", "strd", "ldm", "ldmia", "ldmdb", "stm", "stmia", "stmdb", "movw",
            "movt", "movs", "rsb", "rsbs", "qadd", "qsub", "qdadd", "qdsub", "smlabb", "smlabt",
            "smlatb", "smlatt", "lsls", "lsrs", "asrs", "orrs", "eors", "bics", "mvns", "muls",
            "b.w", "beq.w", "bne.w",
        ];
        const A64_ONLY: &[&str] = &[
            "ldp", "stp", "tbz", "tbnz", "movz", "movk", "movn", "adrp", "blr", "br", "csel",
            "cset", "csinc", "madd", "msub",
        ];
        const A64_OR_THUMB: &[&str] = &[
            "ldr", "str", "ldrb", "ldrh", "strb", "strh", "cbz", "cbnz", "subs", "adds", "cmp",
            "cmn", "adr", "b", "bl", "udiv", "sdiv", "lsl", "lsr", "asr", "orr", "eor", "ands",
            "tst", "mvn", "ubfx", "sbfx", "svc",
        ];
        const RV: &[&str] = &[
            "ld", "sd", "lw", "sw", "lb", "sb", "lh", "lbu", "lhu", "lwu", "addi", "addiw", "addw",
            "subw", "jal", "jalr", "beq", "bne", "blt", "bge", "bltu", "bgeu", "beqz", "bnez",
            "li", "lui", "auipc", "ecall", "slli", "srli", "srai", "andi", "ori", "xori", "call",
            "tail", "jr", "mv",
        ];
        // An explicit `#! target <name>` line or Thumb assembler directive decides immediately.
        for line in src.lines() {
            let trimmed = line.trim();
            if let Some(t) = trimmed.strip_prefix("#! target ").map(str::trim)
                && let Some(parsed) = Target::parse(t)
            {
                return Some(parsed);
            }
            let dir = trimmed.split("//").next().unwrap_or("").trim();
            if dir == ".thumb"
                || dir == ".thumb_func"
                || dir.starts_with(".thumb_func ")
                || dir == ".syntax unified"
            {
                return Some(Target::Thumb);
            }
        }
        let a64_reg = |t: &str| {
            matches!(t, "wzr" | "xzr" | "wsp")
                || t.strip_prefix('w')
                    .and_then(|n| n.parse::<u8>().ok())
                    .is_some_and(|n| n <= 30 && (t == "w0" || !t[1..].starts_with('0')))
        };
        let thumb_reg = |t: &str| {
            t.strip_prefix('r')
                .and_then(|n| n.parse::<u8>().ok())
                .is_some_and(|n| n <= 14 && (t == "r0" || !t[1..].starts_with('0')))
        };
        let mut fallback: Option<Target> = None;
        for line in src.lines() {
            let no_slash = line.split("//").next().unwrap_or("");
            let code = match no_slash.find('#') {
                // a RISC-V comment, or an A64/Thumb immediate: only text before it can be a mnemonic
                Some(i) => &no_slash[..i],
                None => no_slash,
            };
            let mut rest = code.trim();
            // labels
            while let Some(i) = rest.find(':') {
                let cand = &rest[..i];
                if !cand.is_empty() && !cand.contains(char::is_whitespace) {
                    rest = rest[i + 1..].trim();
                } else {
                    break;
                }
            }
            let mn = rest.split_whitespace().next().unwrap_or("");
            if mn.starts_with('.') || mn.is_empty() {
                continue;
            }
            let operands = &rest[mn.len()..];
            let has_thumb_reg = operands
                .split(|c: char| c == ',' || c.is_whitespace() || "[]!{}".contains(c))
                .any(thumb_reg);
            let has_a64_reg = operands
                .split(|c: char| c == ',' || c.is_whitespace() || "[]!".contains(c))
                .any(a64_reg);
            if THUMB_ONLY.contains(&mn) || has_thumb_reg {
                return Some(Target::Thumb);
            }
            if mn.starts_with("b.") || A64_ONLY.contains(&mn) || has_a64_reg {
                return Some(Target::Aarch64);
            }
            if RV.contains(&mn) {
                return Some(Target::Riscv64);
            }
            if fallback.is_none() && (A64_OR_THUMB.contains(&mn) || no_slash.contains(", #")) {
                fallback = Some(Target::Aarch64);
            }
        }
        fallback
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a64_registers() {
        let t = Target::Aarch64;
        assert_eq!(t.parse_reg("x0"), Some(Reg(0)));
        assert_eq!(t.parse_reg("x30"), Some(Reg(30)));
        assert_eq!(t.parse_reg("lr"), Some(Reg(30)));
        assert_eq!(t.parse_reg("sp"), Some(Reg(31)));
        assert_eq!(t.parse_reg("x31"), None);
        assert_eq!(t.parse_reg("x01"), None);
        assert_eq!(t.parse_reg("a0"), None);
        assert_eq!(t.reg_name(Reg(31)), "sp");
        assert_eq!(Target::Riscv64.parse_reg("a0"), Some(Reg(10)));
    }

    #[test]
    fn thumb_registers() {
        let t = Target::Thumb;
        assert_eq!(t.parse_reg("r0"), Some(Reg(0)));
        assert_eq!(t.parse_reg("r12"), Some(Reg(12)));
        assert_eq!(t.parse_reg("ip"), Some(Reg(12)));
        assert_eq!(t.parse_reg("sp"), Some(Reg(13)));
        assert_eq!(t.parse_reg("r13"), Some(Reg(13)));
        assert_eq!(t.parse_reg("lr"), Some(Reg(14)));
        assert_eq!(t.parse_reg("r14"), Some(Reg(14)));
        assert_eq!(t.parse_reg("r15"), None);
        assert_eq!(t.parse_reg("r01"), None);
        assert_eq!(t.parse_reg("x0"), None);
        assert_eq!(t.reg_name(Reg(13)), "sp");
        assert_eq!(t.reg_name(Reg(14)), "lr");
        assert!(t.fixed_at_call(Reg(13)));
        assert!(t.fixed_at_call(Reg(14)));
        assert!(!t.fixed_at_call(Reg(0)));
    }

    #[test]
    fn detection() {
        assert_eq!(
            Target::detect("sum:\n  mov x2, #0\n  cbz x1, .L\n"),
            Some(Target::Aarch64)
        );
        assert_eq!(
            Target::detect("sum:\n  li a2, 0\n  beqz a1, .L\n"),
            Some(Target::Riscv64)
        );
        assert_eq!(
            Target::detect("copy_pair:\n  ldrd r2, r1, [r1]\n  strd r2, r1, [r0]\n  bx lr\n"),
            Some(Target::Thumb)
        );
        assert_eq!(
            Target::detect(
                ".syntax unified\n.thumb\nf:\n  b .L\n.L:\n  adds r0, r0, #1\n  bx lr\n"
            ),
            Some(Target::Thumb)
        );
        assert_eq!(Target::detect("#! target thumb\n"), Some(Target::Thumb));
        assert_eq!(Target::detect("  .text\n  ret\n"), None);
        assert_eq!(
            Target::detect("bump:\n  add w0, w0, #7\n  ret\n"),
            Some(Target::Aarch64)
        );
        assert_eq!(Target::detect("f:\n  add x10, x11, x12\n  ret\n"), None);
    }
}
