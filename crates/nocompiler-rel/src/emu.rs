//! A concrete interpreter of the profile (RV64IM + Zba + Zbb) for sampling runs.
//!
//! Memory is lazy: a byte never written reads as a fixed pseudo-random function of its address,
//! so any pointer an input holds can be read, and both functions of a pair see the same memory.
//! Not trusted: it only proposes invariants, which the Lean checker verifies.

use nocompiler_rv::isa::{BrOp, IOp, Instr, LdOp, ROp, RWOp, ShOp, ShWOp, StOp, UOp};
use std::collections::HashMap;

#[derive(Clone, Debug)]
pub struct Mem {
    pub seed: u64,
    pub written: HashMap<u64, u8>,
    /// The entry sp and the window below it whose writes are kept apart (the stack slots).
    pub window: (u64, u64),
    pub stack: std::collections::BTreeMap<u64, u8>,
    /// Every access: address, width, whether a store.
    pub log: Vec<(u64, u64, bool)>,
    /// The stores outside the stack window so far: (address, width, value).
    pub outside: Vec<(u64, u64, u64)>,
}

fn mix(mut x: u64) -> u64 {
    x ^= x >> 33;
    x = x.wrapping_mul(0xff51afd7ed558ccd);
    x ^= x >> 33;
    x = x.wrapping_mul(0xc4ceb9fe1a85ec53);
    x ^ (x >> 33)
}

impl Mem {
    pub fn new(seed: u64) -> Mem {
        Mem {
            seed,
            written: HashMap::new(),
            window: (0, 0),
            stack: Default::default(),
            log: Vec::new(),
            outside: Vec::new(),
        }
    }
    pub fn byte(&self, a: u64) -> u8 {
        match self.written.get(&a) {
            Some(b) => *b,
            None => (mix(a ^ self.seed) & 0xff) as u8,
        }
    }
    pub fn read(&self, a: u64, w: u64) -> u64 {
        (0..w).fold(0u64, |acc, i| {
            acc | (self.byte(a.wrapping_add(i)) as u64) << (8 * i)
        })
    }
    pub fn write(&mut self, a: u64, w: u64, v: u64) {
        let d0 = self.window.0.wrapping_sub(a);
        if !(1..=self.window.1).contains(&d0) {
            self.outside.push((a, w, v));
        }
        for i in 0..w {
            let x = a.wrapping_add(i);
            let b = (v >> (8 * i)) as u8;
            self.written.insert(x, b);
            let d = self.window.0.wrapping_sub(x);
            if (1..=self.window.1).contains(&d) {
                self.stack.insert(d, b);
            }
        }
    }
}

/// A function's code: the words from `base`, the function's range `[lo, hi)`.
pub struct Code {
    pub base: u64,
    pub words: Vec<u32>,
    pub lo: u64,
    pub hi: u64,
    /// The functions it calls (`[addr, addr + size)`), run as part of it.
    pub extra: Vec<(u64, u64)>,
}

impl Code {
    pub(crate) fn word(&self, pc: u64) -> Option<u32> {
        if pc < self.base || pc % 4 != 0 {
            return None;
        }
        let i = usize::try_from((pc - self.base) / 4).ok()?;
        self.words.get(i).copied()
    }
    pub fn instr(&self, pc: u64) -> Option<Instr> {
        self.word(pc).and_then(nocompiler_rv::isa::decode)
    }
    pub fn contains(&self, pc: u64) -> bool {
        (self.lo <= pc && pc < self.hi) || self.extra.iter().any(|&(a, n)| a <= pc && pc < a + n)
    }
}

#[derive(Clone, Debug)]
pub struct State {
    pub pc: u64,
    pub regs: [u64; 32],
    pub mem: Mem,
}

/// The state at a marked point.
#[derive(Clone, Debug)]
pub struct Mark {
    pub pc: u64,
    pub regs: [u64; 32],
    /// How many stores outside the stack were made before it.
    pub outside: usize,
    /// Stack bytes written so far, by distance below the entry sp.
    pub stack: Vec<(u64, u8)>,
}

pub enum Stop {
    Returned,
    /// Left the function other than by the return, a fault, an `ecall`, or out of steps.
    Abandoned,
}

fn sext(v: u64, bits: u32) -> u64 {
    let s = 64 - bits;
    (((v << s) as i64) >> s) as u64
}
fn sx32(v: u64) -> u64 {
    sext(v & 0xffff_ffff, 32)
}

pub fn rop_pub(op: ROp, x: u64, y: u64) -> u64 {
    rop(op, x, y)
}

fn rop(op: ROp, x: u64, y: u64) -> u64 {
    let sh = (y & 63) as u32;
    match op {
        ROp::Add => x.wrapping_add(y),
        ROp::Sub => x.wrapping_sub(y),
        ROp::Sll => x << sh,
        ROp::Slt => ((x as i64) < (y as i64)) as u64,
        ROp::Sltu => (x < y) as u64,
        ROp::Xor => x ^ y,
        ROp::Srl => x >> sh,
        ROp::Sra => ((x as i64) >> sh) as u64,
        ROp::Or => x | y,
        ROp::And => x & y,
        ROp::Mul => x.wrapping_mul(y),
        ROp::Mulh => (((x as i64 as i128) * (y as i64 as i128)) >> 64) as u64,
        ROp::Mulhsu => (((x as i64 as i128) * (y as i128)) >> 64) as u64,
        ROp::Mulhu => (((x as u128) * (y as u128)) >> 64) as u64,
        ROp::Div => {
            if y == 0 {
                u64::MAX
            } else if x as i64 == i64::MIN && y as i64 == -1 {
                x
            } else {
                ((x as i64) / (y as i64)) as u64
            }
        }
        ROp::Divu => x.checked_div(y).unwrap_or(u64::MAX),
        ROp::Rem => {
            if y == 0 {
                x
            } else if x as i64 == i64::MIN && y as i64 == -1 {
                0
            } else {
                ((x as i64) % (y as i64)) as u64
            }
        }
        ROp::Remu => {
            if y == 0 {
                x
            } else {
                x % y
            }
        }
        ROp::Sh1add => (x << 1).wrapping_add(y),
        ROp::Sh2add => (x << 2).wrapping_add(y),
        ROp::Sh3add => (x << 3).wrapping_add(y),
        ROp::Andn => x & !y,
        ROp::Orn => x | !y,
        ROp::Xnor => !(x ^ y),
        ROp::Max => (x as i64).max(y as i64) as u64,
        ROp::Maxu => x.max(y),
        ROp::Min => (x as i64).min(y as i64) as u64,
        ROp::Minu => x.min(y),
        ROp::Rol => x.rotate_left(sh),
        ROp::Ror => x.rotate_right(sh),
    }
}

fn rwop(op: RWOp, x: u64, y: u64) -> u64 {
    let (a, b) = (x as u32, y as u32);
    let sh = y as u32 & 31;
    match op {
        RWOp::Addw => sx32(a.wrapping_add(b) as u64),
        RWOp::Subw => sx32(a.wrapping_sub(b) as u64),
        RWOp::Sllw => sx32((a << sh) as u64),
        RWOp::Srlw => sx32((a >> sh) as u64),
        RWOp::Sraw => sx32(((a as i32) >> sh) as u32 as u64),
        RWOp::Mulw => sx32(a.wrapping_mul(b) as u64),
        RWOp::Divw => {
            let r = if b == 0 {
                -1i32
            } else if a as i32 == i32::MIN && b as i32 == -1 {
                i32::MIN
            } else {
                (a as i32) / (b as i32)
            };
            r as i64 as u64
        }
        RWOp::Divuw => sx32(a.checked_div(b).unwrap_or(u32::MAX) as u64),
        RWOp::Remw => {
            let r = if b == 0 {
                a as i32
            } else if a as i32 == i32::MIN && b as i32 == -1 {
                0
            } else {
                (a as i32) % (b as i32)
            };
            r as i64 as u64
        }
        RWOp::Remuw => sx32(if b == 0 { a } else { a % b } as u64),
        RWOp::Adduw => (a as u64).wrapping_add(y),
        RWOp::Sh1adduw => ((a as u64) << 1).wrapping_add(y),
        RWOp::Sh2adduw => ((a as u64) << 2).wrapping_add(y),
        RWOp::Sh3adduw => ((a as u64) << 3).wrapping_add(y),
        RWOp::Rolw => sx32(a.rotate_left(sh) as u64),
        RWOp::Rorw => sx32(a.rotate_right(sh) as u64),
    }
}

fn uop(op: UOp, x: u64) -> u64 {
    match op {
        UOp::Clz => x.leading_zeros() as u64,
        UOp::Ctz => x.trailing_zeros() as u64,
        UOp::Cpop => x.count_ones() as u64,
        UOp::Clzw => (x as u32).leading_zeros() as u64,
        UOp::Ctzw => (x as u32).trailing_zeros() as u64,
        UOp::Cpopw => (x as u32).count_ones() as u64,
        UOp::Sextb => sext(x & 0xff, 8),
        UOp::Sexth => sext(x & 0xffff, 16),
        UOp::Zexth => x & 0xffff,
        UOp::Rev8 => x.swap_bytes(),
        UOp::Orcb => (0..8).fold(0u64, |acc, i| {
            if (x >> (8 * i)) & 0xff != 0 {
                acc | 0xff << (8 * i)
            } else {
                acc
            }
        }),
    }
}

fn branch(op: BrOp, x: u64, y: u64) -> bool {
    match op {
        BrOp::Beq => x == y,
        BrOp::Bne => x != y,
        BrOp::Blt => (x as i64) < (y as i64),
        BrOp::Bge => (x as i64) >= (y as i64),
        BrOp::Bltu => x < y,
        BrOp::Bgeu => x >= y,
    }
}

impl State {
    fn set(&mut self, r: nocompiler_rv::isa::Reg, v: u64) {
        if r.0 != 0 {
            self.regs[r.0 as usize] = v;
        }
    }
    fn get(&self, r: nocompiler_rv::isa::Reg) -> u64 {
        self.regs[r.0 as usize]
    }

    /// One instruction; `false` when there is none to run (fault, `ecall`, `unimp`).
    pub fn step(&mut self, code: &Code) -> bool {
        let Some(i) = code.instr(self.pc) else {
            return false;
        };
        let pc = self.pc;
        let mut next = pc.wrapping_add(4);
        match i {
            Instr::Lui(rd, imm) => self.set(rd, sext((imm.value as u64) << 12, 32)),
            Instr::Auipc(rd, imm) => {
                self.set(rd, pc.wrapping_add(sext((imm.value as u64) << 12, 32)))
            }
            Instr::Jal(rd, imm) => {
                self.set(rd, next);
                next = pc.wrapping_add(imm.signed() as u64);
            }
            Instr::Jalr(rd, rs1, imm) => {
                let t = self.get(rs1).wrapping_add(imm.signed() as u64) & !1;
                self.set(rd, next);
                next = t;
            }
            Instr::Branch(op, a, b, imm) => {
                if branch(op, self.get(a), self.get(b)) {
                    next = pc.wrapping_add(imm.signed() as u64);
                }
            }
            Instr::Load(op, rd, rs1, imm) => {
                let a = self.get(rs1).wrapping_add(imm.signed() as u64);
                let w = op.width();
                self.mem.log.push((a, w, false));
                let v = self.mem.read(a, w);
                let v = match op {
                    LdOp::Lb => sext(v, 8),
                    LdOp::Lh => sext(v, 16),
                    LdOp::Lw => sext(v, 32),
                    _ => v,
                };
                self.set(rd, v);
            }
            // the decoder's order: base register, then the stored register
            Instr::Store(op, rs1, rs2, imm) => {
                let a = self.get(rs1).wrapping_add(imm.signed() as u64);
                let w = match op {
                    StOp::Sb => 1,
                    StOp::Sh => 2,
                    StOp::Sw => 4,
                    StOp::Sd => 8,
                };
                let v = self.get(rs2);
                self.mem.log.push((a, w, true));
                self.mem.write(a, w, v);
            }
            Instr::IOp(op, rd, rs1, imm) => {
                let x = self.get(rs1);
                let k = imm.signed() as u64;
                let v = match op {
                    IOp::Addi => x.wrapping_add(k),
                    IOp::Slti => ((x as i64) < (k as i64)) as u64,
                    IOp::Sltiu => (x < k) as u64,
                    IOp::Xori => x ^ k,
                    IOp::Ori => x | k,
                    IOp::Andi => x & k,
                };
                self.set(rd, v);
            }
            Instr::Addiw(rd, rs1, imm) => {
                self.set(rd, sx32(self.get(rs1).wrapping_add(imm.signed() as u64)))
            }
            Instr::Shift(op, rd, rs1, imm) => {
                let x = self.get(rs1);
                let n = imm.value & 63;
                let v = match op {
                    ShOp::Slli => x << n,
                    ShOp::Srli => x >> n,
                    ShOp::Srai => ((x as i64) >> n) as u64,
                    ShOp::Rori => x.rotate_right(n),
                    ShOp::Slliuw => (x & 0xffff_ffff) << n,
                };
                self.set(rd, v);
            }
            Instr::ShiftW(op, rd, rs1, imm) => {
                let x = self.get(rs1) as u32;
                let n = imm.value & 31;
                let v = match op {
                    ShWOp::Slliw => x << n,
                    ShWOp::Srliw => x >> n,
                    ShWOp::Sraiw => ((x as i32) >> n) as u32,
                    ShWOp::Roriw => x.rotate_right(n),
                };
                self.set(rd, sx32(v as u64));
            }
            Instr::ROp(op, rd, a, b) => self.set(rd, rop(op, self.get(a), self.get(b))),
            Instr::RWOp(op, rd, a, b) => self.set(rd, rwop(op, self.get(a), self.get(b))),
            Instr::UOp(op, rd, a) => self.set(rd, uop(op, self.get(a))),
            Instr::Ecall | Instr::Unimp => return false,
        }
        self.pc = next;
        true
    }

    /// Run until the return (`ret`, the return address it was entered with), recording the
    /// registers and the stack bytes written (within `window` below `sp0`) at the `marks`.
    pub fn run(
        &mut self,
        code: &Code,
        marks: &[u64],
        fuel: usize,
        ret: u64,
        sp0: u64,
        window: u64,
    ) -> (Stop, Vec<Mark>) {
        let mut seen = Vec::new();
        self.mem.window = (sp0, window);
        for _ in 0..fuel {
            if self.pc == ret {
                return (Stop::Returned, seen);
            }
            if !code.contains(self.pc) {
                return (Stop::Abandoned, seen);
            }
            if marks.contains(&self.pc) {
                seen.push(Mark {
                    pc: self.pc,
                    regs: self.regs,
                    outside: self.mem.outside.len(),
                    stack: self.mem.stack.iter().map(|(a, b)| (*a, *b)).collect(),
                });
            }
            if !self.step(code) {
                return (Stop::Abandoned, seen);
            }
        }
        (Stop::Abandoned, seen)
    }
}
