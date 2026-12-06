//! Bounded concrete samples for AArch64 certificate proposals.
//! The relational checker, not the trace interpreter, decides every obligation.

use nocompiler_arch::{Flow, Insn};
use nocompiler_core::{Addr, AddrRange, Arch, MemoryMap, Perms, Segment};
use nocompiler_ir::{
    interp::{Machine, Step, step},
    lift::aarch64::{gpr_offset, lift, sp_offset},
    op::{IrOp, Op, Space},
};

use crate::{
    emu::Mark,
    infer::{Registers, Rng, Run, buffer_facts_for, buffers_of, loop_candidates, loop_points},
    prove::Side,
    relcert::REGS_A64,
};

const ABI: Registers = Registers {
    names: &REGS_A64,
    first: 0,
    end: 32,
    arg_start: 0,
    prefer_equal: true,
    affine: true,
};
const SP: usize = 31;
const LINK: usize = 30;
const MAX_INSNS: u64 = 256;
const FUEL: u64 = 1024;
const STACK: u64 = 4096;
const BUFFER: u64 = 2048;

fn offset(r: usize) -> u64 {
    if r == SP {
        sp_offset()
    } else {
        gpr_offset(r as u8)
    }
}

/// The function's code (first segment) and the code of the functions it calls (run as part of
/// it, as in the checker's domain).
struct Cfg {
    segs: Vec<Seg>,
}

struct Seg {
    entry: u64,
    insns: Vec<(Insn, Option<u64>)>,
}

impl Cfg {
    fn new(side: &Side) -> Result<Self, String> {
        let n = side.size / 4;
        if n == 0 || side.size % 4 != 0 {
            return Err("expected a nonempty, aligned function".into());
        }
        let ranges: Vec<(u64, u64)> = std::iter::once((side.entry, side.size))
            .chain(side.callees.iter().map(|c| (c.0, c.1)))
            .collect();
        let mut segs = Vec::new();
        for &(entry, size) in &ranges {
            let start = entry
                .checked_sub(side.base)
                .filter(|n| n % 4 == 0)
                .ok_or("entry is outside the aligned code image")?
                / 4;
            let words = side
                .words
                .get(start as usize..(start + size / 4) as usize)
                .ok_or("function is outside the code image")?;
            segs.push(Self::seg(entry, words, &ranges)?);
        }
        Ok(Self { segs })
    }

    #[cfg(test)]
    fn from_words(entry: u64, words: &[u32]) -> Result<Self, String> {
        let ranges = [(entry, 4 * words.len() as u64)];
        Ok(Self {
            segs: vec![Self::seg(entry, words, &ranges)?],
        })
    }

    fn seg(entry: u64, words: &[u32], ranges: &[(u64, u64)]) -> Result<Seg, String> {
        entry
            .checked_add(4 * words.len() as u64)
            .ok_or("function address overflow")?;
        let inside = |t: u64| ranges.iter().any(|&(a, n)| a <= t && t < a + n);
        let mut insns = Vec::new();
        for (i, word) in words.iter().enumerate() {
            let pc = Addr(entry + 4 * i as u64);
            let insn = nocompiler_arch::decode(&Arch::AArch64, &word.to_le_bytes(), pc)
                .ok_or_else(|| format!("decode failed at {pc}"))?;
            let target = match insn.flow {
                Flow::Branch(t) | Flow::CondBranch(t) if inside(t.get()) => Some(t.get()),
                // a call to a function run as part of this one returns to the next instruction
                Flow::Call(t) if inside(t.get()) => None,
                Flow::Next | Flow::Return => None,
                _ => return Err(format!("unsupported control flow at {pc}")),
            };
            insns.push((insn, target));
        }
        Ok(Seg { entry, insns })
    }

    fn loops(&self) -> Vec<Vec<u64>> {
        let mut out = Vec::new();
        for seg in &self.segs {
            let insn = |pc: u64| &seg.insns[((pc - seg.entry) / 4) as usize].0;
            out.extend(loop_points(
                seg.entry,
                seg.entry + 4 * seg.insns.len() as u64,
                |pc| seg.insns[((pc - seg.entry) / 4) as usize].1,
                |pc| !matches!(insn(pc).flow, Flow::Branch(_) | Flow::Return),
                // `b.cond` reads the flags, which a cut does not relate: the instruction before it
                |pc| {
                    let i = insn(pc);
                    if matches!(i.flow, Flow::CondBranch(_)) && i.mnemonic.starts_with("b.") {
                        pc - 4
                    } else {
                        pc
                    }
                },
            ));
        }
        out
    }
}

struct Program {
    entry: u64,
    segs: Vec<(u64, Vec<Vec<IrOp>>)>,
}

#[derive(Debug, PartialEq, Eq)]
enum TraceFailure {
    FuelExhausted,
    Incomplete,
}

impl Program {
    fn new(cfg: &Cfg) -> Result<Self, String> {
        if cfg.segs.iter().map(|s| s.insns.len() as u64).sum::<u64>() > MAX_INSNS {
            return Err(format!(
                "sampling supports at most {MAX_INSNS} instructions per side"
            ));
        }
        let mut segs = Vec::new();
        for seg in &cfg.segs {
            let mut insns = Vec::new();
            for (i, (insn, _)) in seg.insns.iter().enumerate() {
                let pc = Addr(seg.entry + 4 * i as u64);
                let mut lifted = lift(insn);
                if matches!(insn.flow, Flow::Call(_)) {
                    // the callee runs here (`Cfg` admits only calls into the segments): keep the
                    // link write and the call, not the caller-saved clobbers of an opaque call
                    lifted.ops.truncate(2);
                }
                if !lifted.complete
                    || lifted.ops.iter().any(|op| {
                        op.op == Op::Undefine
                            || op.out.iter().chain(op.inputs()).any(|v| {
                                v.space == Space::Register
                                    && v.offset >= nocompiler_ir::lift::aarch64::vec_offset(0)
                            })
                    })
                {
                    return Err(format!("unsupported integer lift at {pc}"));
                }
                insns.push(lifted.ops);
            }
            segs.push((seg.entry, insns));
        }
        Ok(Self {
            entry: cfg.segs[0].entry,
            segs,
        })
    }

    fn at(&self, pc: u64) -> Option<&[IrOp]> {
        self.segs.iter().find_map(|(entry, insns)| {
            let d = pc.checked_sub(*entry)?;
            if d % 4 != 0 {
                return None;
            }
            insns.get((d / 4) as usize).map(Vec::as_slice)
        })
    }

    fn trace<'a>(
        &self,
        entry: &[u64; 32],
        memory: &'a MemoryMap,
        loops: &[Vec<u64>],
        zone: u64,
    ) -> Result<(Machine<'a>, Vec<Mark>), TraceFailure> {
        let mut m = Machine::over(memory);
        m.log = Some(Vec::new());
        for (r, &value) in entry.iter().enumerate() {
            m.set_reg(offset(r), 8, value);
        }
        let mut marks = Vec::new();
        let mut pc = self.entry;
        let mut stack_bytes = 0;
        for _ in 0..FUEL {
            let ops = self.at(pc).ok_or(TraceFailure::Incomplete)?;
            if loops.iter().flatten().any(|&p| p == pc) {
                let stack: Vec<_> = m
                    .written()
                    .range(entry[SP] - zone..entry[SP])
                    .map(|(&a, &b)| (entry[SP] - a, b))
                    .collect();
                stack_bytes += stack.len();
                if stack_bytes > 16_384 {
                    return Err(TraceFailure::Incomplete);
                }
                marks.push(Mark {
                    pc,
                    regs: std::array::from_fn(|r| m.reg(offset(r), 8)),
                    outside: 0, // Only used for straight-line cut discovery.
                    stack,
                });
            }
            pc += 4;
            m.end_instruction();
            for op in ops {
                let action = step(&mut m, op);
                if !m.unknown_reads.is_empty() {
                    return Err(TraceFailure::Incomplete);
                }
                match action {
                    Step::Next => {}
                    Step::Jump(t) => {
                        pc = t.get();
                        break;
                    }
                    Step::Leave(t) if t.get() == entry[LINK] => return Ok((m, marks)),
                    // a call into, and the return from, a function run as part of this one
                    Step::Call(t) | Step::Leave(t) if self.at(t.get()).is_some() => {
                        pc = t.get();
                        break;
                    }
                    _ => return Err(TraceFailure::Incomplete),
                }
            }
        }
        Err(TraceFailure::FuelExhausted)
    }
}

fn sample_input(rng: &mut Rng) -> ([u64; 32], MemoryMap) {
    let mut entry = std::array::from_fn(|_| rng.next());
    entry[SP] = 0x7000_0000 - 16 * rng.below(64);
    entry[LINK] = 0x4000_0000 + 4 * rng.below(1 << 20);
    let mut mem = MemoryMap::new();
    let mut seed = |start, len| {
        let bytes = (0..len)
            .step_by(8)
            .flat_map(|_| rng.next().to_le_bytes())
            .collect();
        let range = AddrRange::sized(Addr(start), len).unwrap();
        mem.add(Segment::new(range, Perms::new(true, true, false), "sample", 0, bytes).unwrap());
    };
    seed(entry[SP] - STACK, STACK);
    // Mix short counts with buffers at separate bases. Vary their alignment in
    // the seeded range so that the affine solver sees more than page-aligned pointers.
    for (r, value) in entry.iter_mut().enumerate().skip(ABI.arg_start).take(8) {
        if *value & 1 == 0 {
            // short counts, and some up to 64 (the buffer facts' extents come from these runs)
            *value = (*value >> 32) % if *value & 2 == 0 { 17 } else { 65 };
        } else {
            let base = 0x1000_0000 + (r as u64) * 0x0100_0000 + ((*value >> 32) % 1024) * 4096;
            *value = base + 8 + (*value >> 16) % 64;
            seed(base, BUFFER);
        }
    }
    (entry, mem)
}

fn same_observation(
    l: &Machine<'_>,
    r: &Machine<'_>,
    outs: &[u8],
    sp: u64,
    zone: u64,
    mem: &MemoryMap,
) -> bool {
    let byte = |m: &Machine<'_>, a| {
        m.written()
            .get(&a)
            .copied()
            .or_else(|| mem.slice(Addr(a), 1).map(|b| b[0]))
    };
    outs.iter()
        .all(|&q| l.reg(offset(q as usize), 8) == r.reg(offset(q as usize), 8))
        && l.written()
            .keys()
            .chain(r.written().keys())
            .all(|&a| (sp - zone..sp).contains(&a) || byte(l, a) == byte(r, a))
}

pub(crate) struct InferenceFailure {
    pub code: &'static str,
    pub message: String,
}

impl InferenceFailure {
    pub(crate) fn new(code: &'static str, message: impl Into<String>) -> Self {
        Self {
            code,
            message: message.into(),
        }
    }
}

pub(crate) fn propose(
    l: &Side,
    r: &Side,
    outs: &[u8],
    zone: u64,
) -> Result<Vec<String>, InferenceFailure> {
    let inspect =
        |side| Cfg::new(side).map_err(|err| InferenceFailure::new("unsupported_cfg", err));
    let (l, r) = (inspect(l)?, inspect(r)?);
    let (ll, lr) = (l.loops(), r.loops());
    if ll.len() != lr.len() {
        return Err(InferenceFailure::new(
            "different_loop_structures",
            format!(
                "detected {} left and {} right loop headers",
                ll.len(),
                lr.len()
            ),
        ));
    }
    let head = format!(
        "outs {}\nzone {zone}\n",
        outs.iter()
            .map(|&q| ABI.names[q as usize])
            .collect::<Vec<_>>()
            .join(" ")
    );
    if ll.is_empty() {
        return Ok(vec![head]);
    }
    if zone > STACK {
        return Err(InferenceFailure::new(
            "unsupported_sampling",
            format!("sampling supports a stack zone of at most {STACK} bytes"),
        ));
    }
    let runs = sample_runs(&l, &r, &ll, &lr, outs, zone)?;
    // the buffers the samples access: entry facts (no wrap, no overlap with each other or the
    // stack), as on RV64 (`infer::buffer_facts`)
    let mut head = head;
    for f in buffer_facts_for(&a64_buffers(&runs, zone), zone, ABI.names) {
        head += &format!("pre {f}\n");
    }
    let candidates = loop_candidates(&runs, &ll, &lr, &head, ABI);
    if candidates.is_empty() {
        return Err(InferenceFailure::new(
            "no_loop_cut_alignment",
            "no loop cut alignment found in the clean samples",
        ));
    }
    Ok(candidates)
}

/// Paired sample runs of both sides (the loop points marked), at least 3.
fn sample_runs(
    l: &Cfg,
    r: &Cfg,
    ll: &[Vec<u64>],
    lr: &[Vec<u64>],
    outs: &[u8],
    zone: u64,
) -> Result<Vec<Run>, InferenceFailure> {
    let (ll, lr) = (ll.to_vec(), lr.to_vec());
    let lift =
        |cfg| Program::new(cfg).map_err(|err| InferenceFailure::new("unsupported_sampling", err));
    let (l, r) = (lift(l)?, lift(r)?);
    let mut rng = Rng(1);
    let mut runs = Vec::new();
    // Sampling only filters the data used to suggest invariants. In particular
    // a mismatch supplies neither a precondition nor a counterexample.
    let mut marks = 0;
    let mut fuel_pairs = 0;
    let mut attempts = 0;
    for _ in 0..128 {
        attempts += 1;
        let (entry, memory) = sample_input(&mut rng);
        match (
            l.trace(&entry, &memory, &ll, zone),
            r.trace(&entry, &memory, &lr, zone),
        ) {
            (Ok((mut ml, left)), Ok((mut mr, right)))
                if same_observation(&ml, &mr, outs, entry[SP], zone, &memory) =>
            {
                marks += left.len() + right.len();
                let mut log = ml.log.take().unwrap_or_default();
                log.extend(mr.log.take().unwrap_or_default());
                runs.push(Run {
                    entry,
                    log,
                    left,
                    right,
                });
                if marks >= 8192 {
                    break;
                }
            }
            (Err(TraceFailure::FuelExhausted), _) | (_, Err(TraceFailure::FuelExhausted)) => {
                fuel_pairs += 1;
            }
            _ => {}
        }
    }
    if runs.len() < 3 {
        let code = if fuel_pairs == attempts {
            "sampling_fuel_exhausted"
        } else {
            "insufficient_usable_samples"
        };
        return Err(InferenceFailure::new(
            code,
            format!(
                "needed at least 3 usable sample pairs, got {} of {attempts}; {fuel_pairs} pairs hit the sampling fuel limit",
                runs.len()
            ),
        ));
    }
    Ok(runs)
}

/// The buffers of the runs, each extent rounded up to twice a power of two: a sampled maximum
/// count is below the precondition's bound (`x1 <=u 64`), and a larger extent only strengthens
/// the entry fact (the caller's buffers are further from the stack).
fn a64_buffers(runs: &[Run], zone: u64) -> Vec<(usize, u64, bool)> {
    buffers_of(runs, zone, SP, ABI.arg_start)
        .into_iter()
        .map(|(q, l, w)| (q, 2 * l.next_power_of_two(), w))
        .collect()
}

/// The buffer entry facts of a pair (certificate notation), from sample runs; none when the
/// pair has no loops or cannot be sampled. For the Lean proposer, which takes them as `pre`.
pub(crate) fn buffer_pre(l: &Side, r: &Side, outs: &[u8], zone: u64) -> Vec<String> {
    let (Ok(l), Ok(r)) = (Cfg::new(l), Cfg::new(r)) else {
        return vec![];
    };
    let (ll, lr) = (l.loops(), r.loops());
    if ll.is_empty() && lr.is_empty() || zone > STACK {
        return vec![];
    }
    match sample_runs(&l, &r, &ll, &lr, outs, zone) {
        Ok(runs) => buffer_facts_for(&a64_buffers(&runs, zone), zone, ABI.names),
        Err(_) => vec![],
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn records_loop_visits_and_stack_writes() {
        let cfg = Cfg::from_words(
            0x1000,
            &[
                0xd10043ff, // sub sp, sp, #16
                0xf90003e0, // str x0, [sp]
                0xf94003e0, // ldr x0, [sp]
                0xf1000421, // subs x1, x1, #1
                0x54ffffc1, // b.ne back to the load
                0x910043ff, // add sp, sp, #16
                0xd65f03c0, // ret
            ],
        )
        .unwrap();
        let mut entry = [0; 32];
        entry[0] = 0x1234;
        entry[1] = 3;
        entry[LINK] = 0x2000;
        entry[SP] = 0x8000;
        let memory = MemoryMap::new();
        let loops = cfg.loops();
        let p = Program::new(&cfg).unwrap();
        assert_eq!(loops, vec![vec![0x1008, 0x100c]]);
        let (end, marks) = p.trace(&entry, &memory, &loops, 16).unwrap();
        assert_eq!(
            marks
                .iter()
                .filter(|m| m.pc == 0x1008)
                .map(|m| m.regs[1])
                .collect::<Vec<_>>(),
            [3, 2, 1]
        );
        assert_eq!(marks[0].regs[SP], 0x7ff0);
        assert_eq!(marks[0].stack[..2], [(16, 0x34), (15, 0x12)]);
        assert_eq!(end.reg(offset(0), 8), entry[0]);
        assert_eq!(end.reg(offset(SP), 8), entry[SP]);
    }

    #[test]
    fn abandons_incomplete_traces() {
        let mut entry = [0; 32];
        entry[SP] = 0x8000;
        entry[LINK] = 0x2000;
        let memory = MemoryMap::new();
        for (words, expected) in [
            (&[0x14000000][..], TraceFailure::FuelExhausted), // b .
            (&[0xd65f0000][..], TraceFailure::Incomplete),    // ret x0
            (&[0xf94003e0, 0xd65f03c0][..], TraceFailure::Incomplete), // unseeded read
        ] {
            let cfg = Cfg::from_words(0x1000, words).unwrap();
            let p = Program::new(&cfg).unwrap();
            assert_eq!(
                p.trace(&entry, &memory, &cfg.loops(), 0).err(),
                Some(expected)
            );
        }
        let cfg = Cfg::from_words(0x1000, &[0x1e602800]).unwrap(); // fadd d0, d0, d0
        assert!(cfg.loops().is_empty());
        assert!(Program::new(&cfg).is_err());
    }
}
