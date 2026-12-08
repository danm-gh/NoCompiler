//! Bounded concrete samples for Thumb-2 (ARMv7-M) certificate proposals: the Rust counterpart
//! of `Armv7em.Rel.infer` (docs/implementation/relational-checker.md). The relational checker, not the trace
//! interpreter, decides every obligation. The same scheme as `a64_infer.rs`: loop heads from the
//! control flow (mixed 16/32-bit instructions), concrete runs of both sides from the same entry
//! state, and `infer::loop_candidates` for the cuts.

use nocompiler_arch::{Flow, Insn};
use nocompiler_core::{Addr, AddrRange, MemoryMap, Perms, Segment};
use nocompiler_ir::{
    interp::{Machine, Step, step},
    lift::arm::{gpr_offset, lift_mode, vec_offset},
    op::{IrOp, Op, Space},
};

use crate::{
    a64_infer::InferenceFailure,
    emu::Mark,
    infer::{Registers, Rng, Run, loop_candidates, loop_points_at},
    prove::Side,
    relcert::REGS_THUMB,
};

const ABI: Registers = Registers {
    names: &REGS_THUMB,
    first: 0,
    end: 15,
    arg_start: 0,
    prefer_equal: true,
    affine: false,
};
const SP: usize = 13;
const LINK: usize = 14;
const MAX_INSNS: usize = 512;
const FUEL: u64 = 2048;
const STACK: u64 = 4096;
const BUFFER: u64 = 2048;

/// The instructions of the function and of the functions it calls (run as part of it, as in
/// the checker's domain), by address (`target`: a direct branch inside them).
struct Cfg {
    pcs: Vec<u64>,
    insns: Vec<(Insn, Option<u64>)>,
}

impl Cfg {
    fn new(side: &Side) -> Result<Self, String> {
        if side.size == 0 || side.size % 2 != 0 || side.entry % 2 != 0 {
            return Err("expected a nonempty, halfword-aligned function".into());
        }
        let ranges: Vec<(u64, u64)> = std::iter::once((side.entry, side.size))
            .chain(side.callees.iter().map(|c| (c.0, c.1)))
            .collect();
        let inside = |t: u64| ranges.iter().any(|&(a, n)| a <= t && t < a + n);
        let half = |a: u64| -> Option<u16> {
            let i = usize::try_from(a.checked_sub(side.base)? / 2).ok()?;
            side.halfwords.get(i).copied()
        };
        let mut code = Vec::new();
        for &(start, size) in &ranges {
            if start % 2 != 0 || size % 2 != 0 {
                return Err(format!("callee at {start:#x} is not halfword-aligned"));
            }
            let end = start + size;
            let mut pc = start;
            // the IT state across the straight-line decode (a branch target is never in a block)
            let mut cursor = nocompiler_arch::arm::Thumb::new();
            while pc < end {
                let h0 = half(pc).ok_or("function is outside the code image")?;
                let mut bytes = h0.to_le_bytes().to_vec();
                if let Some(h1) = half(pc + 2) {
                    bytes.extend(h1.to_le_bytes());
                }
                let insn = cursor
                    .decode(&bytes, Addr(pc))
                    .ok_or_else(|| format!("decode failed at {pc:#x}"))?;
                let target = match insn.flow {
                    Flow::Branch(t) | Flow::CondBranch(t) if inside(t.get()) => Some(t.get()),
                    // a call to a function run as part of this one returns to the next instruction
                    Flow::Call(t) if inside(t.get()) => None,
                    Flow::Next | Flow::Return => None,
                    _ => return Err(format!("unsupported control flow at {pc:#x}")),
                };
                // a conditional return (in an IT block) falls through when the condition fails
                let target = match (target, insn.flow) {
                    (None, Flow::Return) if conditional(&insn) => Some(insn.next().get()),
                    (t, _) => t,
                };
                let next = insn.next().get();
                if next <= pc {
                    return Err(format!("no progress at {pc:#x}"));
                }
                code.push((pc, (insn, target)));
                pc = next;
            }
        }
        code.sort_by_key(|c| c.0);
        code.dedup_by_key(|c| c.0);
        let (pcs, insns) = code.into_iter().unzip();
        Ok(Self { pcs, insns })
    }

    fn index(&self, pc: u64) -> Option<usize> {
        self.pcs.binary_search(&pc).ok()
    }

    fn loops(&self) -> Vec<Vec<u64>> {
        let at = |pc: u64| self.index(pc).map(|i| &self.insns[i]);
        loop_points_at(
            &self.pcs,
            |pc| at(pc).map_or(pc + 2, |x| x.0.next().get()),
            |pc| at(pc).and_then(|x| x.1),
            |pc| !at(pc).is_some_and(|x| matches!(x.0.flow, Flow::Branch(_) | Flow::Return)),
            // a conditional branch on the flags (not `cbz`/`cbnz`): the instruction before it
            |pc| match (at(pc), self.index(pc)) {
                (Some(x), Some(i))
                    if i > 0
                        && matches!(x.0.flow, Flow::CondBranch(_))
                        && !x.0.mnemonic.starts_with("cb") =>
                {
                    self.pcs[i - 1]
                }
                _ => pc,
            },
        )
    }
}

/// Whether an instruction carries a condition (its mnemonic's suffix, set inside an IT block).
fn conditional(insn: &Insn) -> bool {
    const CONDS: [&str; 16] = [
        "eq", "ne", "cs", "hs", "cc", "lo", "mi", "pl", "vs", "vc", "hi", "ls", "ge", "lt", "gt",
        "le",
    ];
    let m = insn.mnemonic.split('.').next().unwrap_or("");
    CONDS.iter().any(|c| m.len() > c.len() && m.ends_with(c))
}

#[derive(Debug, PartialEq, Eq)]
enum TraceFailure {
    FuelExhausted,
    Incomplete,
}

struct Program<'c> {
    cfg: &'c Cfg,
    entry: u64,
    ops: Vec<Vec<IrOp>>,
}

impl<'c> Program<'c> {
    fn new(cfg: &'c Cfg, entry: u64) -> Result<Self, String> {
        if cfg.insns.len() > MAX_INSNS {
            return Err(format!(
                "sampling supports at most {MAX_INSNS} instructions per side"
            ));
        }
        let mut ops = Vec::new();
        for (insn, _) in &cfg.insns {
            let mut lifted = lift_mode(insn, true);
            if matches!(insn.flow, Flow::Call(_)) {
                // the callee runs here (`Cfg` admits only calls into the function's callees):
                // keep the link write and the call, not the clobbers of an opaque call
                if let Some(k) = lifted.ops.iter().position(|op| op.op == Op::Undefine) {
                    lifted.ops.truncate(k);
                }
            }
            if !lifted.complete
                || lifted.ops.iter().any(|op| {
                    op.op == Op::Undefine
                        || op
                            .out
                            .iter()
                            .chain(op.inputs())
                            .any(|v| v.space == Space::Register && v.offset >= vec_offset(0))
                })
            {
                return Err(format!("unsupported integer lift at {}", insn.addr));
            }
            ops.push(lifted.ops);
        }
        Ok(Self { cfg, entry, ops })
    }

    fn trace<'a>(
        &self,
        entry: &[u64; 32],
        memory: &'a MemoryMap,
        loops: &[Vec<u64>],
        zone: u64,
    ) -> Result<(Machine<'a>, Vec<Mark>), TraceFailure> {
        let mut m = Machine::over(memory);
        for (r, &value) in entry.iter().enumerate().take(15) {
            m.set_reg(gpr_offset(r as u8), 4, value);
        }
        let mut marks = Vec::new();
        let mut pc = self.entry;
        let mut stack_bytes = 0;
        for _ in 0..FUEL {
            let i = self.cfg.index(pc).ok_or(TraceFailure::Incomplete)?;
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
                    regs: std::array::from_fn(|r| {
                        if r < 15 {
                            m.reg(gpr_offset(r as u8), 4)
                        } else {
                            0
                        }
                    }),
                    outside: 0,
                    stack,
                });
            }
            pc = self.cfg.insns[i].0.next().get();
            m.end_instruction();
            for op in &self.ops[i] {
                let action = step(&mut m, op);
                if !m.unknown_reads.is_empty() {
                    return Err(TraceFailure::Incomplete);
                }
                match action {
                    Step::Next => {}
                    Step::Jump(t) => {
                        pc = t.get() & !1;
                        break;
                    }
                    Step::Leave(t) if t.get() & !1 == entry[LINK] & !1 => return Ok((m, marks)),
                    // a call into, and the return from, a function run as part of this one
                    Step::Call(t) | Step::Leave(t) if self.cfg.index(t.get() & !1).is_some() => {
                        pc = t.get() & !1;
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
    let mut entry: [u64; 32] =
        std::array::from_fn(|r| if r < 15 { rng.next() & 0xffff_ffff } else { 0 });
    entry[SP] = 0x7000_0000 - 16 * rng.below(64);
    entry[LINK] = (0x4000_0000 + 4 * rng.below(1 << 20)) | 1;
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
    // short counts and buffers at separate bases (the AAPCS argument registers r0..r3)
    for (r, value) in entry.iter_mut().enumerate().take(4) {
        if *value & 1 == 0 {
            *value = (*value >> 16) % 17;
        } else {
            let base = 0x1000_0000 + (r as u64) * 0x0100_0000 + ((*value >> 8) % 1024) * 4096;
            *value = base + 4 + (*value >> 4) % 64 * 4;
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
        .all(|&q| l.reg(gpr_offset(q), 4) == r.reg(gpr_offset(q), 4))
        && l.written()
            .keys()
            .chain(r.written().keys())
            .all(|&a| (sp - zone..sp).contains(&a) || byte(l, a) == byte(r, a))
}

pub(crate) fn propose(
    l: &Side,
    r: &Side,
    outs: &[u8],
    zone: u64,
) -> Result<Vec<String>, InferenceFailure> {
    let head = format!(
        "outs {}\nzone {zone}\n",
        outs.iter()
            .map(|&q| ABI.names[q as usize])
            .collect::<Vec<_>>()
            .join(" ")
    );
    // code this decoder does not read (e.g. DSP instructions): the certificate without cuts,
    // which the Lean checker explores with its own decoder (and rejects if there is a loop)
    let (ls, rs) = (l, r);
    let (l, r) = match (Cfg::new(l), Cfg::new(r)) {
        (Ok(l), Ok(r)) => (l, r),
        _ => return Ok(vec![head]),
    };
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
    if ll.is_empty() {
        return Ok(vec![head]);
    }
    if zone > STACK {
        return Err(InferenceFailure::new(
            "unsupported_sampling",
            format!("sampling supports a stack zone of at most {STACK} bytes"),
        ));
    }
    let lift = |cfg, side: &Side| {
        Program::new(cfg, side.entry)
            .map_err(|err| InferenceFailure::new("unsupported_sampling", err))
    };
    let (pl, pr) = (lift(&l, ls)?, lift(&r, rs)?);
    let mut rng = Rng(1);
    let mut runs = Vec::new();
    let mut marks = 0;
    let mut fuel_pairs = 0;
    let mut attempts = 0;
    for _ in 0..128 {
        attempts += 1;
        let (entry, memory) = sample_input(&mut rng);
        match (
            pl.trace(&entry, &memory, &ll, zone),
            pr.trace(&entry, &memory, &lr, zone),
        ) {
            (Ok((ml, left)), Ok((mr, right)))
                if same_observation(&ml, &mr, outs, entry[SP], zone, &memory) =>
            {
                marks += left.len() + right.len();
                runs.push(Run {
                    entry,
                    log: vec![],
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
    if std::env::var("REL_DEBUG").is_ok() {
        eprintln!(
            "thumb loops {ll:x?} {lr:x?}; {} runs, {attempts} attempts",
            runs.len()
        );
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
