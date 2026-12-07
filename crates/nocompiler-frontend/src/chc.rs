//! Optional Horn reachability refinement for the numerical projection across all targets
//! (64-bit bitvectors on RV64/AArch64, 32-bit bitvectors on Thumb-2).
//! Results steer candidate generation. The linked-image checker is authoritative.
use crate::machine::{
    BitImmOp, BitRegOp, CmpRhs, CmpUpdate, CondOp, FLAG_LHS, FLAG_RHS, IsaSpec, MachineFunc,
    MachineOp,
};
use nocompiler_typed::isa::Reg;
use std::{
    collections::BTreeSet,
    fmt::Write as _,
    io::{Read, Seek, Write as _},
    path::Path,
    process::{Command, Stdio},
    time::{Duration, Instant},
};

pub type Edges = BTreeSet<(usize, usize)>;

fn bv(n: u64, bits: u32) -> String {
    let masked = if bits >= 64 {
        n
    } else {
        n & ((1u64 << bits) - 1)
    };
    format!("(_ bv{masked} {bits})")
}

fn reg(r: Reg, isa: IsaSpec) -> String {
    if isa.is_zero(r) {
        bv(0, isa.word_bits)
    } else {
        format!("r{}", r.0)
    }
}

fn operator(op: &MachineOp) -> Option<(&'static str, Reg, Option<Reg>, u64)> {
    match *op {
        MachineOp::AddImm { rs1, imm, .. } => Some(("bvadd", rs1, None, imm as u64)),
        MachineOp::AndImm { rs1, imm, .. } => Some(("bvand", rs1, None, imm as u64)),
        MachineOp::BitwiseImm { op, rs1, imm, .. } => {
            let name = match op {
                BitImmOp::Or => "bvor",
                BitImmOp::Xor => "bvxor",
            };
            Some((name, rs1, None, imm as u64))
        }
        MachineOp::AddReg { rs1, rs2, sub, .. } => {
            Some((if sub { "bvsub" } else { "bvadd" }, rs1, Some(rs2), 0))
        }
        MachineOp::BitwiseReg { op, rs1, rs2, .. } => {
            let name = match op {
                BitRegOp::And => "bvand",
                BitRegOp::Or => "bvor",
                BitRegOp::Xor => "bvxor",
                BitRegOp::Mul => "bvmul",
            };
            Some((name, rs1, Some(rs2), 0))
        }
        MachineOp::ShlImm { rs1, sh, .. } => Some(("bvshl", rs1, None, u64::from(sh))),
        MachineOp::ShrImm {
            rs1, sh, signed, ..
        } => Some((
            if signed { "bvashr" } else { "bvlshr" },
            rs1,
            None,
            u64::from(sh),
        )),
        _ => None,
    }
}

fn relation(name: &str, args: impl IntoIterator<Item = String>) -> String {
    let args = args.into_iter().collect::<Vec<_>>();
    if args.is_empty() {
        name.to_owned()
    } else {
        format!("({name} {})", args.join(" "))
    }
}

fn predicate(op: CondOp, a: Reg, b: Reg, taken: bool, isa: IsaSpec) -> String {
    let (operation, negate) = match op {
        CondOp::Eq => ("=", false),
        CondOp::Ne => ("=", true),
        CondOp::Lt => ("bvslt", false),
        CondOp::Ge => ("bvslt", true),
        CondOp::Ltu => ("bvult", false),
        CondOp::Geu => ("bvult", true),
    };
    let compare = format!("({operation} {} {})", reg(a, isa), reg(b, isa));
    if negate == taken {
        format!("(not {compare})")
    } else {
        compare
    }
}

/// Encode one proof-directed slice projection. Registers outside the
/// projection cannot affect its branch conditions. Unsupported writes are
/// havoced, and all entry registers are initially arbitrary.
fn encode(func: &MachineFunc) -> Option<(String, Vec<(usize, usize)>)> {
    if func.points.is_empty() || func.points.len() > 96 {
        return None;
    }
    let isa = func.isa;
    let bits = isa.word_bits;
    let mut relevant = BTreeSet::new();
    let mut branches = Vec::new();
    for &node in &func.reverse_postorder {
        if let MachineOp::Branch {
            op,
            rs1,
            rs2,
            target,
        } = func.points[node].op
            && target != node + 1
            && func.successors[node].len() == 2
        {
            relevant.extend([rs1, rs2]);
            for &next in &func.successors[node] {
                branches.push((node, next, predicate(op, rs1, rs2, next == target, isa)));
            }
        }
    }
    if branches.is_empty() || branches.len() > 12 {
        return None;
    }
    loop {
        let prior = relevant.len();
        for &node in &func.reverse_postorder {
            let point = &func.points[node];
            if point
                .op
                .rd()
                .is_some_and(|rd| !isa.is_zero(rd) && relevant.contains(&rd))
                && let Some((_, src, rhs, _)) = operator(&point.op)
            {
                relevant.extend(std::iter::once(src).chain(rhs));
            }
            if let Some(CmpUpdate::Sub { lhs, rhs }) = point.cmp
                && (relevant.contains(&FLAG_LHS) || relevant.contains(&FLAG_RHS))
            {
                relevant.insert(lhs);
                if let CmpRhs::Reg(r) = rhs {
                    relevant.insert(r);
                }
            }
        }
        if relevant.len() == prior {
            break;
        }
    }
    relevant.remove(&isa.zero_reg);
    if relevant.len() > 12 {
        return None;
    }
    let bv_sort = format!("(_ BitVec {bits})");
    let sorts = vec![bv_sort.as_str(); relevant.len()].join(" ");
    let mut program = String::from("(set-logic HORN)\n(set-option :timeout 350)\n");
    for &r in &relevant {
        writeln!(
            program,
            "(declare-var {} {bv_sort})\n(declare-var h{} {bv_sort})",
            reg(r, isa),
            r.0
        )
        .unwrap();
    }
    for &node in &func.reverse_postorder {
        writeln!(program, "(declare-rel p{node} ({sorts}))").unwrap();
    }
    let current = |node| {
        relation(
            &format!("p{node}"),
            relevant.iter().copied().map(|r| reg(r, isa)),
        )
    };
    writeln!(program, "(rule {})", current(0)).unwrap();
    for &node in &func.reverse_postorder {
        let point = &func.points[node];
        let rhs = operator(&point.op).map(|(op, a, b, imm)| {
            let b = b.map(|r| reg(r, isa)).unwrap_or_else(|| bv(imm, bits));
            format!("({op} {} {b})", reg(a, isa))
        });
        let written = point.op.written_regs();
        for &next in &func.successors[node] {
            let consequent = relation(
                &format!("p{next}"),
                relevant.iter().map(|&r| {
                    if r == FLAG_LHS {
                        match point.cmp {
                            Some(CmpUpdate::Sub { lhs, .. }) => reg(lhs, isa),
                            Some(CmpUpdate::Clear) => format!("h{}", r.0),
                            None => reg(r, isa),
                        }
                    } else if r == FLAG_RHS {
                        match point.cmp {
                            Some(CmpUpdate::Sub {
                                rhs: CmpRhs::Reg(rhs),
                                ..
                            }) => reg(rhs, isa),
                            Some(CmpUpdate::Sub {
                                rhs: CmpRhs::Imm(imm),
                                ..
                            }) => bv(imm as u64, bits),
                            Some(CmpUpdate::Clear) => format!("h{}", r.0),
                            None => reg(r, isa),
                        }
                    } else if point.op.is_call() && !isa.is_preserved(r) {
                        format!("h{}", r.0)
                    } else if point.op.rd() == Some(r) {
                        rhs.clone().unwrap_or_else(|| {
                            if let MachineOp::Const { imm, .. } = point.op {
                                bv(imm as u64, bits)
                            } else {
                                format!("h{}", r.0)
                            }
                        })
                    } else if written.contains(&r) {
                        format!("h{}", r.0)
                    } else {
                        reg(r, isa)
                    }
                }),
            );
            let antecedent = match branches.iter().find(|(n, k, _)| (*n, *k) == (node, next)) {
                Some((_, _, compare)) => format!("(and {} {compare})", current(node)),
                None => current(node),
            };
            writeln!(program, "(rule (=> {antecedent} {consequent}))").unwrap();
        }
    }
    let mut queries = Vec::new();
    for (index, (node, next, compare)) in branches.into_iter().enumerate() {
        writeln!(
            program,
            "(declare-rel q{index} ())\n(rule (=> (and {} {compare}) q{index}))",
            current(node)
        )
        .unwrap();
        queries.push((node, next));
    }
    for index in 0..queries.len() {
        writeln!(program, "(query q{index})").unwrap();
    }
    Some((program, queries))
}

fn solve(program: &str, solver: &Path) -> Option<String> {
    let mut input = tempfile::tempfile().ok()?;
    input.write_all(program.as_bytes()).ok()?;
    input.rewind().ok()?;
    let mut output = tempfile::tempfile().ok()?;
    let mut child = Command::new(solver)
        .args(["-in", "-T:3"])
        .stdin(input)
        .stdout(output.try_clone().ok()?)
        .stderr(Stdio::null())
        .spawn()
        .ok()?;
    let deadline = Instant::now() + Duration::from_secs(4);
    let status = loop {
        if let Ok(Some(status)) = child.try_wait() {
            break status;
        }
        if Instant::now() >= deadline {
            let _ = child.kill();
            let _ = child.wait();
            return None;
        }
        std::thread::sleep(Duration::from_millis(10));
    };
    if !status.success() || output.metadata().ok()?.len() > 4096 {
        return None;
    }
    output.rewind().ok()?;
    let mut result = String::new();
    output.read_to_string(&mut result).ok()?;
    Some(result)
}

pub fn unreachable(func: &MachineFunc, solver: &Path) -> Edges {
    let Some((program, queries)) = encode(func) else {
        return Edges::new();
    };
    let Some(stdout) = solve(&program, solver) else {
        return Edges::new();
    };
    let answers: Vec<_> = stdout.lines().map(str::trim).collect();
    if answers.len() != queries.len()
        || answers
            .iter()
            .any(|answer| !matches!(*answer, "sat" | "unsat" | "unknown"))
    {
        return Edges::new();
    }
    queries
        .into_iter()
        .zip(answers)
        .filter_map(|(edge, answer)| (answer == "unsat").then_some(edge))
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn encode_generates_horn_clauses_for_a64_and_thumb() {
        let a64_src = "\
.text
.globl f
.type f,@function
f:
    cmp x0, #16
    b.hs .Ldone
    cmp x0, #20
    b.hs .Ldead
.Ldone:
    ret
.Ldead:
    ret
.size f, .-f
";
        let a64_prog = nocompiler_typed::a64::parse::parse(a64_src).unwrap();
        let mf = MachineFunc::from_a64(&a64_prog.funcs[0]);
        let (smt, queries) = encode(&mf).unwrap();
        assert!(smt.contains("(_ BitVec 64)"));
        assert!(smt.contains("(_ bv16 64)"));
        assert!(smt.contains("(_ bv20 64)"));
        assert_eq!(queries.len(), 4);

        let thumb_src = "\
.syntax unified
.thumb
.text
.globl g
.thumb_func
.type g,%function
g:
    cmp r0, #16
    bhs .Ldone
    cmp r0, #20
    bhs .Ldead
.Ldone:
    bx lr
.Ldead:
    bx lr
.size g, .-g
";
        let thumb_prog = nocompiler_typed::thumb::parse::parse(thumb_src).unwrap();
        let tf = MachineFunc::from_thumb(&thumb_prog.funcs[0]);
        let (smt_t, queries_t) = encode(&tf).unwrap();
        assert!(smt_t.contains("(_ BitVec 32)"));
        assert!(smt_t.contains("(_ bv16 32)"));
        assert_eq!(queries_t.len(), 4);
    }
}
