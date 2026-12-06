//! Candidate correspondence at the same offset in two linked RV64 windows.
//! This report is diagnostic. Neither equal encodings nor a matching direct
//! edge changes the proof verdict.

use crate::emu::Code;
use nocompiler_rv::isa::{Instr, RA};
use serde_json::{Value, json};

fn corresponding(left: &Code, l: u64, right: &Code, r: u64) -> bool {
    left.contains(l) && right.contains(r) && l % 4 == 0 && r % 4 == 0 && l - left.lo == r - right.lo
}

fn candidate(left: &Code, lp: u64, right: &Code, rp: u64) -> Value {
    let identity = lp == rp
        && left
            .word(lp)
            .is_some_and(|word| Some(word) == right.word(rp));
    let (status, reason, targets) = match (left.instr(lp), right.instr(rp)) {
        (Some(Instr::Branch(op, a, b, lo)), Some(Instr::Branch(rop, ra, rb, ro)))
            if (op, a, b) == (rop, ra, rb) =>
        {
            let lt = lp.wrapping_add_signed(lo.signed());
            let rt = rp.wrapping_add_signed(ro.signed());
            let edges = json!({
                "taken": [lt, rt],
                "fallthrough": [lp.wrapping_add(4), rp.wrapping_add(4)],
            });
            if corresponding(left, lt, right, rt)
                && corresponding(left, lp.wrapping_add(4), right, rp.wrapping_add(4))
            {
                ("candidate", "direct-branch", edges)
            } else {
                ("unresolved", "branch-edge-outside-offset-map", edges)
            }
        }
        (Some(Instr::Load(..) | Instr::Store(..)), _)
        | (_, Some(Instr::Load(..) | Instr::Store(..))) => {
            ("unresolved", "memory-address-and-permission", Value::Null)
        }
        (Some(Instr::Auipc(..)), _) | (_, Some(Instr::Auipc(..))) => {
            ("unresolved", "pc-relative-value", Value::Null)
        }
        (Some(Instr::Jal(RA, lo)), Some(Instr::Jal(RA, ro))) => (
            "unresolved",
            "callee-entry-permission-and-return",
            json!({
                "callee": [lp.wrapping_add_signed(lo.signed()), rp.wrapping_add_signed(ro.signed())],
                "link": [lp.wrapping_add(4), rp.wrapping_add(4)],
            }),
        ),
        (Some(Instr::Jal(..) | Instr::Jalr(..)), _)
        | (_, Some(Instr::Jal(..) | Instr::Jalr(..))) => {
            ("unresolved", "control-transfer", Value::Null)
        }
        (Some(Instr::Ecall | Instr::Unimp), _) | (_, Some(Instr::Ecall | Instr::Unimp)) => {
            ("unresolved", "system-or-trap", Value::Null)
        }
        (Some(l), Some(r)) if l == r => ("candidate", "same-decoded-instruction", Value::Null),
        (None, _) | (_, None) => ("unresolved", "unsupported-instruction", Value::Null),
        _ => ("unresolved", "instruction-edit", Value::Null),
    };
    json!({
        "left_pc": lp,
        "right_pc": rp,
        "identity_at_same_pc": identity,
        "status": status,
        "obligation": reason,
        "edges": targets,
    })
}

pub(crate) fn report(left: &Code, right: &Code) -> Value {
    let mut entries = Vec::new();
    let mut l = (left.lo..left.hi).step_by(4).fuse();
    let mut r = (right.lo..right.hi).step_by(4).fuse();
    loop {
        match (l.next(), r.next()) {
            (Some(lp), Some(rp)) => entries.push(candidate(left, lp, right, rp)),
            (None, None) => break,
            (lp, rp) => entries.push(json!({
                "left_pc": lp, "right_pc": rp, "status": "unresolved", "obligation": "unpaired-instruction",
            })),
        }
    }
    json!({ "mapping": "same-offset", "evidence": "diagnostic-only", "entries": entries })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn region(base: u64, words: Vec<u32>) -> Code {
        Code {
            base,
            lo: base,
            hi: base + 4 * words.len() as u64,
            extra: Vec::new(),
            words,
        }
    }

    #[test]
    fn branch_requires_both_mapped_edges() {
        let nop = 0x0000_0013;
        let left = region(0x1000, vec![0x0000_0463, nop, nop]);
        let right = region(0x2000, vec![0x0000_0463, nop, nop]);
        assert_eq!(
            report(&left, &right)["entries"][0]["obligation"],
            "direct-branch"
        );
        let edited = region(0x2000, vec![0x0000_0263, nop, nop]);
        assert_eq!(report(&left, &edited)["entries"][0]["status"], "unresolved");
    }

    #[test]
    fn same_encoding_does_not_discharge_memory() {
        let left = region(0x1000, vec![0x0005_3503]);
        let first = &report(&left, &left)["entries"][0];
        assert_eq!(first["identity_at_same_pc"], true);
        assert_eq!(first["status"], "unresolved");
    }
}
