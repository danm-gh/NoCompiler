//! Moved from `prove.rs` (section(s) of `nocompiler-rel prove`; move-only, P10).

#![allow(unused_imports)]

use crate::{rules, sigpre};
use nocompiler_typed::{
    lean_runtime::{self, Completion, Limits, Mode, Run},
    prove::{AxiomPolicy, Evidence},
};
use serde_json::{Map, Value, json};
use sha2::{Digest, Sha256};
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Instant;

#[allow(unused_imports)]
use crate::prove::*;

// ---------------------------------------------------------------------------------------------
// The command

pub(crate) fn side_json(s: &Side) -> Value {
    json!({
        "src": s.src, "fn": s.func, "base": s.base, "words": s.words, "entry": s.entry, "size": s.size,
        "elf": s.elf, "labels": s.labels,
        "export": s.export.as_ref().map(|(t, ns, id)| json!({"text": t, "ns": ns, "ident": id})),
    })
}

/// The stack zone: `--zone`, else the larger `stack` of the two signatures.
pub(crate) fn zone_of(o: &Opts, l: &Side, r: &Side) -> u64 {
    if let Some(z) = o.zone {
        return z;
    }
    let mut z = 0u64;
    for s in [l, r] {
        if let Ok(t) = std::fs::read_to_string(&s.src) {
            for line in t.lines() {
                if let Some(rest) = line.trim_start().strip_prefix("#:") {
                    let ws: Vec<&str> = rest.split_whitespace().collect();
                    if ws.first() == Some(&"stack") {
                        if let Some(n) = ws.get(1).and_then(|n| n.parse::<u64>().ok()) {
                            z = z.max(n);
                        }
                    }
                }
            }
        }
        if let Some((t, _, id)) = &s.export {
            let tail = t.split(&format!("def sig_{id} : Sig")).last().unwrap_or("");
            if let Some(i) = tail.find("stack := ") {
                let n: String = tail[i + 9..]
                    .chars()
                    .take_while(|c| c.is_ascii_digit())
                    .collect();
                if let Ok(n) = n.parse::<u64>() {
                    z = z.max(n);
                }
            }
        }
    }
    z
}

/// The hash is computed on the bytes that supplied the theorem's code words.
pub(crate) fn replacement_image(side: &Side) -> Result<Vec<u8>, String> {
    let bytes = std::fs::read(&side.elf).map_err(|e| format!("{}: {e}", side.elf))?;
    if format!("{:x}", Sha256::digest(&bytes)) != side.elf_sha256 {
        return Err(format!(
            "linked image changed during verification: {}",
            side.elf
        ));
    }
    Ok(bytes)
}

/// Run `prove`: the JSON verdict (printed by the caller) and the exit code.
pub fn prove(o: &Opts) -> Result<(Map<String, Value>, u8), String> {
    let tmp = match &o.keep {
        Some(k) if o.replacement => {
            std::fs::create_dir_all(k).map_err(|e| format!("{k}: {e}"))?;
            lean_runtime::workspace("relcheck-", Some(Path::new(k)))
                .map_err(|e| format!("proof workspace: {e}"))?
                .keep()
        }
        Some(k) => PathBuf::from(k),
        None => lean_runtime::workspace("relcheck-", None)
            .map_err(|e| format!("proof workspace: {e}"))?
            .keep(),
    };
    std::fs::create_dir_all(&tmp).map_err(|e| e.to_string())?;
    let tmp = tmp.canonicalize().map_err(|e| e.to_string())?;
    let l = side(&o.left, "left", &tmp)?;
    let r = side(&o.right, "right", &tmp)?;
    let a64 = crate::a64::is_a64(&l) || crate::a64::is_a64(&r);
    let thumb = crate::thumb::is_thumb(&l) || crate::thumb::is_thumb(&r);
    match o.target.as_deref() {
        Some("aarch64") if !a64 => {
            return Err(format!(
                "--target aarch64, but {} is not an AArch64 ELF",
                l.elf
            ));
        }
        Some("thumb") if !thumb => {
            return Err(format!(
                "--target thumb, but {} is not an ARM/Thumb ELF",
                l.elf
            ));
        }
        Some("riscv64") if a64 || thumb => {
            return Err("--target riscv64, but the sides are not RISC-V".into());
        }
        _ => {}
    }
    if o.replacement {
        let mut res = Map::new();
        res.insert("left".into(), json!(format!("{}:{}", l.src, l.func)));
        res.insert("right".into(), json!(format!("{}:{}", r.src, r.func)));
        res.insert("dir".into(), json!(tmp));
        for side in [&l, &r] {
            let bytes = replacement_image(side)?;
            let elf = nocompiler_rv::elf::Elf::parse(&bytes).map_err(|e| e.to_string())?;
            if elf.machine != nocompiler_rv::elf::EM_RISCV {
                res.insert("status".into(), json!("unsupported"));
                res.insert(
                    "error".into(),
                    json!("replacement proofs currently support RV64"),
                );
                return Ok((res, 4));
            }
            let text = match nocompiler_rv::Text::of_elf(&bytes) {
                Ok(text) => text,
                Err(error) => {
                    res.insert("status".into(), json!("unsupported"));
                    res.insert("error".into(), json!(error));
                    return Ok((res, 4));
                }
            };
            let symbol = elf
                .symbols
                .iter()
                .find(|s| s.name == side.func && s.shndx != 0);
            let in_text = symbol.is_some_and(|s| {
                elf.sections
                    .get(usize::from(s.shndx))
                    .is_some_and(|sec| sec.name == ".text")
            }) && side.size != 0
                && side.size % 4 == 0
                && side
                    .entry
                    .checked_sub(text.text_addr)
                    .is_some_and(|offset| {
                        offset % 4 == 0
                            && offset
                                .checked_add(side.size)
                                .is_some_and(|end| end <= 4 * text.text.len() as u64)
                    });
            if !in_text {
                res.insert("status".into(), json!("unsupported"));
                res.insert(
                    "error".into(),
                    json!("selected function is outside aligned RV64 .text"),
                );
                return Ok((res, 4));
            }
        }
        res.insert("target".into(), json!("riscv64"));
        if !typed_pair(&l, &r) {
            res.insert(
                "error".into(),
                json!("both RV64 functions must pass the typed safety checker"),
            );
            return Ok((res, 1));
        }
        let source = std::fs::read_to_string(tmp.join("left.s")).map_err(|e| e.to_string())?;
        let prog = nocompiler_typed::asm::parse(&source).map_err(|e| e.msg)?;
        let (sig, _) = prog
            .sigs
            .iter()
            .find(|(sig, _)| sig.name == l.func)
            .ok_or("original function has no typed contract")?;
        let mut outs = vec![10];
        for out in &sig.outs {
            if !outs.contains(&out.reg.0) {
                outs.push(out.reg.0);
            }
        }
        let zone = u64::try_from(sig.stack.unwrap_or(0)).map_err(|_| "invalid stack size")?;
        res.insert(
            "observations".into(),
            json!({"registers": outs, "stack_bytes": zone}),
        );
        res.insert(
            "images".into(),
            json!({
                "original": {"path": l.elf, "sha256": l.elf_sha256},
                "replacement": {"path": r.elf, "sha256": r.elf_sha256},
            }),
        );
        let code = general(o, &l, &r, &outs, zone, true, &tmp, &mut res)?;
        if code == 0 {
            for side in [&l, &r] {
                replacement_image(side)?;
            }
        }
        return Ok((res, code));
    }
    if a64 {
        // AArch64 (the linked ELF's machine): the AArch64 relational checker
        if o.entry_zone != 0 {
            return Err("--entry-zone: RISC-V only".into());
        }
        if !(crate::a64::is_a64(&l) && crate::a64::is_a64(&r)) {
            return Err("the two sides are for different targets (one is AArch64)".into());
        }
        let typed = crate::a64::typed(&l, &r);
        if o.require_typed && !typed {
            let missing = [&l, &r]
                .into_iter()
                .filter(|side| side.export.is_none())
                .map(|side| format!("{}:{}", side.src, side.func))
                .collect::<Vec<_>>()
                .join(", ");
            return Err(format!("missing required typed export: {missing}"));
        }
        crate::relcert::set_a64(true);
        let outs_v = crate::a64::outs(o)?;
        let zone = zone_of(o, &l, &r);
        let mut res = Map::new();
        res.insert("left".into(), json!(format!("{}:{}", l.src, l.func)));
        res.insert("right".into(), json!(format!("{}:{}", r.src, r.func)));
        res.insert("typed".into(), json!(typed));
        res.insert("dir".into(), json!(tmp.to_string_lossy()));
        if o.sides {
            res.insert("verdict".into(), json!("sides"));
            res.insert(
                "sides".into(),
                json!({"L": side_json(&l), "R": side_json(&r)}),
            );
            return Ok((res, 3));
        }
        let code = crate::a64::general(o, &l, &r, &outs_v, zone, &tmp, &mut res)?;
        return Ok((res, code));
    }
    if thumb {
        if o.entry_zone != 0 {
            return Err("--entry-zone: RISC-V only".into());
        }
        if !(crate::thumb::is_thumb(&l) && crate::thumb::is_thumb(&r)) {
            return Err("the two sides are for different targets (one is Thumb)".into());
        }
        crate::relcert::set_thumb(true);
        let outs_v = crate::thumb::outs(o)?;
        let zone = zone_of(o, &l, &r);
        let mut res = Map::new();
        res.insert("left".into(), json!(format!("{}:{}", l.src, l.func)));
        res.insert("right".into(), json!(format!("{}:{}", r.src, r.func)));
        res.insert("dir".into(), json!(tmp.to_string_lossy()));
        if o.sides {
            res.insert("verdict".into(), json!("sides"));
            res.insert(
                "sides".into(),
                json!({"L": side_json(&l), "R": side_json(&r)}),
            );
            return Ok((res, 3));
        }
        let code = crate::thumb::general(o, &l, &r, &outs_v, zone, &tmp, &mut res)?;
        return Ok((res, code));
    }
    let typed = l.export.is_some() && r.export.is_some();
    if o.require_typed && !typed {
        let missing = [&l, &r]
            .into_iter()
            .filter(|side| side.export.is_none())
            .map(|side| format!("{}:{}", side.src, side.func))
            .collect::<Vec<_>>()
            .join(", ");
        return Err(format!("missing required typed export: {missing}"));
    }
    let outs_v: Vec<u8> = o
        .outs
        .split(',')
        .filter(|x| !x.trim().is_empty())
        .map(reg)
        .collect::<Result<_, _>>()?;
    let outs = format!(
        "[{}]",
        outs_v
            .iter()
            .map(|x| x.to_string())
            .collect::<Vec<_>>()
            .join(", ")
    );
    let zone = zone_of(o, &l, &r);
    let mut res = Map::new();
    res.insert("left".into(), json!(format!("{}:{}", l.src, l.func)));
    res.insert("right".into(), json!(format!("{}:{}", r.src, r.func)));
    res.insert("typed".into(), json!(typed));
    res.insert("dir".into(), json!(tmp.to_string_lossy()));
    if o.bv && o.entry_zone != 0 {
        return Err("--entry-zone does not apply to --bv".into());
    }
    if o.bv {
        let ok = prove_bv(o, &l, &r, &outs_v, &tmp, &mut res)?;
        res.insert(
            "verdict".into(),
            json!(if ok { "accept" } else { "reject" }),
        );
        return Ok((res, if ok { 0 } else { 1 }));
    }
    // straight-line pairs: the shared-graph checkers first, typed or not (for a typed pair with
    // the regions from the signature they prove total equivalence under the signatures, both
    // functions memory safe); the path checker handles the rest
    if !o.no_dag && o.entry_zone == 0 && o.cert.is_none() && straight(&l) && straight(&r) {
        if prove_dag(o, &l, &r, &outs, zone, &tmp, &mut res)? {
            res.insert("verdict".into(), json!("accept"));
            return Ok((res, 0));
        }
        let mut regs: Vec<String> = if !o.region.is_empty() {
            o.region
                .iter()
                .map(|x| region(x))
                .collect::<Result<_, _>>()?
        } else {
            sig_regions(&l).map(|x| x.0).unwrap_or_default()
        };
        if zone > 0 {
            regs.push(stack_region(zone));
        }
        if let Some(got) = check_dagn(o, &l, &r, &outs, zone, &regs, &tmp, &mut res)? {
            res.insert(
                "verdict".into(),
                json!(if got == "proved" {
                    "accept"
                } else {
                    "accept (checker)"
                }),
            );
            return Ok((res, 0));
        }
    }
    if o.sides {
        // the sides alone (images, labels), no general checker: for tests of the certificate format
        res.insert("verdict".into(), json!("sides"));
        res.insert(
            "sides".into(),
            json!({"L": side_json(&l), "R": side_json(&r)}),
        );
        return Ok((res, 3));
    }
    let code = general(o, &l, &r, &outs_v, zone, typed, &tmp, &mut res)?;
    Ok((res, code))
}

/// `nocompiler-rel link FILE.s[:fn] DIR [TAG]`: assemble and link one side as `prove` does,
/// and print `ELF:ENTRY:SIZE` (what `nocompiler-rel check`/`infer` take).
pub fn link_main(args: &[String]) -> std::process::ExitCode {
    let (Some(spec), Some(dir)) = (args.first(), args.get(1)) else {
        eprintln!("usage: nocompiler-rel link FILE.s[:fn] DIR [TAG]");
        return std::process::ExitCode::from(2);
    };
    let tag = args.get(2).map(String::as_str).unwrap_or("side");
    if let Err(e) = std::fs::create_dir_all(dir) {
        eprintln!("{dir}: {e}");
        return std::process::ExitCode::from(2);
    }
    match side(spec, tag, Path::new(dir)) {
        Ok(s) => {
            println!("{}:{:#x}:{:#x}", s.elf, s.entry, s.size);
            std::process::ExitCode::SUCCESS
        }
        Err(e) => {
            eprintln!("{e}");
            std::process::ExitCode::from(1)
        }
    }
}

/// `nocompiler-rel prove …`
pub fn main(args: &[String]) -> std::process::ExitCode {
    let o = match parse_args(args) {
        Ok(o) => o,
        Err(e) => {
            eprintln!("{e}");
            return std::process::ExitCode::from(2);
        }
    };
    match prove(&o) {
        Ok((res, code)) => {
            println!("{}", Value::Object(res));
            std::process::ExitCode::from(code)
        }
        Err(e) => {
            eprintln!("{e}");
            std::process::ExitCode::from(2)
        }
    }
}

/// The verdict in one line: both functions memory safe and equivalent (total), equivalent only
/// (and why safety is not established), or rejected.
pub fn summary(res: &Map<String, Value>) -> String {
    let s = |k: &str| res.get(k).and_then(|v| v.as_str()).unwrap_or("");
    let verdict = s("verdict");
    let proof = s("proof");
    if verdict == "not-proved" {
        let detail = s("error");
        return if detail.is_empty() {
            "not proved: the checker accepted but Lean did not establish the theorem".into()
        } else {
            format!(
                "not proved: the checker accepted but Lean did not establish the theorem: {detail}"
            )
        };
    }
    let theorem = !proof.is_empty() && !verdict.contains("checker");
    if !verdict.starts_with("accept") {
        let why = res
            .get("why")
            .map(|w| w.to_string())
            .unwrap_or_else(|| s("error").to_string());
        return format!("rejected: not shown equivalent {why}")
            .trim_end()
            .to_string();
    }
    let safe = res.get("safe").and_then(|v| v.as_bool());
    if theorem && proof == "total" && safe != Some(false) {
        return "safe and equivalent: a Lean theorem (total: both functions terminate, are memory safe, and agree)".into();
    }
    let what = if theorem {
        format!("equivalent: a Lean theorem ({proof})")
    } else {
        "equivalent by the checker (no Lean theorem yet)".into()
    };
    let note = [s("safe_error"), s("safe_note")]
        .into_iter()
        .find(|x| !x.is_empty())
        .unwrap_or("the functions have no typed signatures (add #: signatures for memory safety)");
    format!("{what}; memory safety not established: {note}")
}
