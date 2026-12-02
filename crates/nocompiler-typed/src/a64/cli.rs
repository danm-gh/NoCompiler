//! `nocompiler safe check FILE.s` for an AArch64 file: the same flags and the same output as
//! RISC-V (`crate::cli`). A flag the AArch64 profile does not have yet is refused by name.

use super::{check, export, parse};
use std::collections::BTreeMap;
use std::process::ExitCode;

pub fn check_file(file: &str, src: &str, args: &[String]) -> ExitCode {
    let usage = "usage: nocompiler safe check FILE.s [--target aarch64] [--ledger OUT.json] [--states] [--object FILE.o] [--export-lean OUT.lean] [--export-json OUT.json] [--image LINKED.elf [--prove [--certs] [--lean-dir DIR]]] [--loops natural|interval]";
    let mut ledger_out: Option<String> = None;
    let mut states = false;
    let mut export_lean: Option<String> = None;
    let mut image_file: Option<String> = None;
    let mut prove = false;
    let mut lean_dir: Option<String> = None;
    let mut certs = false;
    let mut object: Option<String> = None;
    let mut natural = true;
    let mut export_json: Option<String> = None;
    let mut i = 0;
    while i < args.len() {
        let a = args[i].as_str();
        let val = |i: usize| args.get(i + 1).cloned();
        match a {
            "--ledger" => {
                ledger_out = val(i);
                i += 1;
            }
            "--states" => states = true,
            "--export-lean" => {
                export_lean = val(i);
                i += 1;
            }
            "--image" => {
                image_file = val(i);
                i += 1;
            }
            "--prove" => prove = true,
            "--lean-dir" => {
                lean_dir = val(i);
                i += 1;
            }
            "--target" => i += 1,
            "--certs" => certs = true,
            "--object" => {
                object = val(i);
                i += 1;
            }
            "--export-json" => {
                export_json = val(i);
                i += 1;
            }
            // natural loops (RISC-V's default, I36) or address intervals
            "--loops" if val(i).as_deref() == Some("interval") => {
                natural = false;
                i += 1;
            }
            "--loops" if val(i).as_deref() == Some("natural") => i += 1,
            _ => {
                eprintln!("{usage}");
                return ExitCode::from(2);
            }
        }
        i += 1;
    }
    let prog = match parse::parse(src) {
        Ok(p) => p,
        Err(e) => {
            eprintln!("{file}:{}: [syntax] {}", e.line, e.msg);
            return ExitCode::from(2);
        }
    };
    // the linked image: entry addresses and .text
    let image_bytes = match &image_file {
        None => None,
        Some(p) => match std::fs::read(p) {
            Ok(b) => Some(b),
            Err(e) => {
                eprintln!("{p}: {e}");
                return ExitCode::from(2);
            }
        },
    };
    if let Some(b) = &image_bytes
        && crate::target::Target::of_elf(b) != Some(crate::target::Target::Aarch64)
    {
        eprintln!(
            "{}: not an AArch64 image",
            image_file.as_deref().unwrap_or("")
        );
        return ExitCode::from(2);
    }
    let image: Option<BTreeMap<String, u64>> = match &image_bytes {
        None => None,
        Some(b) => match crate::object::symbol_addresses(b) {
            Ok(m) => Some(m),
            Err(e) => {
                eprintln!("{}: {e}", image_file.as_deref().unwrap_or(""));
                return ExitCode::from(2);
            }
        },
    };
    let sizes = image_bytes
        .as_ref()
        .and_then(|b| crate::object::symbol_sizes_any(b).ok());
    let text = match &image_bytes {
        None => None,
        Some(b) => match crate::object::text_words(b) {
            Ok(t) => Some(t),
            Err(e) => {
                eprintln!("{}: {e}", image_file.as_deref().unwrap_or(""));
                return ExitCode::from(2);
            }
        },
    };
    // the data symbols' addresses: the symbol table, else from the code that takes them
    // and the functions' (for `blr` through an address the code takes)
    let sym_addr = match (&image, &text) {
        (Some(img), Some(tx)) => {
            let mut m = data_addresses(&prog, img, tx);
            for (n, a) in img {
                m.entry(n.clone()).or_insert(*a);
            }
            Some(m)
        }
        _ => None,
    };
    let mut rep = check::check_program_loops(&prog, sym_addr.as_ref(), natural);
    // --object: the assembled object has the instructions the checker read (one word each)
    if let Some(o) = &object {
        match std::fs::read(o) {
            Ok(bytes) => rep.global.extend(compare_object(&prog, &bytes)),
            Err(e) => {
                eprintln!("{o}: {e}");
                return ExitCode::from(2);
            }
        }
    }
    for e in &rep.global {
        println!("{file}:{}: [{}] {}", e.line, e.rule.as_str(), e.msg);
    }
    for f in &rep.funcs {
        let kind = match f.kind {
            crate::syntax::FnKind::Safe => "safe",
            crate::syntax::FnKind::Unsafe => "unsafe",
            crate::syntax::FnKind::Extern => "extern",
        };
        match &f.error {
            None if kind == "safe" => println!(
                "{}: checked ({} queries, {} µs)",
                f.name, f.nqueries, f.micros
            ),
            None => println!("{}: {kind} (contract assumed, body not checked)", f.name),
            Some(e) => println!(
                "{}: REJECTED {file}:{}: [{}] {}",
                f.name,
                e.line,
                e.rule.as_str(),
                e.msg
            ),
        }
        if states {
            for (k, t) in f.types.iter().enumerate() {
                if let Some(t) = t {
                    let regs: Vec<String> = t
                        .regs
                        .iter()
                        .map(|(r, e)| {
                            format!("{}: {}", parse::reg_num_name(*r), e.display(&rep.names))
                        })
                        .collect();
                    let facts: Vec<String> = t
                        .facts
                        .iter()
                        .map(|p| p.display(&rep.names).to_string())
                        .collect();
                    let flags = match &t.flags {
                        Some(fl) => format!(
                            " | flags of {} {} {}",
                            fl.a.display(&rep.names),
                            if fl.sub { "-" } else { "+" },
                            fl.b.display(&rep.names)
                        ),
                        None => String::new(),
                    };
                    let mut regs = regs;
                    for (c, e) in &t.slots {
                        regs.push(format!("[sp₀{c:+}]: {}", e.display(&rep.names)));
                    }
                    for (c, e) in &t.slots4 {
                        regs.push(format!("[sp₀{c:+}, 4]: {}", e.display(&rep.names)));
                    }
                    println!("  @{k}: {} | {}{flags}", regs.join(", "), facts.join(", "));
                }
            }
        }
    }
    if prove && (image.is_none() || export_lean.is_none()) {
        eprintln!("--prove needs --image and --export-lean");
        return ExitCode::from(2);
    }
    // a callee declared by signature only must be in the linked image: the proof assumes it
    // meets its signature at its address
    if prove && let Some(img) = &image {
        for f in rep
            .funcs
            .iter()
            .filter(|f| f.kind == crate::syntax::FnKind::Safe && f.error.is_none())
        {
            if let Some(c) = f.callees.iter().find(|c| !img.contains_key(c.as_str())) {
                println!(
                    "prove: not proved: {} calls {c}, which is not in the image (link the object that defines it)",
                    f.name
                );
                return ExitCode::from(1);
            }
            // an external callee's domain is its symbol's size: unknown, no theorem
            let defined = |c: &str| {
                rep.funcs
                    .iter()
                    .any(|g| g.name == c && g.kind == crate::syntax::FnKind::Safe)
            };
            if let Some(c) = f.callees.iter().find(|c| {
                !defined(c)
                    && !sizes
                        .as_ref()
                        .and_then(|z| z.get(c.as_str()))
                        .is_some_and(|n| *n > 0)
            }) {
                println!(
                    "prove: not proved: {} calls {c}, whose size in the image is unknown (its code range is the external's domain)",
                    f.name
                );
                return ExitCode::from(1);
            }
        }
    }
    let stem = std::path::Path::new(file)
        .file_stem()
        .and_then(|s| s.to_str())
        .unwrap_or("prog");
    let module_id: String = stem
        .chars()
        .map(|c| if c.is_alphanumeric() { c } else { '_' })
        .collect();
    let module = format!("NoCompiler.A64.Export.{module_id}");
    let mut proved: Vec<(String, Vec<String>)> = Vec::new();
    let mut prove_ok = true;
    if let Some(out) = &export_lean {
        // --certs: no search-mode theorems in the record; the certificate module has its own
        let lean = export::to_lean(
            &rep,
            &module,
            image.as_ref(),
            text.as_ref(),
            sizes.as_ref(),
            prove && !certs,
        );
        if let Err(e) = std::fs::write(out, &lean) {
            eprintln!("{out}: {e}");
            return ExitCode::from(2);
        }
        if prove {
            let dir = lean_dir
                .clone()
                .map(std::path::PathBuf::from)
                .unwrap_or_else(crate::prove::default_lean_dir);
            // --certs: one kernel theorem per point, the certificates recorded beforehand
            let (proof_text, prefix) = if certs {
                match crate::prove::certify_a64(&dir, &lean, &module) {
                    Ok(t) => {
                        let _ = std::fs::write(format!("{out}.certs.lean"), &t);
                        (t, String::new())
                    }
                    Err(e) => {
                        println!("prove: not proved: {e}");
                        return ExitCode::from(1);
                    }
                }
            } else {
                (lean.clone(), format!("{module}."))
            };
            for f in rep
                .funcs
                .iter()
                .filter(|f| f.kind == crate::syntax::FnKind::Safe && f.error.is_none())
            {
                let thm = format!(
                    "{prefix}meets_{}",
                    crate::export::lean_ident(&f.name).trim_matches(['«', '»'])
                );
                match crate::prove::run_lean(&dir, &proof_text, &thm) {
                    Ok(ax) if crate::prove::standard(&ax) => {
                        println!("prove: {thm} (axioms: {})", ax.join(", "));
                        proved.push((f.name.clone(), ax));
                    }
                    Ok(ax) => {
                        println!("prove: not proved: nonstandard axioms {}", ax.join(", "));
                        prove_ok = false;
                    }
                    Err(e) => {
                        println!("prove: not proved: {e}");
                        prove_ok = false;
                    }
                }
            }
        }
    }
    if let Some(out) = &export_json {
        let j = export::to_json(&rep);
        if let Err(e) = std::fs::write(out, serde_json::to_string_pretty(&j).unwrap()) {
            eprintln!("{out}: {e}");
            return ExitCode::from(2);
        }
    }
    if let Some(out) = ledger_out {
        let funcs: Vec<serde_json::Value> = rep
            .funcs
            .iter()
            .map(|f| {
                let status = match (&f.error, f.kind) {
                    (Some(_), _) => "rejected",
                    (None, crate::syntax::FnKind::Safe) => {
                        if proved.iter().any(|p| p.0 == f.name) {
                            "proved"
                        } else {
                            "checked"
                        }
                    }
                    (None, _) => "assumed",
                };
                serde_json::json!({
                    "name": f.name,
                    "status": status,
                    "error": f.error.as_ref().map(|e| serde_json::json!({
                        "rule": e.rule.as_str(), "line": e.line, "msg": e.msg})),
                    "queries": f.nqueries,
                })
            })
            .collect();
        let j = serde_json::json!({"file": file, "target": "aarch64", "functions": funcs});
        if let Err(e) = std::fs::write(&out, serde_json::to_string_pretty(&j).unwrap()) {
            eprintln!("{out}: {e}");
            return ExitCode::from(2);
        }
    }
    if rep.ok() && prove_ok {
        ExitCode::SUCCESS
    } else {
        ExitCode::from(1)
    }
}

/// The linked address of each data symbol the program names: from the symbol table, or (for
/// assembler-local labels such as `.LCPI0_0`) from an `adrp` and the `:lo12:` that pairs with
/// it, decoded from the image. Not trusted: the Lean checker sees the literal values.
fn data_addresses(
    prog: &parse::Program,
    syms: &BTreeMap<String, u64>,
    text: &(u64, Vec<u32>),
) -> BTreeMap<String, u64> {
    use parse::{Addr, Ins};
    let mut out: BTreeMap<String, u64> = prog
        .data
        .keys()
        .filter_map(|n| syms.get(n).map(|a| (n.clone(), *a)))
        .collect();
    let word = |a: u64| -> Option<u32> {
        let k = a.checked_sub(text.0)? / 4;
        text.1.get(k as usize).copied()
    };
    for f in &prog.funcs {
        let Some(&entry) = syms.get(&f.name) else {
            continue;
        };
        for (k, p) in f.instrs.iter().enumerate() {
            let Ins::Adr { at, page, .. } = &p.ins else {
                continue;
            };
            if out.contains_key(&at.sym) || !prog.data.contains_key(&at.sym) {
                continue;
            }
            let pc = entry + 4 * k as u64;
            let Some(w) = word(pc) else { continue };
            let imm = (((w >> 5) & 0x7ffff) << 2 | ((w >> 29) & 3)) as i64;
            let imm = (imm << 43) >> 43; // 21 bits, sign-extended
            let a = if *page {
                // the paired :lo12:
                let lo = f.instrs.iter().enumerate().find_map(|(m, q)| {
                    let w = word(entry + 4 * m as u64)?;
                    let imm12 = ((w >> 10) & 0xfff) as u64;
                    match &q.ins {
                        Ins::AddLo12 { at: b, .. } if b == at => Some(imm12),
                        Ins::Ldr {
                            addr: Addr::Lo12(_, b),
                            ..
                        } if b == at => Some(imm12 << (w >> 30)),
                        _ => None,
                    }
                });
                let Some(lo) = lo else { continue };
                ((pc & !0xfff) as i64 + (imm << 12) + lo as i64 - at.off) as u64
            } else {
                (pc as i64 + imm - at.off) as u64
            };
            out.insert(at.sym.clone(), a);
        }
    }
    out
}

/// `--object`: each function of the file is as long in the object as the checker read it (a
/// pseudo-instruction or relaxation that changes the instruction count shows here; the Lean
/// checker compares the words themselves against the linked image).
fn compare_object(prog: &parse::Program, bytes: &[u8]) -> Vec<crate::check::CheckError> {
    let mut out = Vec::new();
    let sizes = match crate::object::symbol_sizes_any(bytes) {
        Ok(s) => s,
        Err(e) => {
            out.push(crate::check::CheckError {
                rule: crate::check::Rule::Cfg,
                line: 0,
                msg: format!("object: {e}"),
                callee: None,
            });
            return out;
        }
    };
    for f in &prog.funcs {
        // (no `.size` directive: size 0, nothing to compare)
        if let Some(&n) = sizes.get(&f.name)
            && n != 0
            && n != 4 * f.instrs.len() as u64
        {
            out.push(crate::check::CheckError {
                rule: crate::check::Rule::Cfg,
                line: f.line,
                msg: format!(
                    "{}: {} instructions read, {} bytes in the object",
                    f.name,
                    f.instrs.len(),
                    n
                ),
                callee: None,
            });
        }
    }
    out
}
