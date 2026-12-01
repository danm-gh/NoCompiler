//! `nocompiler safe check FILE.s` for an AArch64 file: the same flags and the same output as
//! RISC-V (`crate::cli`). A flag the AArch64 profile does not have yet is refused by name.

use super::{check, export, parse};
use std::collections::BTreeMap;
use std::process::ExitCode;

pub fn check_file(file: &str, src: &str, args: &[String]) -> ExitCode {
    let usage = "usage: nocompiler safe check FILE.s [--target aarch64] [--ledger OUT.json] [--states] [--export-lean OUT.lean] [--image LINKED.elf [--prove [--certs] [--lean-dir DIR]]]";
    let mut ledger_out: Option<String> = None;
    let mut states = false;
    let mut export_lean: Option<String> = None;
    let mut image_file: Option<String> = None;
    let mut prove = false;
    let mut lean_dir: Option<String> = None;
    let mut certs = false;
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
            "--object" | "--export-json" | "--loops" => {
                eprintln!("{a} is not supported for AArch64 yet");
                return ExitCode::from(2);
            }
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
    let rep = check::check_program(&prog);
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
                    println!("  @{k}: {} | {}{flags}", regs.join(", "), facts.join(", "));
                }
            }
        }
    }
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
    if prove && (image.is_none() || export_lean.is_none()) {
        eprintln!("--prove needs --image and --export-lean");
        return ExitCode::from(2);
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
