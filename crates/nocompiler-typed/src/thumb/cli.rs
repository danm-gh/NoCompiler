//! `nocompiler safe check FILE.s` / `nocompiler-typed check FILE.s` for Thumb-2 files.

use super::{check, export, parse};
use crate::target::Target;
use std::collections::BTreeMap;
use std::process::ExitCode;

pub(crate) fn check_file(file: &str, src: &str, args: &crate::cli::CheckArgs) -> ExitCode {
    let crate::cli::CheckArgs {
        ledger: ledger_out,
        states,
        export_lean,
        image: image_file,
        object,
        prove,
        lean_dir,
        ..
    } = args;
    let (states, prove) = (*states, *prove);
    if object.is_some() {
        return crate::cli::input_error("--object is not yet supported for Thumb-2");
    }
    let image_bytes = match &image_file {
        None => None,
        Some(p) => match std::fs::read(p) {
            Ok(b) => Some(b),
            Err(e) => return crate::cli::input_error(format!("{p}: {e}")),
        },
    };
    if let Some(b) = &image_bytes
        && Target::of_elf(b) != Some(Target::Thumb)
    {
        return crate::cli::input_error(format!(
            "{}: expected an ARM/Thumb ELF32 image",
            image_file.as_deref().unwrap_or("")
        ));
    }
    let prog = match parse::parse(src) {
        Ok(p) => p,
        Err(e) => {
            eprintln!("{file}:{}: [syntax] {}", e.line, e.msg);
            return ExitCode::from(3);
        }
    };
    let image: Option<BTreeMap<String, u64>> = match &image_bytes {
        None => None,
        Some(b) => match crate::object::symbol_addresses(b) {
            Ok(m) => Some(m),
            Err(e) => {
                return crate::cli::input_error(format!(
                    "{}: {e}",
                    image_file.as_deref().unwrap_or("")
                ));
            }
        },
    };
    let text = match &image_bytes {
        None => None,
        Some(b) => match crate::object::text_halfwords(b) {
            Ok(t) => Some(t),
            Err(e) => {
                return crate::cli::input_error(format!(
                    "{}: {e}",
                    image_file.as_deref().unwrap_or("")
                ));
            }
        },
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
                            format!(
                                "{}: {}",
                                Target::Thumb.reg_name(crate::isa::Reg(*r)),
                                e.display(&rep.names)
                            )
                        })
                        .collect();
                    let facts: Vec<String> = t
                        .facts
                        .iter()
                        .map(|p| p.display(&rep.names).to_string())
                        .collect();
                    println!("  @{k}: {} | {}", regs.join(", "), facts.join(", "));
                }
            }
        }
    }

    let safe_functions: Vec<_> = rep
        .funcs
        .iter()
        .filter(|f| f.kind == crate::syntax::FnKind::Safe && f.error.is_none())
        .collect();
    let blocked = if !prove {
        None
    } else if !rep.global.is_empty() {
        Some("proof requires a checker report without global errors".to_owned())
    } else if safe_functions.is_empty() {
        Some("proof requires at least one accepted safe function".to_owned())
    } else {
        None
    };
    if let Some(reason) = &blocked {
        println!("prove: blocked ({reason})");
    }

    let mut proof_errors = Vec::new();
    let stem = std::path::Path::new(file)
        .file_stem()
        .and_then(|s| s.to_str())
        .unwrap_or("prog");
    let module_id: String = stem
        .chars()
        .map(|c| if c.is_alphanumeric() { c } else { '_' })
        .collect();
    let module = format!("NoCompiler.Armv7em.Export.{module_id}");
    let mut proved = BTreeMap::new();
    if let Some(out) = &export_lean {
        let lean = export::to_lean(
            &rep,
            &module,
            image.as_ref(),
            text.as_ref(),
            prove && blocked.is_none(),
        );
        if let Err(e) = std::fs::write(out, &lean) {
            return crate::cli::input_error(format!("{out}: {e}"));
        }
        if prove && blocked.is_none() {
            let dir = lean_dir
                .clone()
                .map(std::path::PathBuf::from)
                .unwrap_or_else(crate::prove::default_lean_dir);
            for f in &safe_functions {
                let thm = format!(
                    "{module}.meets_{}",
                    crate::export::lean_ident(&f.name).trim_matches(['«', '»'])
                );
                match crate::prove::run_lean(&dir, &lean, &thm) {
                    Ok(ax) if crate::prove::standard(&ax) => {
                        println!("prove: {thm} (axioms: {})", ax.join(", "));
                        proved.insert(
                            f.name.clone(),
                            serde_json::json!({
                                "lean_module": out,
                                "theorem": thm,
                                "axioms": ax,
                                "kind": crate::ledger::ProofKind::Total.as_str(),
                            }),
                        );
                    }
                    Ok(ax) => {
                        println!("prove: not proved: nonstandard axioms {}", ax.join(", "));
                        proof_errors.push(format!("nonstandard axioms {}", ax.join(", ")));
                    }
                    Err(e) => {
                        println!("prove: not proved: {e}");
                        proof_errors.push(e);
                    }
                }
            }
        }
    }
    let proof_attempt = prove.then(|| {
        use serde_json::json;
        if let Some(reason) = &blocked {
            json!({"status": "blocked", "reason": reason})
        } else if !proof_errors.is_empty() {
            json!({"status": "failed", "reason": proof_errors.join("\n")})
        } else {
            json!({"status": "proved", "reason": null})
        }
    });
    let prove_ok = !prove || (blocked.is_none() && proof_errors.is_empty());
    if let Some(out) = ledger_out {
        let funcs: Vec<serde_json::Value> = rep
            .funcs
            .iter()
            .map(|f| {
                let status = match (&f.error, f.kind) {
                    (Some(_), _) => "rejected",
                    (None, crate::syntax::FnKind::Safe) => {
                        if proved.contains_key(&f.name) {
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
                    "evidence": proved.get(&f.name),
                    "error": f.error.as_ref().map(|e| serde_json::json!({
                        "rule": e.rule.as_str(), "line": e.line, "msg": e.msg})),
                    "queries": f.nqueries,
                })
            })
            .collect();
        let j = crate::cli::finish_ledger(
            serde_json::json!({
                "file": file,
                "functions": funcs,
                "global_errors": rep.global.iter().map(|error| serde_json::json!({
                    "line": error.line, "rule": error.rule.as_str(), "message": error.msg,
                })).collect::<Vec<_>>(),
            }),
            Target::Thumb,
            rep.ok(),
            proof_attempt,
        );
        if let Err(e) = std::fs::write(out, serde_json::to_string_pretty(&j).unwrap()) {
            return crate::cli::input_error(format!("{out}: {e}"));
        }
    }
    if rep.ok() && prove_ok {
        ExitCode::SUCCESS
    } else {
        ExitCode::from(1)
    }
}
