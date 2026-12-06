use super::{check, export, parse};
use crate::cli::CheckArgs;
use crate::target::Target;
use std::path::PathBuf;
use std::process::ExitCode;

pub(crate) fn check_file(path: &str, source: &str, args: &CheckArgs) -> ExitCode {
    match check_source(path, source, args) {
        Ok(ok) => {
            if ok {
                ExitCode::SUCCESS
            } else {
                ExitCode::from(1)
            }
        }
        Err(message) => {
            eprintln!("{path}: {message}");
            ExitCode::from(3)
        }
    }
}

fn check_source(path: &str, source: &str, args: &CheckArgs) -> Result<bool, String> {
    if args.object.is_some() || args.export_json.is_some() || args.certs {
        return Err("Thumb checking supports source, linked --image and --export-lean".into());
    }
    let program = parse::parse(source).map_err(|e| format!("{}: {}", e.line, e.msg))?;
    let report = check::check_program(&program);
    let image = args
        .image
        .as_ref()
        .map(|path| -> Result<export::Image, String> {
            let bytes = std::fs::read(path).map_err(|e| format!("{path}: {e}"))?;
            if Target::of_elf(&bytes) != Some(Target::Thumb) {
                return Err(format!("{path}: expected a Thumb ELF32 image"));
            }
            let (base, text) = crate::object::text_halfwords(&bytes)?;
            let symbols = crate::object::symbol_addresses(&bytes)?;
            Ok(export::Image {
                base,
                text,
                symbols,
            })
        })
        .transpose()?;
    for f in &report.functions {
        println!("{}: checked", f.name);
        if args.states {
            for (k, t) in f.types.iter().enumerate() {
                if let Some(t) = t {
                    println!("  {k}: {t:?}");
                }
            }
        }
    }
    for sig in &report.assumptions {
        let kind = if sig.kind == crate::syntax::FnKind::Extern {
            "external"
        } else {
            "assumed"
        };
        println!("{}: {kind}", sig.name);
    }
    for (name, e) in &report.errors {
        eprintln!(
            "{name}: rejected [{}] {path}:{}: {}",
            e.rule.as_str(),
            e.line,
            e.msg
        );
    }
    if let Some(ledger) = &args.ledger {
        let mut data = String::new();
        for f in &report.functions {
            data.push_str(&format!("{}: checked\n", f.name));
        }
        for (name, e) in &report.errors {
            data.push_str(&format!(
                "{name}: rejected [{}] {}\n",
                e.rule.as_str(),
                e.msg
            ));
        }
        std::fs::write(ledger, data).map_err(|e| format!("{ledger}: {e}"))?;
    }
    if let Some(out) = &args.export_lean {
        let text = export::to_lean(&report, "CheckedThumb", image.as_ref(), args.prove)?;
        std::fs::write(out, &text).map_err(|e| format!("{out}: {e}"))?;
        if args.prove && report.errors.is_empty() {
            if report.functions.is_empty() {
                return Err("no checked Thumb function to prove".into());
            }
            let lean = args
                .lean_dir
                .as_ref()
                .map(PathBuf::from)
                .unwrap_or_else(crate::prove::default_lean_dir);
            if export::program_proof(&report) {
                let axioms = crate::prove::run_lean(&lean, &text, "CheckedThumb.program_ok")?;
                println!("Thumb program proved ({})", axioms.join(", "));
            } else {
                for f in &report.functions {
                    let theorem = format!("CheckedThumb.{}", export::theorem_name(&f.name));
                    let axioms = crate::prove::run_lean(&lean, &text, &theorem)?;
                    println!("{}: proved ({})", f.name, axioms.join(", "));
                }
            }
        }
    }
    Ok(report.errors.is_empty())
}
