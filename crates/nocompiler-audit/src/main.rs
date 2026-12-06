//! `nocompiler-audit statements`: the statement audit (docs/audit/statements.md).

use nocompiler_audit::{
    ALLOWED, FORBIDDEN, Statement, audit, norm, parse_file, parse_statements, template_drift,
    uncovered_templates,
};
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};

const USAGE: &str =
    "usage: nocompiler-audit statements [--root DIR] [--file FILE] [--statements JSONL]
       nocompiler-audit skeleton [--root DIR] MODULE THEOREM...

statements  check docs/audit/statements.toml against the Lean statements (exit 1 on any finding)
skeleton    print file entries for theorems not yet listed (categories left as TODO)

--root DIR          repository root (default: the current directory)
--file FILE         hypothesis file (default: ROOT/docs/audit/statements.toml)
--statements JSONL  use this output of lean/scripts/statements.lean instead of running Lean
NOCOMPILER_LAKE     the lake command (default: lake)";

fn lean_statements(root: &Path, module: &str, names: &[&str]) -> Result<String, String> {
    let lake = std::env::var("NOCOMPILER_LAKE").unwrap_or_else(|_| "lake".into());
    let out = Command::new(&lake)
        .current_dir(root.join("lean"))
        .args([
            "env",
            "lean",
            "--run",
            "scripts/statements.lean",
            module,
            "--",
        ])
        .args(names)
        .output()
        .map_err(|e| format!("{lake}: {e}"))?;
    let stdout = String::from_utf8_lossy(&out.stdout).into_owned();
    if !out.status.success() {
        return Err(format!(
            "statements.lean on {module} failed ({}):\n{stdout}{}",
            out.status,
            String::from_utf8_lossy(&out.stderr)
        ));
    }
    Ok(stdout)
}

/// Runs Lean once per module (importing several unrelated test modules into one environment
/// can clash on auto-generated equation lemmas).
fn collect(root: &Path, wanted: &[(&str, &str)]) -> Result<BTreeMap<String, Statement>, String> {
    let mut by_module: BTreeMap<&str, Vec<&str>> = BTreeMap::new();
    for (m, n) in wanted {
        by_module.entry(m).or_default().push(n);
    }
    let mut all = BTreeMap::new();
    for (m, names) in by_module {
        all.extend(parse_statements(&lean_statements(root, m, &names)?)?);
    }
    Ok(all)
}

fn toml_str(s: &str) -> String {
    serde_json::to_string(s).unwrap()
}

fn statements(root: &Path, file: &Path, json: Option<&Path>) -> Result<bool, String> {
    let text = std::fs::read_to_string(file).map_err(|e| format!("{}: {e}", file.display()))?;
    let f = parse_file(&text).map_err(|e| format!("{}: {e}", file.display()))?;
    let stmts = match json {
        Some(p) => parse_statements(
            &std::fs::read_to_string(p).map_err(|e| format!("{}: {e}", p.display()))?,
        )?,
        None => collect(
            root,
            &f.theorems
                .iter()
                .map(|t| (t.module.as_str(), t.name.as_str()))
                .collect::<Vec<_>>(),
        )?,
    };
    let mut errs = audit(&f, &stmts);
    errs.extend(f.theorems.iter().filter_map(|t| template_drift(root, t)));
    let hyps: usize = f.theorems.iter().map(|t| t.hypotheses.len()).sum();
    for w in uncovered_templates(root, &f.theorems) {
        eprintln!("not covered: {w}");
    }
    if errs.is_empty() {
        println!(
            "statement audit: {} theorems, {hyps} hypotheses, all listed and in allowed categories",
            f.theorems.len()
        );
        for t in &f.theorems {
            let cats: Vec<String> = t
                .hypotheses
                .iter()
                .map(|h| format!("{} ({})", h.name, h.category))
                .collect();
            println!("  {}: {}", t.name, cats.join(", "));
        }
        Ok(true)
    } else {
        for e in &errs {
            eprintln!("FAIL {e}");
        }
        eprintln!(
            "statement audit: {} finding(s); see docs/audit/statements.md (categories: {})",
            errs.len(),
            ALLOWED
                .iter()
                .chain(FORBIDDEN)
                .map(|(k, _)| *k)
                .collect::<Vec<_>>()
                .join(", ")
        );
        Ok(false)
    }
}

fn skeleton(root: &Path, module: &str, names: &[String]) -> Result<bool, String> {
    let wanted: Vec<(&str, &str)> = names.iter().map(|n| (module, n.as_str())).collect();
    let stmts = collect(root, &wanted)?;
    for n in names {
        let Some(s) = stmts.get(n).filter(|s| !s.missing) else {
            return Err(format!("{n}: not found in {module}"));
        };
        println!(
            "[[theorem]]\nname = {}\nmodule = {}\nabout = \"TODO\"",
            toml_str(n),
            toml_str(module)
        );
        for b in s.binders.iter().filter(|b| b.prop) {
            println!(
                "\n[[theorem.hypothesis]]\nname = {}\ncategory = \"TODO\"\nsource = \"TODO\"\ntype = {}",
                toml_str(&b.name),
                toml_str(&norm(&b.ty))
            );
        }
        println!();
    }
    Ok(true)
}

fn main() -> ExitCode {
    let mut args = std::env::args().skip(1);
    let Some(cmd) = args.next() else {
        eprintln!("{USAGE}");
        return ExitCode::from(2);
    };
    let mut root = PathBuf::from(".");
    let mut file = None;
    let mut json = None;
    let mut rest = Vec::new();
    while let Some(a) = args.next() {
        match a.as_str() {
            "--root" => root = args.next().map(PathBuf::from).unwrap_or(root),
            "--file" => file = args.next().map(PathBuf::from),
            "--statements" => json = args.next().map(PathBuf::from),
            "-h" | "--help" => {
                println!("{USAGE}");
                return ExitCode::SUCCESS;
            }
            _ => rest.push(a),
        }
    }
    let file = file.unwrap_or_else(|| root.join("docs/audit/statements.toml"));
    let result = match (cmd.as_str(), rest.as_slice()) {
        ("statements", []) => statements(&root, &file, json.as_deref()),
        ("skeleton", [module, names @ ..]) if !names.is_empty() => skeleton(&root, module, names),
        _ => {
            eprintln!("{USAGE}");
            return ExitCode::from(2);
        }
    };
    match result {
        Ok(true) => ExitCode::SUCCESS,
        Ok(false) => ExitCode::from(1),
        Err(e) => {
            eprintln!("error: {e}");
            ExitCode::from(2)
        }
    }
}
