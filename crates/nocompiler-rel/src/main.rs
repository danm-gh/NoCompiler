//! nocompiler-rel: propose relational certificates for two RISC-V functions.
//!
//!     nocompiler-rel infer|check --left L.elf:ENTRY:SIZE --right R.elf:ENTRY:SIZE
//!                          [--outs 10,11] [--zone N | --zone-auto] [--runs N] [--seed S]
//!
//! Prints candidate certificates in the text notation of lean/scripts/relcert.py, best first,
//! separated by lines `---`. Nothing printed is trusted: lean/scripts/relcheck.py has the Lean
//! checker decide (docs/typed/relational.md).

mod check;
mod emu;
mod infer;
mod linalg;

use emu::Code;
use std::process::ExitCode;

fn side(spec: &str) -> Result<(Code, u64), String> {
    let mut it = spec.rsplitn(3, ':');
    let size = it.next().ok_or("FILE:ENTRY:SIZE")?;
    let entry = it.next().ok_or("FILE:ENTRY:SIZE")?;
    let file = it.next().ok_or("FILE:ENTRY:SIZE")?;
    let num = |s: &str| -> Result<u64, String> {
        let s = s.trim();
        let r = if let Some(h) = s.strip_prefix("0x") { u64::from_str_radix(h, 16) } else { s.parse() };
        r.map_err(|e| format!("{s}: {e}"))
    };
    let (entry, size) = (num(entry)?, num(size)?);
    let bytes = std::fs::read(file).map_err(|e| format!("{file}: {e}"))?;
    let t = nocompiler_rv::Text::of_elf(&bytes)?;
    Ok((Code { base: t.text_addr, words: t.text, lo: entry, hi: entry + size }, entry))
}

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let cmd = args.first().cloned().unwrap_or_default();
    if cmd != "infer" && cmd != "check" {
        eprintln!("usage: nocompiler-rel infer --left L.elf:ENTRY:SIZE --right R.elf:ENTRY:SIZE [--outs 10,11] [--zone N] [--runs N] [--seed S]");
        return ExitCode::from(2);
    }
    let mut left = None;
    let mut right = None;
    let mut o = infer::Opts { outs: vec![10], zone: 0, zone_auto: false, runs: 48, seed: 0x9e3779b97f4a7c15 };
    let mut bound: Option<u64> = None;
    let mut i = 1;
    while i < args.len() {
        let v = args.get(i + 1).cloned().unwrap_or_default();
        match args[i].as_str() {
            "--left" => left = Some(v),
            "--right" => right = Some(v),
            "--outs" => o.outs = v.split(',').filter(|s| !s.is_empty()).filter_map(|s| s.parse().ok()).collect(),
            "--zone" => o.zone = v.parse().unwrap_or(0),
            "--zone-auto" => {
                o.zone_auto = true;
                i += 1;
                continue;
            }
            "--runs" => o.runs = v.parse().unwrap_or(48),
            "--bound" => bound = u64::from_str_radix(v.trim_start_matches("0x"), 16).ok(),
            "--seed" => o.seed = v.parse().unwrap_or(o.seed),
            a => {
                eprintln!("unknown argument {a}");
                return ExitCode::from(2);
            }
        }
        i += 2;
    }
    let (Some(l), Some(r)) = (left, right) else {
        eprintln!("--left and --right are required");
        return ExitCode::from(2);
    };
    let ((cl, el), (cr, er)) = match (side(&l), side(&r)) {
        (Ok(a), Ok(b)) => (a, b),
        (Err(e), _) | (_, Err(e)) => {
            eprintln!("{e}");
            return ExitCode::from(2);
        }
    };
    if cmd == "check" {
        let t = std::time::Instant::now();
        let v = check::check(&cl, el, &cr, er, &o.outs, o.zone, bound);
        println!("{} ({} atoms, {} values, {:?})", if v.equal { "equal" } else { "not shown equal" }, v.atoms, v.lins, t.elapsed());
        for r in &v.reasons {
            println!("  {r}");
        }
        return if v.equal { ExitCode::SUCCESS } else { ExitCode::from(1) };
    }
    let (cands, note) = infer::infer(&cl, el, &cr, er, &o);
    if let Some(n) = note {
        eprint!("{n}");
    }
    println!("{}", cands.join("---\n"));
    if cands.is_empty() { ExitCode::from(1) } else { ExitCode::SUCCESS }
}
