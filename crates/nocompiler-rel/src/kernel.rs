//! `nocompiler safe prove`: kernel proofs of the type checker's verdicts on linked images, one
//! function at a time (the port of `lean/scripts/kernelcheck.py`).
//!
//! ```text
//! nocompiler safe prove [--out FILE.jsonl] [--ledger OUT.json] [--ledger-from RESULTS.jsonl]
//!                       [--mem 4G] [--timeout SECS] [--log-dir DIR] FILE.s[:fn1,fn2] ...
//! ```
//!
//! For each typed-assembly file: assemble and link it (`ret` stubs for undefined callees), export
//! the checker's record against the linked image, and for each function named (or every function
//! of the record) prove
//!
//! ```text
//! theorem chk_<f> : fn_<f>.check code = true := by decide +kernel
//! ```
//!
//! in its own Lean process under a memory scope, followed by `#print axioms chk_<f>`. One process
//! at a time; before each, it waits until `MemAvailable` covers the memory limit (another job's
//! large Lean process). `Fn.check_sound` turns each theorem into `Meets` for the function, its
//! callees' signatures assumed. The kernel never runs native code; a proof counts only with the
//! standard axioms.
//!
//! One JSON line per function: file, function, result (proved | not-proved | out-of-memory |
//! timeout | heartbeats | lean-error), seconds, peak KB, axioms, return code, first error line.
//! `--ledger` also writes a compact ledger: per file, the Rust checker's statuses, with every
//! kernel-proved function marked proved. `--ledger-from` builds the ledger from earlier results
//! without running Lean. The limits default to `KERNEL_MEM` (4G), `KERNEL_TIMEOUT` (3600 s) and
//! `KERNEL_LOGDIR`.

use crate::prove::{cflags_for, clang, env_or, lean_dir, link, root, run, typed_command, which};
use serde_json::{Map, Value, json};
use std::collections::BTreeMap;
use std::io::Write as _;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};
use std::time::{Duration, Instant};

const STANDARD: [&str; 3] = ["propext", "Classical.choice", "Quot.sound"];

#[derive(clap::Args)]
pub struct Args {
    /// Append function results to this JSON Lines file.
    #[arg(long)]
    out: Option<String>,
    /// Write a JSON ledger.
    #[arg(long)]
    ledger: Option<String>,
    /// Rebuild the ledger from an existing JSON Lines file.
    #[arg(long, requires = "ledger")]
    ledger_from: Option<String>,
    /// Memory limit per Lean job, e.g. 4G (KERNEL_MEM).
    #[arg(long, value_parser = crate::cli::memory_limit)]
    mem: Option<String>,
    /// Time limit per Lean job in seconds (KERNEL_TIMEOUT).
    #[arg(long, value_parser = clap::value_parser!(u64).range(1..=i64::MAX as u64))]
    timeout: Option<u64>,
    /// Directory for Lean logs (KERNEL_LOGDIR).
    #[arg(long)]
    log_dir: Option<String>,
    #[arg(long, hide = true)]
    checker: Option<String>,
    #[arg(required = true, value_name = "FILE.s[:FUNCTIONS]")]
    files: Vec<String>,
}

struct Opts {
    mem: String,
    timeout: u64,
    log_dir: Option<String>,
}

fn mem_bytes(s: &str) -> u64 {
    crate::cli::memory_bytes(s).unwrap_or(4 << 30)
}

/// A `/proc/meminfo` field in bytes; `None` where there is no such file (macOS, Windows).
fn meminfo(field: &str) -> Option<u64> {
    std::fs::read_to_string("/proc/meminfo").ok().and_then(|t| {
        t.lines().find_map(|l| {
            l.strip_prefix(field)
                .and_then(|r| r.strip_prefix(':'))
                .and_then(|r| r.split_whitespace().next())
                .and_then(|k| k.parse::<u64>().ok())
                .map(|k| k * 1024)
        })
    })
}

fn mem_available() -> u64 {
    meminfo("MemAvailable").unwrap_or(u64::MAX)
}

/// Whether to wait for `want` bytes to be free before starting Lean. The wait is for other jobs
/// to finish; an amount larger than the machine's memory never comes free, so it is not waited
/// for (the 8G default on a smaller machine waited forever, silently).
fn waits_for(want: u64, total: Option<u64>) -> bool {
    total.is_none_or(|t| want <= t)
}

/// Wait until `--mem` is free, saying so once per run rather than sitting silent.
fn wait_for_memory(mem: &str) {
    use std::sync::atomic::{AtomicBool, Ordering};
    static SAID: AtomicBool = AtomicBool::new(false);
    let want = mem_bytes(mem);
    let total = meminfo("MemTotal");
    if !waits_for(want, total) {
        if !SAID.swap(true, Ordering::Relaxed) {
            eprintln!(
                "note: --mem {mem} is more than this machine's {} MiB; starting Lean without waiting \
                 for it to be free (--mem or KERNEL_MEM sets it)",
                total.unwrap_or(0) >> 20
            );
        }
        return;
    }
    while mem_available() < want {
        if !SAID.swap(true, Ordering::Relaxed) {
            eprintln!(
                "waiting for {mem} of free memory before starting Lean ({} MiB free; \
                 --mem or KERNEL_MEM lowers it)",
                mem_available() >> 20
            );
        }
        std::thread::sleep(Duration::from_secs(30));
    }
}

fn ident(name: &str) -> String {
    name.chars()
        .map(|c| {
            if c.is_ascii_alphanumeric() || c == '_' {
                c
            } else {
                '_'
            }
        })
        .collect()
}

/// The path as the Python script printed it: relative to the source tree when inside it.
fn rel(src: &str) -> String {
    let p = std::fs::canonicalize(src).unwrap_or_else(|_| PathBuf::from(src));
    let r = std::fs::canonicalize(root()).unwrap_or_else(|_| root());
    p.strip_prefix(&r)
        .map(|x| x.to_string_lossy().into_owned())
        .unwrap_or_else(|_| src.to_string())
}

/// A scratch directory, removed on drop.
struct Tmp(PathBuf);
impl Tmp {
    fn new(tag: &str) -> Result<Tmp, String> {
        let d = std::env::temp_dir().join(format!("kernelcheck-{}-{tag}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        std::fs::create_dir_all(&d).map_err(|e| format!("{}: {e}", d.display()))?;
        Ok(Tmp(d))
    }
}
impl Drop for Tmp {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

/// The exported record on the linked image with `def code`, and the functions in it.
fn module(src: &str, tmp: &Path) -> Result<(String, Vec<String>), String> {
    let text = std::fs::read_to_string(src).map_err(|e| format!("{src}: {e}"))?;
    let stem = ident(
        &Path::new(src)
            .file_stem()
            .map(|s| s.to_string_lossy().into_owned())
            .unwrap_or_default(),
    );
    let obj = tmp.join(format!("{stem}.o"));
    let a64 = nocompiler_typed::target::Target::detect(&text)
        == Some(nocompiler_typed::target::Target::Aarch64);
    if !run(Command::new(clang())
        .args(cflags_for(&text))
        .arg(src)
        .arg("-o")
        .arg(&obj))?
    .status
    .success()
    {
        return Err("assemble failed".into());
    }
    let elf = tmp.join(format!("{stem}.elf"));
    link(&text, &obj, &elf, tmp, &stem).map_err(|_| "link failed".to_string())?;
    let exp = tmp.join(format!("{stem}.export.lean"));
    let mut ck = typed_command()?;
    let _ = ck
        .arg("check")
        .arg(src)
        .arg("--export-lean")
        .arg(&exp)
        .arg("--image")
        .arg(&elf)
        .output();
    let body = std::fs::read_to_string(&exp).map_err(|_| "no record".to_string())?;
    let bytes = std::fs::read(&elf).map_err(|e| e.to_string())?;
    let e = nocompiler_rv::elf::Elf::parse(&bytes).map_err(|_| "no linked .text".to_string())?;
    let sec = e
        .sections
        .iter()
        .find(|s| s.name == ".text")
        .ok_or("no linked .text")?;
    let data = &bytes[sec.offset as usize..(sec.offset + sec.size) as usize];
    let ws: Vec<String> = data
        .chunks_exact(4)
        .map(|c| format!("0x{:08x}#32", u32::from_le_bytes([c[0], c[1], c[2], c[3]])))
        .collect();
    let ns = body
        .lines()
        .find_map(|l| {
            l.strip_prefix("namespace ")
                .map(|n| n.split_whitespace().next().unwrap_or("").to_string())
        })
        .ok_or("no namespace in the record")?;
    // the AArch64 record already holds the linked code (it was exported with --image)
    let head = if a64 {
        format!("{body}\n\nopen {ns}\nopen NoCompiler NoCompiler.A64\n\n")
    } else {
        format!(
            "{body}\n\nopen {ns}\nopen NoCompiler NoCompiler.Typed\n\ndef code : Code := ⟨0x{:x}#64, #[{}]⟩\n\n",
            sec.addr,
            ws.join(", ")
        )
    };
    // `/-- `name`: section S offset 0x…`: the functions of the record
    let names = body
        .lines()
        .filter_map(|l| {
            let r = l.strip_prefix("/-- `")?;
            let (name, rest) = r.split_once("`: section ")?;
            let mut w = rest.split_whitespace();
            let (_sec, kw, off) = (w.next()?, w.next()?, w.next()?);
            (kw == "offset" && off.starts_with("0x")).then(|| name.to_string())
        })
        .collect();
    Ok((head, names))
}

/// Prove one function's verdict in the kernel.
fn prove(o: &Opts, head: &str, name: &str, tmp: &Path) -> Map<String, Value> {
    let id = ident(name);
    let f = tmp.join(format!("chk_{id}.lean"));
    let text = format!(
        "{head}set_option maxRecDepth 100000 in\ntheorem chk_{id} : fn_{id}.check code = true := by decide +kernel\n\n#print axioms chk_{id}\n"
    );
    let mut row = Map::new();
    row.insert("function".into(), json!(name));
    if let Err(e) = std::fs::write(&f, text) {
        row.insert("result".into(), json!("lean-error"));
        row.insert("error".into(), json!(e.to_string()));
        return row;
    }
    wait_for_memory(&o.mem);
    let t0 = Instant::now();
    let unit = format!("kernelcheck-{}-{id}", std::process::id());
    let mut cmd: Vec<String> = Vec::new();
    if which("systemd-run").is_some() {
        cmd.extend(
            [
                "systemd-run",
                "--user",
                "--scope",
                "--quiet",
                &format!("--unit={unit}"),
                "-p",
                &format!("MemoryMax={}", o.mem),
                "-p",
                "MemorySwapMax=0",
                "-p",
                &format!("RuntimeMaxSec={}", o.timeout + 60),
                &format!("--setenv=PATH={}", env_or("PATH", "")),
                "--",
            ]
            .map(String::from),
        );
    }
    if Path::new("/usr/bin/time").exists() {
        cmd.extend(["/usr/bin/time", "-f", "PEAK %M"].map(String::from));
    }
    cmd.extend([
        "timeout".into(),
        o.timeout.to_string(),
        "lake".into(),
        "env".into(),
        "lean".into(),
    ]);
    cmd.push(f.to_string_lossy().into_owned());
    let r = Command::new(&cmd[0])
        .args(&cmd[1..])
        .current_dir(lean_dir())
        .output();
    let secs = (t0.elapsed().as_secs_f64() * 10.0).round() / 10.0;
    let (rc, out) = match r {
        Ok(o) => (
            o.status.code().unwrap_or(-9),
            String::from_utf8_lossy(&o.stdout).into_owned() + &String::from_utf8_lossy(&o.stderr),
        ),
        Err(e) => (127, format!("error: {e}")),
    };
    let peak: Option<u64> = out
        .lines()
        .filter_map(|l| {
            l.trim()
                .strip_prefix("PEAK ")
                .and_then(|p| p.trim().parse().ok())
        })
        .next();
    let ax: Option<Vec<String>> = if let Some(i) = out.find("depends on axioms: [") {
        let s = &out[i + "depends on axioms: [".len()..];
        let j = s.find(']').unwrap_or(s.len());
        Some(
            s[..j]
                .split(',')
                .map(|x| x.trim().to_string())
                .filter(|x| !x.is_empty())
                .collect(),
        )
    } else if out.contains("does not depend on any axioms") {
        Some(vec![])
    } else {
        None
    };
    let err: Option<String> = out.lines().find(|l| l.contains("error")).map(String::from);
    if let Some(d) = &o.log_dir {
        let _ = std::fs::write(
            Path::new(d).join(format!("{id}.log")),
            format!("returncode {rc}\n{out}"),
        );
    }
    // the scope's OOM kill takes /usr/bin/time down too (no PEAK line); the journal says so
    let journal = Command::new("journalctl")
        .args(["--user", "-u", &format!("{unit}.scope"), "--no-pager", "-q"])
        .output()
        .map(|o| String::from_utf8_lossy(&o.stdout).to_lowercase())
        .unwrap_or_default();
    let oom = journal.contains("oom") || (journal.contains("memory") && journal.contains("kill"));
    let result = if oom
        || rc == 137
        || rc == 143
        || out.contains("Killed")
        || (peak.is_none() && rc == -9)
    {
        "out-of-memory"
    } else if rc == 124 {
        "timeout"
    } else if err.as_deref().is_some_and(|e| e.contains("heartbeat")) {
        "heartbeats"
    } else if rc == 0
        && err.is_none()
        && ax
            .as_ref()
            .is_some_and(|a| a.iter().all(|x| STANDARD.contains(&x.as_str())))
    {
        "proved"
    } else if err.as_deref().is_some_and(|e| e.contains("decide")) {
        "not-proved"
    } else {
        "lean-error"
    };
    row.insert("result".into(), json!(result));
    row.insert("seconds".into(), json!(secs));
    row.insert("peak_kb".into(), json!(peak));
    row.insert("axioms".into(), json!(ax));
    row.insert("returncode".into(), json!(rc));
    let diagnostic = err.or_else(|| {
        (rc != 0)
            .then(|| {
                out.lines()
                    .find(|line| !line.trim().is_empty())
                    .map(str::to_owned)
            })
            .flatten()
    });
    row.insert("error".into(), json!(diagnostic));
    row
}

/// The compact ledger of one file: the Rust checker's statuses, kernel-proved functions marked
/// proved.
fn ledger_entry(src: &str, results: &BTreeMap<(String, String), Map<String, Value>>) -> Value {
    let mut funcs: Vec<Value> = vec![];
    let mut undef: Vec<String> = vec![];
    if let Ok(tmp) = Tmp::new("ledger") {
        let led = tmp.0.join("ledger.json");
        if let Ok(mut ck) = typed_command() {
            let _ = ck.arg("check").arg(src).arg("--ledger").arg(&led).output();
        }
        let obj = tmp.0.join("x.o");
        let text = std::fs::read_to_string(src).unwrap_or_default();
        let ok = run(Command::new(clang())
            .args(cflags_for(&text))
            .arg(src)
            .arg("-o")
            .arg(&obj))
        .map(|r| r.status.success())
        .unwrap_or(false);
        if ok {
            if let Ok(b) = std::fs::read(&obj) {
                if let Ok(e) = nocompiler_rv::elf::Elf::parse(&b) {
                    undef = e
                        .symbols
                        .iter()
                        .filter(|s| s.shndx == 0 && !s.name.is_empty() && !s.name.starts_with('.'))
                        .map(|s| s.name.clone())
                        .collect();
                    undef.sort();
                    undef.dedup();
                }
            }
        }
        if let Ok(t) = std::fs::read_to_string(&led) {
            if let Ok(v) = serde_json::from_str::<Value>(&t) {
                funcs = v
                    .get("functions")
                    .and_then(|f| f.as_array())
                    .cloned()
                    .unwrap_or_default();
            }
        }
    }
    let file = rel(src);
    let out: Vec<Value> = funcs
        .iter()
        .map(|f| {
            let name = f
                .get("name")
                .and_then(|x| x.as_str())
                .unwrap_or("")
                .to_string();
            let status = f
                .get("status")
                .and_then(|x| x.as_str())
                .unwrap_or("")
                .to_string();
            let mut e = Map::new();
            e.insert("name".into(), json!(name));
            e.insert("status".into(), json!(status));
            if let Some(r) = results.get(&(file.clone(), name.clone())) {
                let mut k = Map::new();
                for key in ["result", "seconds", "peak_kb", "mode"] {
                    if let Some(v) = r.get(key).filter(|v| !v.is_null()) {
                        k.insert(key.into(), v.clone());
                    }
                }
                e.insert("kernel".into(), Value::Object(k));
                if r.get("result").and_then(|x| x.as_str()) == Some("proved") && status == "checked"
                {
                    let id = ident(&name);
                    e.insert("status".into(), json!("proved"));
                    e.insert(
                        "evidence".into(),
                        json!({
                            "lean_module": "nocompiler safe prove (linked image)",
                            "theorem": format!("chk_{id} : fn_{id}.check code = true"),
                            "axioms": r.get("axioms"),
                            "callees_assumed": undef,
                        }),
                    );
                }
            }
            Value::Object(e)
        })
        .collect();
    json!({"file": file, "functions": out})
}

fn write_ledger(
    path: &str,
    files: &[String],
    results: &BTreeMap<(String, String), Map<String, Value>>,
) -> Result<(), String> {
    let led = json!({
        "checker": "nocompiler safe prove",
        "meaning": "proved: Fn.check_sound with a kernel proof of fn.check on the linked image (standard axioms only); checked: the Rust checker alone (trusted)",
        "files": files.iter().map(|f| ledger_entry(f, results)).collect::<Vec<_>>(),
    });
    let text = serde_json::to_string_pretty(&led).map_err(|e| e.to_string())?;
    std::fs::write(path, text).map_err(|e| format!("{path}: {e}"))
}

impl Args {
    pub fn run(self) -> ExitCode {
        let o = Opts {
            mem: self
                .mem
                .clone()
                .unwrap_or_else(|| env_or("KERNEL_MEM", "4G")),
            timeout: self
                .timeout
                .unwrap_or_else(|| env_or("KERNEL_TIMEOUT", "3600").parse().unwrap_or(3600)),
            log_dir: self
                .log_dir
                .clone()
                .or_else(|| std::env::var("KERNEL_LOGDIR").ok()),
        };
        let mut srcs: Vec<String> = self
            .files
            .iter()
            .map(|s| s.split_once(':').map(|x| x.0).unwrap_or(s).to_string())
            .collect();
        srcs.sort();
        srcs.dedup();
        if let Some(from) = &self.ledger_from {
            let mut results = BTreeMap::new();
            let text = match std::fs::read_to_string(from) {
                Ok(t) => t,
                Err(e) => {
                    eprintln!("{from}: {e}");
                    return ExitCode::from(3);
                }
            };
            for (index, line) in text
                .lines()
                .enumerate()
                .filter(|(_, l)| !l.trim().is_empty())
            {
                let r = match serde_json::from_str::<Map<String, Value>>(line) {
                    Ok(row) => row,
                    Err(e) => {
                        eprintln!("{from}:{}: {e}", index + 1);
                        return ExitCode::from(3);
                    }
                };
                let fields = (
                    r.get("file").and_then(Value::as_str),
                    r.get("function").and_then(Value::as_str),
                    r.get("result").and_then(Value::as_str),
                );
                let (Some(file), Some(function), Some(_)) = fields else {
                    eprintln!(
                        "{from}:{}: expected file, function and result strings",
                        index + 1
                    );
                    return ExitCode::from(3);
                };
                results.insert((file.to_owned(), function.to_owned()), r);
            }
            let Some(out) = &self.ledger else {
                eprintln!("--ledger-from needs --ledger OUT.json");
                return ExitCode::from(2);
            };
            return match write_ledger(out, &srcs, &results) {
                Ok(()) => ExitCode::SUCCESS,
                Err(e) => {
                    eprintln!("{e}");
                    ExitCode::from(3)
                }
            };
        }
        let mut out = match self
            .out
            .as_ref()
            .map(|path| {
                std::fs::OpenOptions::new()
                    .create(true)
                    .append(true)
                    .open(path)
                    .map_err(|e| format!("{path}: {e}"))
            })
            .transpose()
        {
            Ok(out) => out,
            Err(e) => {
                eprintln!("{e}");
                return ExitCode::from(3);
            }
        };
        let mut collected = BTreeMap::new();
        let mut all_proved = true;
        let mut invalid_input = false;
        for (n, spec) in self.files.iter().enumerate() {
            let (src, only) = match spec.split_once(':') {
                Some((s, fs)) => (
                    s.to_string(),
                    fs.split(',').map(String::from).collect::<Vec<_>>(),
                ),
                None => (spec.clone(), vec![]),
            };
            let rows: Vec<Map<String, Value>> = match Tmp::new(&n.to_string()) {
                Err(e) => vec![{
                    let mut m = Map::new();
                    m.insert("function".into(), json!("*"));
                    m.insert("result".into(), json!(e));
                    m
                }],
                Ok(_) if let Err(e) = std::fs::read_to_string(&src) => vec![Map::from_iter([
                    ("function".into(), json!("*")),
                    ("result".into(), json!("invalid-input")),
                    ("error".into(), json!(format!("{src}: {e}"))),
                ])],
                Ok(tmp) => match module(&src, &tmp.0) {
                    Err(why) => vec![{
                        let mut m = Map::new();
                        m.insert("function".into(), json!("*"));
                        m.insert("result".into(), json!(why));
                        m
                    }],
                    Ok((_, names))
                        if names.is_empty() || only.iter().any(|f| !names.contains(f)) =>
                    {
                        let missing: Vec<_> = only.iter().filter(|f| !names.contains(f)).collect();
                        vec![Map::from_iter([
                            ("function".into(), json!("*")),
                            ("result".into(), json!("invalid-input")),
                            (
                                "error".into(),
                                json!(format!(
                                    "no eligible proof functions or unknown selection: {missing:?}"
                                )),
                            ),
                        ])]
                    }
                    Ok((head, names)) => names
                        .iter()
                        .filter(|n| only.is_empty() || only.contains(n))
                        .map(|n| prove(&o, &head, n, &tmp.0))
                        .collect(),
                },
            };
            for r in rows {
                let mut row = Map::new();
                row.insert("file".into(), json!(rel(&src)));
                row.extend(r);
                invalid_input |= row["result"] == "invalid-input";
                all_proved &= row.get("result").and_then(|x| x.as_str()) == Some("proved");
                let line = Value::Object(row.clone()).to_string();
                println!("{line}");
                if let Some(fh) = &mut out
                    && let Err(e) = writeln!(fh, "{line}")
                {
                    eprintln!("writing proof results: {e}");
                    return ExitCode::from(3);
                }
                let k = (
                    row.get("file")
                        .and_then(|x| x.as_str())
                        .unwrap_or("")
                        .to_string(),
                    row.get("function")
                        .and_then(|x| x.as_str())
                        .unwrap_or("")
                        .to_string(),
                );
                collected.insert(k, row);
            }
        }
        if let Some(out) = &self.ledger {
            if let Err(e) = write_ledger(out, &srcs, &collected) {
                eprintln!("{e}");
                return ExitCode::from(1);
            }
        }
        if invalid_input {
            ExitCode::from(3)
        } else if all_proved && !collected.is_empty() {
            ExitCode::SUCCESS
        } else {
            ExitCode::from(1)
        }
    }
}

#[cfg(test)]
mod memory_tests {
    use super::{mem_bytes, waits_for};

    #[test]
    fn more_than_the_machine_has_is_not_waited_for() {
        let gib = 1u64 << 30;
        // the default on the 7.5 GB machine that waited forever
        assert!(!waits_for(mem_bytes("8G"), Some(7 * gib + gib / 2)));
        assert!(waits_for(mem_bytes("3G"), Some(7 * gib + gib / 2)));
        assert!(waits_for(mem_bytes("8G"), Some(8 * gib)));
        // no /proc/meminfo: mem_available is unbounded, so the loop does not run either
        assert!(waits_for(mem_bytes("8G"), None));
    }
}
