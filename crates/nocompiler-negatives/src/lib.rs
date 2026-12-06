//! The negative-test harness (tests/negative/README.md).
//!
//! `tests/negative/cases.toml` lists cases with a label:
//!
//! * `semantic-negative`: not equivalent / not safe / not bound; must always be rejected. Accepted
//!   is a failure. With `xfail = "why"` an accepted case is reported (a known soundness bug with a
//!   fix in flight) and a rejected one fails until the `xfail` is removed.
//! * `unsupported`: rejected today, may become accepted once proved sound; acceptance is reported
//!   as progress, not a failure.
//! * `positive`: the control of a family; must be accepted, so a broken setup (no Lean, a missing
//!   tool) cannot make the negatives pass by rejecting everything.
//! * `pending`: a planned case without a runnable form yet (`blocked_on` says what it waits for).
//!
//! A case is a command (`run`, with `{bin}` the directory of the release binaries) whose
//! acceptance is its exit code (`accept_exit`, default 0) and, with `accept_json`, fields of the
//! last JSON object it prints; or a Lean module (`lean`) whose `example`s state the rejections and
//! which `lake build` builds (a module that no longer builds fails CI there; `--lean` builds it here).

use serde::Deserialize;
use std::collections::BTreeMap;
use std::path::PathBuf;
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Manifest {
    #[serde(default = "default_timeout")]
    pub timeout: u64,
    #[serde(rename = "case")]
    pub cases: Vec<Case>,
}

fn default_timeout() -> u64 {
    300
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Case {
    pub id: String,
    pub label: String,
    /// What the case breaks, in one line.
    pub what: String,
    /// The plan v4 §4 item (or review finding) it covers.
    #[serde(default)]
    pub plan: Option<String>,
    #[serde(default)]
    pub cwd: Option<String>,
    #[serde(default)]
    pub run: Vec<String>,
    #[serde(default)]
    pub accept_exit: Option<i32>,
    #[serde(default)]
    pub accept_json: BTreeMap<String, serde_json::Value>,
    #[serde(default)]
    pub lean: Option<String>,
    #[serde(default)]
    pub xfail: Option<String>,
    #[serde(default)]
    pub blocked_on: Option<String>,
    #[serde(default)]
    pub timeout: Option<u64>,
}

pub const LABELS: &[&str] = &["semantic-negative", "unsupported", "positive", "pending"];

/// What running a case showed.
#[derive(Debug, Clone, PartialEq)]
pub enum Outcome {
    Accepted,
    Rejected(String),
    TimedOut,
    /// The case could not run (missing tool, bad manifest): always a failure.
    Error(String),
}

/// The verdict of the harness on one case: `Ok(note)` or `Err(failure)`.
pub fn judge(case: &Case, outcome: &Outcome) -> Result<String, String> {
    use Outcome::*;
    match (case.label.as_str(), outcome, &case.xfail) {
        (_, Error(e), _) => Err(format!("could not run: {e}")),
        ("semantic-negative", Accepted, Some(why)) => Ok(format!("XFAIL accepted ({why})")),
        ("semantic-negative", Accepted, None) => {
            Err("ACCEPTED: a semantic negative must always be rejected".into())
        }
        ("semantic-negative", _, Some(why)) => Err(format!(
            "rejected now: remove `xfail` ({why}) so the case guards the fix"
        )),
        ("semantic-negative", Rejected(w), None) => Ok(format!("rejected{w}")),
        ("semantic-negative", TimedOut, None) => Ok("rejected (timeout)".into()),
        ("unsupported", Accepted, _) => {
            Ok("NOW ACCEPTED: progress; check it is sound and relabel the case (positive)".into())
        }
        ("unsupported", Rejected(w), _) => Ok(format!("rejected{w}")),
        ("unsupported", TimedOut, _) => Ok("rejected (timeout)".into()),
        ("positive", Accepted, _) => Ok("accepted".into()),
        ("positive", Rejected(w), _) => Err(format!(
            "positive control rejected{w}: the family's negatives prove nothing"
        )),
        ("positive", TimedOut, _) => Err("positive control timed out".into()),
        (l, _, _) => Err(format!("label {l:?} is not runnable")),
    }
}

/// Manifest errors that do not need running anything.
pub fn lint(m: &Manifest) -> Vec<String> {
    let mut errs = Vec::new();
    let mut seen = std::collections::BTreeSet::new();
    for c in &m.cases {
        let e = |s: &str| format!("{}: {s}", c.id);
        if !seen.insert(&c.id) {
            errs.push(e("duplicate id"));
        }
        if !LABELS.contains(&c.label.as_str()) {
            errs.push(e(&format!("unknown label {:?}", c.label)));
        }
        let forms = usize::from(!c.run.is_empty()) + usize::from(c.lean.is_some());
        match (c.label.as_str(), forms) {
            ("pending", 0) if c.blocked_on.is_some() => {}
            ("pending", _) => errs.push(e("pending needs blocked_on and no run/lean")),
            (_, 1) => {}
            _ => errs.push(e("needs exactly one of run, lean")),
        }
        if c.xfail.is_some() && c.label != "semantic-negative" {
            errs.push(e("xfail only on a semantic negative"));
        }
        if c.lean.is_some() && c.label == "positive" {
            errs.push(e(
                "a Lean module states rejections; a positive control is a command",
            ));
        }
    }
    errs
}

fn last_json(stdout: &str) -> Option<serde_json::Value> {
    stdout
        .lines()
        .rev()
        .filter(|l| l.trim_start().starts_with('{'))
        .find_map(|l| serde_json::from_str(l).ok())
}

/// Acceptance from an exit code and the output.
pub fn accepted(case: &Case, code: Option<i32>, stdout: &str) -> Outcome {
    let want = case.accept_exit.unwrap_or(0);
    if code != Some(want) {
        let why = last_json(stdout)
            .and_then(|j| {
                ["status", "verdict", "error"]
                    .iter()
                    .find_map(|k| j.get(*k).map(|v| format!("{k} {v}")))
            })
            .unwrap_or_default();
        return Outcome::Rejected(format!(
            " (exit {}{}{why})",
            code.map_or("signal".into(), |c| c.to_string()),
            if why.is_empty() { "" } else { ", " }
        ));
    }
    if case.accept_json.is_empty() {
        return Outcome::Accepted;
    }
    let Some(j) = last_json(stdout) else {
        return Outcome::Rejected(" (no JSON output)".into());
    };
    for (k, v) in &case.accept_json {
        if j.get(k) != Some(v) {
            return Outcome::Rejected(format!(
                " ({k} = {})",
                j.get(k).map_or("absent".into(), |x| x.to_string())
            ));
        }
    }
    Outcome::Accepted
}

pub struct Env {
    pub root: PathBuf,
    pub bin: PathBuf,
    pub lean: bool,
    pub default_timeout: u64,
}

fn run_command(env: &Env, case: &Case) -> Outcome {
    let args: Vec<String> = case
        .run
        .iter()
        .map(|a| a.replace("{bin}", &env.bin.to_string_lossy()))
        .collect();
    let cwd = env.root.join(case.cwd.as_deref().unwrap_or("."));
    let out_path =
        std::env::temp_dir().join(format!("nc-neg-{}-{}.out", std::process::id(), case.id));
    let Ok(out_file) = std::fs::File::create(&out_path) else {
        return Outcome::Error(format!("cannot create {}", out_path.display()));
    };
    let child = Command::new(&args[0])
        .args(&args[1..])
        .current_dir(&cwd)
        .stdin(Stdio::null())
        .stdout(out_file)
        .stderr(Stdio::null())
        .spawn();
    let mut child = match child {
        Ok(c) => c,
        Err(e) => return Outcome::Error(format!("{}: {e}", args[0])),
    };
    let limit = Duration::from_secs(case.timeout.unwrap_or(env.default_timeout));
    let start = Instant::now();
    let status = loop {
        match child.try_wait() {
            Ok(Some(s)) => break Some(s),
            Ok(None) if start.elapsed() > limit => {
                let _ = child.kill();
                let _ = child.wait();
                break None;
            }
            Ok(None) => std::thread::sleep(Duration::from_millis(50)),
            Err(e) => return Outcome::Error(e.to_string()),
        }
    };
    let stdout = std::fs::read_to_string(&out_path).unwrap_or_default();
    let _ = std::fs::remove_file(&out_path);
    match status {
        None => Outcome::TimedOut,
        Some(s) => accepted(case, s.code(), &stdout),
    }
}

fn run_lean(env: &Env, module: &str) -> Outcome {
    let rel = format!("lean/{}.lean", module.replace('.', "/"));
    if !env.root.join(&rel).is_file() {
        return Outcome::Error(format!("{rel} does not exist"));
    }
    if !(module.starts_with("RelTests.") || module.starts_with("TypedTests.")) {
        return Outcome::Error(format!(
            "{module} is not in a default Lake target (RelTests, TypedTests): CI would not build it"
        ));
    }
    if !env.lean {
        return Outcome::Rejected(" (kernel examples; built by `lake build`)".into());
    }
    let lake = std::env::var("NOCOMPILER_LAKE").unwrap_or_else(|_| "lake".into());
    match Command::new(&lake)
        .current_dir(env.root.join("lean"))
        .args(["build", module])
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .status()
    {
        Ok(s) if s.success() => Outcome::Rejected(" (kernel examples build)".into()),
        Ok(s) => Outcome::Error(format!("lake build {module} failed ({s})")),
        Err(e) => Outcome::Error(format!("{lake}: {e}")),
    }
}

pub fn run_case(env: &Env, case: &Case) -> Outcome {
    match &case.lean {
        Some(m) => run_lean(env, m),
        None => run_command(env, case),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn case(label: &str, extra: &str) -> Case {
        let m: Manifest = toml::from_str(&format!(
            "[[case]]\nid = \"c\"\nlabel = \"{label}\"\nwhat = \"w\"\nrun = [\"x\"]\n{extra}"
        ))
        .unwrap();
        m.cases.into_iter().next().unwrap()
    }

    #[test]
    fn semantic_negative_accepted_fails() {
        let c = case("semantic-negative", "");
        assert!(judge(&c, &Outcome::Accepted).is_err());
        assert!(judge(&c, &Outcome::Rejected(String::new())).is_ok());
        assert!(judge(&c, &Outcome::TimedOut).is_ok());
        assert!(judge(&c, &Outcome::Error("e".into())).is_err());
    }

    #[test]
    fn xfail_reports_then_demands_removal() {
        let c = case("semantic-negative", "xfail = \"fix in flight\"");
        assert!(judge(&c, &Outcome::Accepted).unwrap().starts_with("XFAIL"));
        assert!(judge(&c, &Outcome::Rejected(String::new())).is_err());
    }

    #[test]
    fn unsupported_acceptance_is_progress() {
        let c = case("unsupported", "");
        assert!(
            judge(&c, &Outcome::Accepted)
                .unwrap()
                .contains("NOW ACCEPTED")
        );
    }

    #[test]
    fn positive_control_must_accept() {
        let c = case("positive", "");
        assert!(judge(&c, &Outcome::Rejected(String::new())).is_err());
        assert!(judge(&c, &Outcome::TimedOut).is_err());
    }

    #[test]
    fn acceptance_by_exit_and_json() {
        let c = case(
            "positive",
            "accept_json = { verdict = \"accept\", typed = true }",
        );
        let ok = "noise\n{\"verdict\":\"accept\",\"typed\":true}\n";
        assert_eq!(accepted(&c, Some(0), ok), Outcome::Accepted);
        let eq_only = "{\"verdict\":\"accept\",\"typed\":false}";
        assert!(matches!(
            accepted(&c, Some(0), eq_only),
            Outcome::Rejected(_)
        ));
        assert!(matches!(accepted(&c, Some(1), ok), Outcome::Rejected(_)));
        let c = case("unsupported", "accept_exit = 3");
        assert_eq!(accepted(&c, Some(3), ""), Outcome::Accepted);
    }

    #[test]
    fn lint_catches_bad_cases() {
        let m: Manifest = toml::from_str(
            "[[case]]\nid = \"a\"\nlabel = \"maybe\"\nwhat = \"w\"\nrun = [\"x\"]\n\
             [[case]]\nid = \"a\"\nlabel = \"pending\"\nwhat = \"w\"\n\
             [[case]]\nid = \"b\"\nlabel = \"positive\"\nwhat = \"w\"\nrun = [\"x\"]\nxfail = \"y\"\n",
        )
        .unwrap();
        let errs = lint(&m);
        assert!(errs.iter().any(|e| e.contains("unknown label")), "{errs:?}");
        assert!(errs.iter().any(|e| e.contains("duplicate")), "{errs:?}");
        assert!(errs.iter().any(|e| e.contains("blocked_on")), "{errs:?}");
        assert!(errs.iter().any(|e| e.contains("xfail only")), "{errs:?}");
    }
}
