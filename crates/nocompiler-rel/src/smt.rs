//! The SMT back end of the checker: one SMT-LIB script in, `sat` / `unsat` / `unknown` out.
//!
//! By default z3 and Bitwuzla race on each query and the first definite answer (`sat` or
//! `unsat`) wins; an `unknown`, a crash or a missing solver just leaves the other one to answer.
//! The solvers are found once per process:
//! * z3: `REL_Z3_BIN`, else `z3` on PATH;
//! * Bitwuzla: `REL_BITWUZLA` (a Bitwuzla binary), else `bitwuzla` on PATH.
//!
//! Without Bitwuzla, z3 alone answers.
//!
//! `REL_Z3` overrides all of this: that one command is run as `CMD -in -smt2 -T:SECONDS`, as
//! before (e.g. an external portfolio). Every solver is untrusted: a wrong answer can only make the
//! checker accept a pair whose Lean proof then fails, or reject a pair.

use std::io::{Read, Write};
use std::process::{Child, Command, Stdio};
use std::sync::OnceLock;
use std::time::{Duration, Instant};

#[derive(Clone, Debug)]
enum Solver {
    /// `CMD -in -smt2 -T:S` (z3, or a z3-style front end)
    Z3Style(String),
    /// the Bitwuzla binary: `bitwuzla --time-limit-per=MS` with the script on stdin
    Bitwuzla(String),
}

fn on_path(name: &str) -> Option<String> {
    let path = std::env::var_os("PATH")?;
    std::env::split_paths(&path)
        .map(|d| d.join(name))
        .find(|p| p.is_file())
        .map(|p| p.to_string_lossy().into_owned())
}

/// The solvers to race (see the module comment).
fn solvers() -> &'static [Solver] {
    static S: OnceLock<Vec<Solver>> = OnceLock::new();
    S.get_or_init(|| {
        if let Ok(cmd) = std::env::var("REL_Z3") {
            return vec![Solver::Z3Style(cmd)];
        }
        let mut v = Vec::new();
        if let Some(z3) = std::env::var("REL_Z3_BIN").ok().or_else(|| on_path("z3")) {
            v.push(Solver::Z3Style(z3));
        }
        if let Some(b) = std::env::var("REL_BITWUZLA")
            .ok()
            .or_else(|| on_path("bitwuzla"))
        {
            v.push(Solver::Bitwuzla(b));
        }
        if v.is_empty() {
            // nothing found: let the spawn fail (answer `unknown`) as a plain `z3` would
            v.push(Solver::Z3Style("z3".into()));
        }
        v
    })
}

/// The solvers in use, for reports: e.g. `z3+bitwuzla`.
pub fn describe() -> String {
    solvers()
        .iter()
        .map(|s| match s {
            Solver::Z3Style(c) => std::path::Path::new(c)
                .file_name()
                .map(|f| f.to_string_lossy().into_owned())
                .unwrap_or_else(|| c.clone()),
            Solver::Bitwuzla(_) => "bitwuzla".into(),
        })
        .collect::<Vec<_>>()
        .join("+")
}

fn spawn(s: &Solver, secs: u32, script: &str) -> Option<Child> {
    let mut cmd = match s {
        Solver::Z3Style(c) => {
            let mut k = Command::new(c);
            k.args(["-in", "-smt2", &format!("-T:{secs}")]);
            k
        }
        Solver::Bitwuzla(b) => {
            let mut k = Command::new(b);
            k.arg(format!("--time-limit-per={}", u64::from(secs) * 1000));
            k
        }
    };
    let mut child = cmd
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::null())
        .spawn()
        .ok()?;
    // a solver that dies early closes its stdin: ignore the write error, it answers nothing
    let _ = child.stdin.take()?.write_all(script.as_bytes());
    Some(child)
}

/// Answer one script: `"sat"`, `"unsat"` or `"unknown"` (also for errors and timeouts).
pub fn solve(script: &str, secs: u32) -> String {
    let mut live: Vec<Child> = solvers()
        .iter()
        .filter_map(|s| spawn(s, secs, script))
        .collect();
    let deadline = Instant::now() + Duration::from_secs(u64::from(secs) + 2);
    while !live.is_empty() && Instant::now() < deadline {
        let mut i = 0;
        while i < live.len() {
            match live[i].try_wait() {
                Ok(None) => i += 1,
                _ => {
                    let mut c = live.swap_remove(i);
                    let mut out = String::new();
                    if let Some(mut o) = c.stdout.take() {
                        let _ = o.read_to_string(&mut out);
                    }
                    // reap it (a no-op when try_wait already did)
                    let _ = c.wait();
                    let out = out.trim();
                    // z3 may print more than one line (e.g. a warning); the answer is the last
                    let last = out.lines().last().unwrap_or("").trim();
                    if last == "sat" || last == "unsat" {
                        live.iter_mut().for_each(|c| {
                            let _ = c.kill();
                            let _ = c.wait();
                        });
                        return last.to_string();
                    }
                }
            }
        }
        if !live.is_empty() {
            std::thread::sleep(Duration::from_millis(2));
        }
    }
    for mut c in live {
        let _ = c.kill();
        let _ = c.wait();
    }
    "unknown".to_string()
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Whatever solvers are installed: a trivially unsat and a trivially sat question.
    #[test]
    fn answers() {
        if solvers()
            .iter()
            .all(|s| matches!(s, Solver::Z3Style(c) if c == "z3"))
            && on_path("z3").is_none()
        {
            return; // no solver here
        }
        let q = "(set-logic QF_BV)\n(declare-fun x () (_ BitVec 64))\n";
        assert_eq!(
            solve(
                &format!(
                    "{q}(assert (distinct (bvadd x x) (bvshl x #x0000000000000001)))\n(check-sat)\n"
                ),
                8
            ),
            "unsat"
        );
        assert_eq!(
            solve(
                &format!("{q}(assert (= x #x0000000000000003))\n(check-sat)\n"),
                8
            ),
            "sat"
        );
    }
}
