//! `--prove`: compile the generated Lean module for the linked image
//! with the repository's Lean checker, and read the axioms its theorem depends on. The ledger
//! records `proved` only when this succeeds with the standard axioms (ledger.rs `Proof`).

use crate::lean_runtime::{self, Limits, Mode, Run};
use std::path::{Path, PathBuf};

/// The Lean project to check proofs with when no `--lean-dir` names one. First match wins:
///
/// 1. `NOCOMPILER_LEAN_DIR`;
/// 2. `NOCOMPILER_ROOT/lean` (the repository root, the older way to say it);
/// 3. `lean/` in the source tree this binary was built from, when it is there (a checkout);
/// 4. the bundle `install.sh` unpacks, `$NOCOMPILER_HOME/<version>/lean`, where
///    `NOCOMPILER_HOME` defaults to `$XDG_DATA_HOME/nocompiler`, else
///    `~/.local/share/nocompiler`.
///
/// When none exists the answer is the source-tree path, so the error names a place to look.
pub fn default_lean_dir() -> PathBuf {
    resolve_lean_dir(
        |k| {
            std::env::var_os(k)
                .filter(|v| !v.is_empty())
                .map(PathBuf::from)
        },
        &Path::new(env!("CARGO_MANIFEST_DIR")).join("../../lean"),
        env!("CARGO_PKG_VERSION"),
    )
}

/// `default_lean_dir` with the environment, the source tree and the version passed in.
fn resolve_lean_dir(
    env: impl Fn(&str) -> Option<PathBuf>,
    source: &Path,
    version: &str,
) -> PathBuf {
    let has_project = |d: &Path| d.join("lakefile.toml").is_file();
    if let Some(d) = env("NOCOMPILER_LEAN_DIR") {
        return d;
    }
    if let Some(r) = env("NOCOMPILER_ROOT") {
        return r.join("lean");
    }
    if has_project(source) {
        return source.to_path_buf();
    }
    // `NOCOMPILER_HOME`, else `$XDG_DATA_HOME/nocompiler`, else `~/.local/share/nocompiler`:
    // the same rule as install.sh.
    let home = env("NOCOMPILER_HOME")
        .or_else(|| env("XDG_DATA_HOME").map(|x| x.join("nocompiler")))
        .or_else(|| {
            env("HOME")
                .or_else(|| env("USERPROFILE"))
                .map(|h| h.join(".local/share/nocompiler"))
        });
    if let Some(installed) = home.map(|h| h.join(version).join("lean")) {
        if has_project(&installed) {
            return installed;
        }
    }
    source.to_path_buf()
}

/// The axioms a proof in the Lean core may use (docs/isa/trust.md); anything else (`sorryAx`,
/// a user axiom, `Lean.ofReduceBool` from `native_decide`) means not proved.
pub const STANDARD_AXIOMS: [&str; 3] = ["propext", "Classical.choice", "Quot.sound"];

const AXIOM_REPORT: &str = "NOCOMPILER_AXIOMS ";

/// Ask Lean for the transitive axioms of a fully qualified theorem.
pub fn axiom_command(theorem: &str) -> String {
    format!(
        r#"
run_cmd do
  let name := `{theorem}
  let .thmInfo _ ← Lean.getConstInfo name
    | throwError "expected a theorem: {{name}}"
  let axioms ← Lean.collectAxioms name
  let report := Lean.Json.mkObj [("theorem", Lean.toJson name.toString),
    ("axioms", Lean.toJson (axioms.map Lean.Name.toString))]
  IO.println ("{AXIOM_REPORT}" ++ report.compress)
"#
    )
}

/// Read exactly one report for the requested theorem.
pub fn reported_axioms(text: &str, theorem: &str) -> Option<Vec<String>> {
    let mut reports = text
        .lines()
        .filter_map(|line| line.strip_prefix(AXIOM_REPORT));
    let report = reports.next()?;
    if reports.next().is_some() {
        return None;
    }
    parse_axiom_report(report, theorem)
}

fn parse_axiom_report(report: &str, theorem: &str) -> Option<Vec<String>> {
    let record: serde_json::Value = serde_json::from_str(report).ok()?;
    if record["theorem"].as_str()? != theorem {
        return None;
    }
    serde_json::from_value(record["axioms"].clone()).ok()
}

#[derive(Clone, Copy)]
pub enum AxiomPolicy<'a> {
    Kernel,
    Native(&'a [&'a str]),
}

impl AxiomPolicy<'_> {
    pub fn unexpected(self, axioms: &[String]) -> Vec<String> {
        axioms
            .iter()
            .filter(|name| {
                let name = name.as_str();
                if STANDARD_AXIOMS.contains(&name) {
                    return false;
                }
                let Self::Native(kinds) = self else {
                    return true;
                };
                !matches!(name, "Lean.ofReduceBool" | "Lean.trustCompiler")
                    && !kinds.iter().any(|kind| native_axiom(name, kind))
            })
            .cloned()
            .collect()
    }

    pub fn accepts(self, axioms: &[String]) -> bool {
        self.unexpected(axioms).is_empty()
    }
}

fn native_axiom(name: &str, kind: &str) -> bool {
    name.split_once(&format!("._native.{kind}.ax_"))
        .is_some_and(|(prefix, suffix)| {
            !prefix.is_empty()
                && prefix
                    .chars()
                    .all(|c| c.is_alphanumeric() || "_.'".contains(c))
                && suffix.split_once('_').is_some_and(|(n, m)| {
                    [n, m]
                        .iter()
                        .all(|s| !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit()))
                })
        })
}

/// The exact theorem and the evidence policy for a proof claim.
pub struct Evidence<'a> {
    pub theorem: &'a str,
    pub policy: AxiomPolicy<'a>,
}

impl Evidence<'_> {
    pub fn module(&self, body: &str) -> String {
        format!("import Lean\n{body}\n{}", axiom_command(self.theorem))
    }

    pub fn report(&self, run: &Run) -> Option<Vec<String>> {
        reported_axioms(run.stdout(), self.theorem)
    }

    pub fn accepts(&self, run: &Run, report: Option<&[String]>) -> bool {
        run.success() && report.is_some_and(|axioms| self.policy.accepts(axioms))
    }
}

/// Check a generated module in kernel mode and return the named theorem's audited axioms.
pub fn run_lean(lean_dir: &Path, module_text: &str, theorem: &str) -> Result<Vec<String>, String> {
    let evidence = Evidence {
        theorem,
        policy: AxiomPolicy::Kernel,
    };
    let job = run_module(lean_dir, &evidence.module(module_text))?;
    let axioms = evidence
        .report(&job)
        .ok_or_else(|| format!("no valid axiom report for {theorem}"))?;
    if !evidence.policy.accepts(&axioms) {
        return Err(format!("nonstandard axioms {}", axioms.join(", ")));
    }
    Ok(axioms)
}

fn run_module(lean_dir: &Path, source: &str) -> Result<Run, String> {
    let temp = lean_runtime::workspace("nocompiler-proof-", None)
        .map_err(|e| format!("Lean workspace: {e}"))?;
    let file = temp.path().join("Proof.lean");
    std::fs::write(&file, source).map_err(|e| format!("{}: {e}", file.display()))?;
    let job = lean_runtime::run(lean_dir, &file, Mode::Env, Limits::default());
    if !job.success() {
        let diagnostic = job.diagnostic();
        return Err(if diagnostic.is_empty() {
            format!("lean failed (exit {})", job.rc)
        } else {
            diagnostic.to_owned()
        });
    }
    Ok(job)
}

/// The certificate path (docs/typed/checkers.md "Certificates"): the exported module's record and
/// `def code` (cut before its search-mode theorems) go through compiled Lean evaluation.
/// This records the search's certificates and writes the
/// program's theorem D with one kernel theorem per point (`prog_meets`, in the root namespace).
/// Returns that module's text. The certificates are hints: the kernel re-checks every one.
pub fn certify(lean_dir: &Path, module_text: &str, module: &str) -> Result<String, String> {
    crate::certgen::generate(lean_dir, &rv64_cert_input(module_text, module)?)
}

struct PartialLeaf {
    theorem: String,
    expected_type: String,
    body: String,
}

impl PartialLeaf {
    fn new(module: &str, id: &str, certs: bool, body: String) -> Self {
        let prefix = if certs {
            String::new()
        } else {
            format!("{module}.")
        };
        let record = format!("{module}.fn_{id}");
        Self {
            theorem: format!("{prefix}meets_{id}"),
            expected_type: format!(
                "(T : NoCompiler.Typed.TokEnv) → NoCompiler.Typed.MeetsP {module}.code \
                 [({record}.entry, 4 * {record}.size)] {record}.entry T {module}.sig_{id}"
            ),
            body,
        }
    }

    fn audit_command(&self) -> String {
        let Self {
            theorem,
            expected_type,
            ..
        } = self;
        format!(
            r#"
run_cmd Lean.Elab.Command.liftTermElabM do
  let name := `{theorem}
  let info ← Lean.getConstInfo name
  let expected ← Lean.Elab.Term.elabTerm (← `({expected_type})) none
  unless ← Lean.Meta.isDefEq info.type expected do
    throwError "unexpected type for {{name}}"
{}"#,
            axiom_command(theorem)
        )
    }
}

pub(crate) struct AuditedLeaf {
    pub path: String,
    pub theorem: String,
    pub axioms: Vec<String>,
}

type AxiomAudit = Result<Vec<String>, String>;

pub(crate) struct PartialProofModule {
    shared: String,
    end: String,
    leaves: Vec<(String, PartialLeaf)>,
    pub text: String,
}

impl PartialProofModule {
    pub(crate) fn prepare(
        lean_dir: &Path,
        text: String,
        module: &str,
        ids: impl IntoIterator<Item = String>,
        certs: bool,
    ) -> Result<Self, String> {
        use crate::export::{write_partial_leaf, write_search_check};
        let (shared, end, leaves, text) = if certs {
            let input = rv64_cert_input(&text, module)?;
            let crate::certgen::Rv64Certificates { shared, checks } =
                crate::certgen::generate_rv64(lean_dir, &input)?;
            let mut text = shared.clone();
            let leaves = checks
                .into_iter()
                .map(|(id, mut body)| {
                    write_partial_leaf(&mut body, &id, &format!("fnc_{id}"));
                    text.push_str(&body);
                    let leaf = PartialLeaf::new(module, &id, certs, body);
                    (id, leaf)
                })
                .collect();
            (shared, String::new(), leaves, text)
        } else {
            let shared = rv64_shared(&text)?.to_owned();
            let leaves = ids
                .into_iter()
                .map(|id| {
                    let mut body = String::new();
                    write_search_check(&mut body, &id);
                    write_partial_leaf(&mut body, &id, &format!("fn_{id}"));
                    let leaf = PartialLeaf::new(module, &id, certs, body);
                    (id, leaf)
                })
                .collect();
            (shared, format!("end {module}\n"), leaves, text)
        };
        Ok(Self {
            shared,
            end,
            leaves,
            text,
        })
    }

    pub(crate) fn audit(
        &self,
        lean_dir: &Path,
        path: &str,
    ) -> std::collections::BTreeMap<String, Result<AuditedLeaf, String>> {
        let leaves: Vec<_> = self.leaves.iter().map(|(_, leaf)| leaf).collect();
        // A failed process's reports are discarded. The independent jobs contain only the
        // shared definitions and the requested leaf's proof, including its certificates.
        let batch = audit_partial_job(lean_dir, &self.text, &leaves);
        self.leaves
            .iter()
            .enumerate()
            .map(|(index, (id, leaf))| {
                let result = match &batch {
                    Ok(results) => results[index].clone().map(|ax| (path.to_owned(), ax)),
                    Err(error) if leaves.len() == 1 => Err(error.clone()),
                    Err(_) => {
                        let body = format!("{}{}{}", self.shared, leaf.body, self.end);
                        audit_partial_job(lean_dir, &body, &[leaf]).and_then(|mut results| {
                            let axioms = results.remove(0)?;
                            let standalone = format!("{path}.leaf-{index}.lean");
                            std::fs::write(&standalone, body)
                                .map_err(|e| format!("{standalone}: {e}"))?;
                            Ok((standalone, axioms))
                        })
                    }
                };
                let theorem = &leaf.theorem;
                (
                    id.clone(),
                    result
                        .map(|(path, axioms)| AuditedLeaf {
                            path,
                            theorem: theorem.clone(),
                            axioms,
                        })
                        .map_err(|e| format!("{theorem}: {e}")),
                )
            })
            .collect()
    }
}

fn audit_partial_job(
    lean_dir: &Path,
    body: &str,
    leaves: &[&PartialLeaf],
) -> Result<Vec<AxiomAudit>, String> {
    let mut source = format!("import Lean\n{body}\n");
    for leaf in leaves {
        source.push_str(&leaf.audit_command());
    }
    let job = run_module(lean_dir, &source)?;
    let reports: Vec<_> = job
        .stdout()
        .lines()
        .filter_map(|line| line.strip_prefix(AXIOM_REPORT))
        .collect();
    if reports.len() != leaves.len() {
        return Err("incomplete partial theorem audit".into());
    }
    reports
        .into_iter()
        .zip(leaves)
        .map(|(report, leaf)| {
            let axioms = parse_axiom_report(report, &leaf.theorem)
                .ok_or_else(|| format!("no valid axiom report for {}", leaf.theorem))?;
            Ok(if standard(&axioms) {
                Ok(axioms)
            } else {
                Err(format!("nonstandard axioms {}", axioms.join(", ")))
            })
        })
        .collect()
}

fn rv64_shared(module_text: &str) -> Result<&str, String> {
    module_text
        .split_once(crate::export::SEARCH_CHECK_START)
        .map(|(shared, _)| shared)
        .ok_or_else(|| {
            "no per-function theorems in the module (needs --image and the linked code)".into()
        })
}

fn rv64_cert_input(module_text: &str, module: &str) -> Result<String, String> {
    let shared = rv64_shared(module_text)?;
    Ok(format!(
        "{shared}end {module}\n\nopen {module}\nopen NoCompiler NoCompiler.Typed\n"
    ))
}

/// `certify` for an AArch64 record (`a64::export::to_lean` without theorems): the module
/// closed and reopened at the root, then `certgen::generate_a64`.
pub fn certify_a64(lean_dir: &Path, module_text: &str, module: &str) -> Result<String, String> {
    let end = format!("end {module}");
    let body = module_text
        .rfind(&end)
        .map(|i| &module_text[..i])
        .ok_or("no end of the record's namespace")?;
    let input = format!(
        "{body}{end}\n\nopen {module}\nopen NoCompiler NoCompiler.A64\nopen NoCompiler.Typed (Sig TokEnv CertMode Constr rangeAll_succ rangeAll_zero)\n"
    );
    crate::certgen::generate_a64(lean_dir, &input)
}

/// Generate a Lean module with logged certificates and per-point kernel theorems.
pub fn certgen_text(lean_dir: &Path, input: &str) -> Result<String, String> {
    crate::certgen::generate(lean_dir, input)
}

/// Only the standard axioms.
pub fn standard(axioms: &[String]) -> bool {
    AxiomPolicy::Kernel.accepts(axioms)
}

#[cfg(test)]
mod lean_dir_tests {
    use super::resolve_lean_dir;
    use std::collections::HashMap;
    use std::path::{Path, PathBuf};

    fn project(d: &Path) -> PathBuf {
        std::fs::create_dir_all(d).unwrap();
        std::fs::write(d.join("lakefile.toml"), "").unwrap();
        d.to_path_buf()
    }

    #[test]
    fn the_lookup_order() {
        let t = tempfile::tempdir().unwrap();
        let none = t.path().join("no-source/lean");
        let source = project(&t.path().join("src/lean"));
        let data = t.path().join("data");
        let installed = project(&data.join("nocompiler/0.1.0/lean"));
        let resolve = |vars: &[(&str, &Path)], source: &Path| {
            let m: HashMap<String, PathBuf> = vars
                .iter()
                .map(|(k, v)| (k.to_string(), v.to_path_buf()))
                .collect();
            resolve_lean_dir(|k| m.get(k).cloned(), source, "0.1.0")
        };
        let x = Path::new("/x");
        // the variables win, in their order
        assert_eq!(
            resolve(
                &[("NOCOMPILER_LEAN_DIR", x), ("NOCOMPILER_ROOT", t.path())],
                &source
            ),
            x
        );
        assert_eq!(resolve(&[("NOCOMPILER_ROOT", x)], &source), x.join("lean"));
        // a checkout beats an installed bundle
        assert_eq!(resolve(&[("XDG_DATA_HOME", &data)], &source), source);
        // with no checkout: the bundle, by each name for its home
        assert_eq!(resolve(&[("XDG_DATA_HOME", &data)], &none), installed);
        assert_eq!(
            resolve(&[("NOCOMPILER_HOME", &data.join("nocompiler"))], &none),
            installed
        );
        let home = t.path().join("home");
        let in_home = project(&home.join(".local/share/nocompiler/0.1.0/lean"));
        assert_eq!(resolve(&[("HOME", &home)], &none), in_home);
        // another version's bundle is not this binary's
        assert_eq!(
            resolve_lean_dir(
                |k| (k == "XDG_DATA_HOME").then(|| data.clone()),
                &none,
                "0.2.0"
            ),
            none
        );
        // nothing anywhere: the source path, so the error names it
        assert_eq!(resolve(&[], &none), none);
    }
}

#[cfg(test)]
mod partial_audit_tests {
    use super::*;

    #[test]
    fn partial_leaf_audit_rejects_wrong_types_and_sorry() {
        let lean = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../lean");
        if !lean
            .join(".lake/build/lib/lean/NoCompiler/Typed/Sound/Prog.olean")
            .is_file()
        {
            assert!(
                std::env::var_os("NOCOMPILER_REQUIRE_SAFETY_ORACLES").is_none(),
                "missing built RV64 Lean checker in {}",
                lean.display()
            );
            eprintln!("SKIPPED: needs the built RV64 Lean checker");
            return;
        }
        let shared = r#"
import NoCompiler.Typed.Sound.Prog
open NoCompiler NoCompiler.Typed
namespace Audit
def code : Code := ⟨0x1000#64, #[0x00008067#32]⟩
def otherCode : Code := ⟨0x1000#64, #[0x0000006f#32]⟩
def sig_leaf : Sig := { params := [], inRegs := [], stack := 0, isPartial := true }
def otherSig : Sig := { sig_leaf with stack := 16 }
def fn_leaf : Fn := {
  sig := sig_leaf, entry := 0x1000, size := 1, regVar := [], types := [], fresh := 0
}
"#;
        let leaf = PartialLeaf::new("Audit", "leaf", false, String::new());
        let audit = |declaration: &str| {
            audit_partial_job(
                &lean,
                &format!("{shared}\n{declaration}\nend Audit"),
                &[&leaf],
            )
        };
        let wrong_type = |declaration: &str| {
            let error = audit(declaration).unwrap_err();
            assert!(
                error.contains("unexpected type for Audit.meets_leaf"),
                "{error}"
            );
        };
        wrong_type("theorem meets_leaf : True := True.intro");
        for (expected, wrong) in [
            ("Audit.code", "Audit.otherCode"),
            ("4 * Audit.fn_leaf.size", "8"),
            ("] Audit.fn_leaf.entry", "] 0x1004"),
            ("Audit.sig_leaf", "Audit.otherSig"),
            ("Typed.MeetsP", "Typed.Meets"),
        ] {
            let statement = leaf.expected_type.replace(expected, wrong);
            assert_ne!(statement, leaf.expected_type);
            wrong_type(&format!("theorem meets_leaf : {statement} := by sorry"));
        }
        let results = audit(&format!(
            "theorem meets_leaf : {} := by sorry",
            leaf.expected_type
        ))
        .unwrap();
        let error = results[0].as_ref().unwrap_err();
        assert!(
            error.starts_with("nonstandard axioms ") && error.contains("sorryAx"),
            "{error}"
        );
    }
}
