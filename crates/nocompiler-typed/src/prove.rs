//! `--prove`: compile the generated Lean module (the program's theorem D on the linked image)
//! with the repository's Lean checker, and read the axioms its theorem depends on. The ledger
//! records `proved` only when this succeeds with the standard axioms (ledger.rs `Proof`).

use std::path::{Path, PathBuf};
use std::process::Command;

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

/// Run `lake env lean` in `lean_dir` on `module_text` followed by `#print axioms theorem`;
/// the theorem's axioms, or why it failed.
pub fn run_lean(lean_dir: &Path, module_text: &str, theorem: &str) -> Result<Vec<String>, String> {
    let file = std::env::temp_dir().join(format!("nocompiler-prove-{}.lean", std::process::id()));
    std::fs::write(&file, format!("{module_text}\n#print axioms {theorem}\n"))
        .map_err(|e| format!("{}: {e}", file.display()))?;
    let out = Command::new("lake")
        .args(["env", "lean"])
        .arg(&file)
        .current_dir(lean_dir)
        .output()
        .map_err(|e| format!("lake: {e}"))?;
    let _ = std::fs::remove_file(&file);
    let text = String::from_utf8_lossy(&out.stdout).into_owned();
    if !out.status.success() || text.lines().any(|l| l.contains(": error")) {
        let first = text
            .lines()
            .chain(String::from_utf8_lossy(&out.stderr).lines())
            .find(|l| l.contains("error"))
            .unwrap_or("lean failed")
            .to_string();
        return Err(first);
    }
    // the named theorem's line: a module may print the axioms of other theorems too
    let mine: String = text
        .lines()
        .filter(|l| l.contains(&format!("'{theorem}'")))
        .collect::<Vec<_>>()
        .join("\n");
    parse_axioms(&mine).ok_or_else(|| format!("no `#print axioms {theorem}` output"))
}

/// The certificate path (docs/typed/export.md "Certificates"): the exported module's record and
/// `def code` (cut before its search-mode theorems) go through compiled Lean evaluation.
/// This records the search's certificates and writes the
/// program's theorem D with one kernel theorem per point (`prog_meets`, in the root namespace).
/// Returns that module's text. The certificates are hints: the kernel re-checks every one.
pub fn certify(lean_dir: &Path, module_text: &str, module: &str) -> Result<String, String> {
    let cut = module_text
        .find("set_option maxRecDepth 100000 in\ntheorem chk_")
        .ok_or("no per-function theorems in the module (needs --image and the linked code)")?;
    let input = format!(
        "{}end {module}\n\nopen {module}\nopen NoCompiler NoCompiler.Typed\n",
        &module_text[..cut]
    );
    certgen_text(lean_dir, &input)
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

/// The axiom list of `#print axioms` output.
pub fn parse_axioms(text: &str) -> Option<Vec<String>> {
    for line in text.lines() {
        if line.contains("does not depend on any axioms") {
            return Some(vec![]);
        }
        if let Some(i) = line.find("depends on axioms: [") {
            let rest = &line[i + "depends on axioms: [".len()..];
            let inner = rest.split(']').next()?;
            return Some(
                inner
                    .split(',')
                    .map(|a| a.trim().to_string())
                    .filter(|a| !a.is_empty())
                    .collect(),
            );
        }
    }
    None
}

/// Only the standard axioms.
pub fn standard(axioms: &[String]) -> bool {
    axioms.iter().all(|a| STANDARD_AXIOMS.contains(&a.as_str()))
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
