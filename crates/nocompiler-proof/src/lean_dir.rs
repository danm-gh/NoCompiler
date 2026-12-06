//! Where the Lean project is: `default_lean_dir`.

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
