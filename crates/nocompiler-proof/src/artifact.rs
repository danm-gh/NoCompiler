//! Hash binding: the files a theorem is about, by role, with their sha256 at the start of a
//! proof run, re-checked when it ends.

use std::path::{Path, PathBuf};

use serde_json::{Value, json};

pub fn sha256_hex(bytes: &[u8]) -> String {
    use sha2::Digest;
    sha2::Sha256::digest(bytes)
        .iter()
        .map(|b| format!("{b:02x}"))
        .collect()
}

/// One input of a proof: its role (`original_elf`, `candidate`, …), path and sha256.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Artifact {
    pub role: String,
    pub path: PathBuf,
    pub sha256: String,
}

impl Artifact {
    /// Read and hash `path` now.
    pub fn read(role: &str, path: &Path) -> Result<Self, String> {
        let bytes = std::fs::read(path).map_err(|e| format!("{}: {e}", path.display()))?;
        Ok(Self {
            role: role.to_owned(),
            path: path.to_path_buf(),
            sha256: sha256_hex(&bytes),
        })
    }

    /// The file still has the recorded contents.
    pub fn unchanged(&self) -> bool {
        std::fs::read(&self.path).is_ok_and(|b| sha256_hex(&b) == self.sha256)
    }

    pub fn to_json(&self) -> Value {
        json!({"path": self.path.display().to_string(), "sha256": self.sha256})
    }
}

/// `Ok` when every artifact is unchanged, else the first changed one.
pub fn verify_unchanged(artifacts: &[Artifact]) -> Result<(), String> {
    match artifacts.iter().find(|a| !a.unchanged()) {
        Some(a) => Err(format!("{} changed during verification", a.path.display())),
        None => Ok(()),
    }
}

/// `{role: {path, sha256}}`.
pub fn artifacts_json(artifacts: &[Artifact]) -> Value {
    Value::Object(
        artifacts
            .iter()
            .map(|a| (a.role.clone(), a.to_json()))
            .collect(),
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn detects_a_changed_file() {
        let d = tempfile::tempdir().unwrap();
        let p = d.path().join("x.elf");
        std::fs::write(&p, b"one").unwrap();
        let a = Artifact::read("original_elf", &p).unwrap();
        assert!(verify_unchanged(std::slice::from_ref(&a)).is_ok());
        std::fs::write(&p, b"two").unwrap();
        assert!(verify_unchanged(std::slice::from_ref(&a)).is_err());
        std::fs::remove_file(&p).unwrap();
        assert!(!a.unchanged());
        assert_eq!(
            sha256_hex(b""),
            "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
        );
    }
}
