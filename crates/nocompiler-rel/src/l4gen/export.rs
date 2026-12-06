//! `nocompiler export ORIG.elf[:FUNC] [CAND.s] -o OUT.lean`: one Lean file with the definitions a
//! library user states theorems about, whatever the checkers say:
//! - a header line `-- nocompiler-export: {json}` (the ELF and candidate paths with their sha256,
//!   the region), which `proof check` compares with the files;
//! - with a candidate, the typed exports `NS.Left` / `NS.Right`, `NS.codeR`, `NS.fnL`, `NS.fnR`,
//!   the certificate `NS.cert` when the relational checker produced one (definitions only), and
//!   `NS.region_obligation`;
//! - always `NS.codeL` (the region's words), `NS.dom` and the binding to the ELF bytes:
//!   `NS.elfTree` (`file_tree`, read when the file elaborates), `NS.elfSize_eq`, `NS.imgL`,
//!   `NS.fetchL` and `theorem NS.binding : bindB NS.imgL NS.codeL = true` (decoded by the kernel).

use std::fmt::Write as _;
use std::fs;
use std::path::Path;

use serde_json::{Value, json};

use super::{ElfFile, Seg, find_symbol, hex, parse_elf, parse_hex, sha256_hex};

/// The library modules an export imports.
pub(crate) const IMPORTS: [&str; 4] = [
    "NoCompiler.Rel.InferTyped",
    "NoCompiler.Typed.Sound.Main",
    "NoCompiler.Rel.Replacement.Mixed.Elf",
    "NoCompiler.Rel.Replacement.Mixed.Dead",
];

/// The opens inside the export's namespace.
const OPENS: &str = "open NoCompiler NoCompiler.Deployment NoCompiler.Rel NoCompiler.Rel.ReplaceCtxRV64\nopen NoCompiler.Rel.ReplaceMixed NoCompiler.Rel.ReplaceMixedElf";

/// The candidate's part of an export.
pub(crate) struct TypedPart {
    /// The typed exports, in `NS.Left` / `NS.Right`.
    pub exports: String,
    /// `def codeR : Code := …`.
    pub code_r: String,
    /// The function's name in both exports (`fn_<fname>`).
    pub fname: String,
    /// The certificate's definitions (`pre_k`, `ref_k`, `cert`), when there is one.
    pub cert: Option<String>,
    /// The region obligation (`region_obligation`'s statement).
    pub obligation: String,
    pub cand_path: String,
    pub cand_sha: String,
    /// The relational checker's verdict (information only).
    pub checker: Value,
}

/// The ELF, the region and its text segment.
pub(crate) struct Bound<'a> {
    pub elf_abs: &'a Path,
    pub elf: &'a ElfFile,
    pub ts: &'a Seg,
    pub lo: u64,
    pub hi: u64,
    pub func: &'a str,
}

/// `NS` from the output file's stem: its alphanumeric characters, capitalized.
pub(crate) fn default_namespace(out: &Path) -> Result<String, String> {
    let stem = out.file_stem().and_then(|s| s.to_str()).unwrap_or_default();
    let mut ns: String = stem.chars().filter(char::is_ascii_alphanumeric).collect();
    if let Some(c) = ns.get(..1) {
        ns = c.to_ascii_uppercase() + &ns[1..];
    }
    check_namespace(&ns)?;
    Ok(ns)
}

/// A Lean namespace of dotted identifiers starting with a capital.
pub(crate) fn check_namespace(ns: &str) -> Result<(), String> {
    let ok = !ns.is_empty()
        && ns.split('.').all(|p| {
            p.chars().next().is_some_and(|c| c.is_ascii_uppercase())
                && p.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
        });
    if ok {
        Ok(())
    } else {
        Err(format!(
            "{ns:?}: the namespace must be dotted identifiers starting with a capital (--namespace)"
        ))
    }
}

/// `def codeL : Code := ⟨LO#64, #[w#32, …]⟩` from the ELF's words.
fn code_of(b: &Bound) -> Result<String, String> {
    let fo = b.ts.off + b.lo - b.ts.vaddr;
    let mut ws = Vec::new();
    for k in 0..(b.hi - b.lo) / 4 {
        let at = (fo + 4 * k) as usize;
        let w = b
            .elf
            .bytes
            .get(at..at + 4)
            .ok_or("the region is outside the file")?;
        ws.push(format!(
            "{:#010x}#32",
            u32::from_le_bytes([w[0], w[1], w[2], w[3]])
        ));
    }
    Ok(format!(
        "def codeL : Code := ⟨{}#64, #[{}]⟩",
        hex(b.lo),
        ws.join(", ")
    ))
}

/// The export's source.
pub(crate) fn source(ns: &str, b: &Bound, typed: Option<&TypedPart>) -> Result<String, String> {
    let fsize = b.elf.bytes.len() as u64;
    let d = (0..64).find(|d| 8u64 << d >= fsize).unwrap_or(63);
    let (t0, tsz, base) = (b.ts.off, b.ts.filesz, b.ts.vaddr);
    let len = b.hi - b.lo;
    let elf_abs = b.elf_abs.display().to_string();
    if elf_abs.contains('"') || elf_abs.contains('\\') {
        return Err(format!(
            "{elf_abs}: a path with `\"` or `\\` cannot be embedded"
        ));
    }
    let header = json!({
        "version": 1,
        "func": b.func,
        "region": [hex(b.lo), hex(b.hi)],
        "elf": {"path": elf_abs, "sha256": sha256_hex(&b.elf.bytes)},
        "candidate": typed.map(|t| json!({"path": t.cand_path, "sha256": t.cand_sha})),
    });
    let mut s = format!("-- nocompiler-export: {header}\n");
    for m in IMPORTS {
        let _ = writeln!(s, "import {m}");
    }
    let _ = write!(
        s,
        "set_option maxRecDepth 200000\nset_option maxHeartbeats 0\n\n/-!\nGenerated by `nocompiler export` (crates/nocompiler-rel/src/l4gen/export.rs) from `{elf_abs}`\n(region `[{lo}, {hi})`{cand}). Definitions only, whatever the checkers say{verdict}; the one\ntheorem, `{ns}.binding`, is the binding of `codeL` to the ELF's bytes (the kernel decodes them).\nRe-check: `nocompiler proof check <this file> --theorem {ns}.binding`.\n-/\n\n",
        lo = hex(b.lo),
        hi = hex(b.hi),
        cand = typed.map_or(String::new(), |t| format!(", candidate `{}`", t.cand_path)),
        verdict = typed.map_or(String::new(), |t| format!(
            " (the relational checker: {})",
            t.checker
        )),
    );
    if let Some(t) = typed {
        let _ = writeln!(s, "{}\n", t.exports);
    }
    let _ = writeln!(s, "namespace {ns}\n{OPENS}\n");
    let _ = writeln!(
        s,
        "/-- The original region's words (from the ELF; `binding`). -/\n{}\n",
        code_of(b)?
    );
    let _ = writeln!(
        s,
        "/-- The region's domain: `[{}, {})`. -/\ndef dom : Dom := [({}, {len})]\n",
        hex(b.lo),
        hex(b.hi),
        hex(b.lo)
    );
    if let Some(t) = typed {
        let _ = writeln!(
            s,
            "/-- The candidate's words. -/\n{}\nopen {ns}.Left in\ndef fnL : Typed.Fn := fn_{f}\nopen {ns}.Right in\ndef fnR : Typed.Fn := fn_{f}\n",
            t.code_r,
            f = t.fname
        );
        match &t.cert {
            Some(c) => {
                let _ = writeln!(
                    s,
                    "/-! The relational checker's certificate (definitions; not checked here). -/\n{c}\n"
                );
            }
            None => {
                let _ = writeln!(
                    s,
                    "-- No certificate: the relational checker produced none.\n"
                );
            }
        }
        let _ = writeln!(
            s,
            "/-- The region equivalence a proof of the replacement gives (`Elf.region_equiv`). -/\ndef region_obligation : Prop :=\n  {}\n",
            t.obligation
        );
    }
    let _ = write!(
        s,
        "/-! ## The binding to the ELF file -/

/-- The ELF file's bytes, read when this file elaborates. -/
noncomputable def elfTree : PTree {d} := file_tree \"{elf_abs}\" {d}

def elfSize : Nat := file_size \"{elf_abs}\"

/-- Fails to elaborate when the file no longer has the exported size. -/
theorem elfSize_eq : elfSize = {fsize} := rfl

noncomputable def elfBytes : ByteArray := treeBytes {d} elfSize elfTree

/-- The ELF file's sha256 when exported (`proof check` compares it with the file). -/
def elfSha256 : String := \"{sha}\"

/-- The text segment (file offset {t0}, {tsz} bytes at {base}) as a code image. -/
noncomputable def imgL : RV64Mixed.Image := textImage elfBytes {base} {t0} {tsz}

noncomputable def getL (j : Nat) : Option Byte :=
  if j < {tsz} then (if {t0} + j < {fsize} then getP {d} elfTree ({t0} + j) else none).map toByte
  else none

theorem imgL_get : (fun j => imgL.bytes[j]?) = getL := by
  funext j
  simp only [imgL, textImage_get, elfBytes, treeBytes_get, elfSize_eq, getL]

theorem fetchL : imgL.fetch = fetchG getL {base} := by
  rw [fetch_eq_fetchG, imgL_get]; rfl

/-- **The binding**: the ELF's text maps `codeL`'s words at `codeL.base` (decoded by the kernel). -/
theorem binding : bindB imgL codeL = true := by
  rw [bindB_eq, fetchL]; decide +kernel

end {ns}
",
        sha = sha256_hex(&b.elf.bytes),
        t0 = hex(t0),
        tsz = hex(tsz),
        base = hex(base),
    );
    Ok(s)
}

/// The report of an export.
pub(crate) fn report(ns: &str, out: &Path, b: &Bound, typed: Option<&TypedPart>) -> Value {
    json!({
        "status": "exported",
        "file": out.display().to_string(),
        "namespace": ns,
        "binding": format!("{ns}.binding"),
        "recheck": format!("nocompiler proof check {} --theorem {ns}.binding", out.display()),
        "definitions": {
            "code": format!("{ns}.codeL"),
            "domain": format!("{ns}.dom"),
            "candidate_code": typed.map(|_| format!("{ns}.codeR")),
            "functions": typed.map(|_| [format!("{ns}.fnL"), format!("{ns}.fnR")]),
            "certificate": typed.and_then(|t| t.cert.as_ref().map(|_| format!("{ns}.cert"))),
            "obligation": typed.map(|_| format!("{ns}.region_obligation")),
        },
        "checker": typed.map(|t| t.checker.clone()),
        "artifacts": {
            "original_elf": {"path": b.elf_abs.display().to_string(), "sha256": sha256_hex(&b.elf.bytes)},
            "candidate": typed.map(|t| json!({"path": t.cand_path, "sha256": t.cand_sha})),
        },
    })
}

/// Export without a candidate: the region's code, domain and binding only.
pub(crate) fn export_code(region: &str, out: &Path, ns: Option<&str>) -> Result<Value, String> {
    let parts: Vec<&str> = region.rsplitn(3, ':').collect();
    let (path, range) = match parts[..] {
        [end, start, path] if parse_hex(start).is_ok() && parse_hex(end).is_ok() => {
            (path.to_owned(), Some((parse_hex(start)?, parse_hex(end)?)))
        }
        _ => match region.rsplit_once(':') {
            Some((path, _)) => (path.to_owned(), None),
            None => return Err("expected ORIG.elf:START:END or ORIG.elf:FUNC".into()),
        },
    };
    let elf_abs = fs::canonicalize(&path).map_err(|e| format!("{path}: {e}"))?;
    let elf = parse_elf(fs::read(&elf_abs).map_err(|e| format!("{path}: {e}"))?)?;
    let func = region.rsplit_once(':').map_or("", |x| x.1);
    let (lo, hi) = match range {
        Some(r) => r,
        None => {
            let (v, n) = find_symbol(&elf.bytes, func)?;
            (v, v + n)
        }
    };
    let ts = text_segment(&elf, lo, hi)?;
    let ns = match ns {
        Some(n) => {
            check_namespace(n)?;
            n.to_owned()
        }
        None => default_namespace(out)?,
    };
    let b = Bound {
        elf_abs: &elf_abs,
        elf: &elf,
        ts,
        lo,
        hi,
        func,
    };
    fs::write(out, source(&ns, &b, None)?).map_err(|e| format!("{}: {e}", out.display()))?;
    Ok(report(&ns, out, &b, None))
}

/// The one executable LOAD segment, holding `[lo, hi)` (non-empty, 4-aligned) in its file part.
pub(crate) fn text_segment(elf: &ElfFile, lo: u64, hi: u64) -> Result<&Seg, String> {
    if !(lo < hi && lo % 4 == 0 && hi % 4 == 0) {
        return Err("the region must be non-empty, 4-aligned and a whole number of words".into());
    }
    let xs: Vec<&Seg> = elf.segs.iter().filter(|s| s.flags & 1 != 0).collect();
    let [ts] = xs[..] else {
        return Err("expected exactly one executable LOAD segment".into());
    };
    if ts.filesz != ts.memsz || lo < ts.vaddr || hi > ts.vaddr + ts.filesz {
        return Err("the region is not inside the file part of the executable segment".into());
    }
    Ok(ts)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn namespaces() {
        assert_eq!(
            default_namespace(Path::new("out/generated.lean")).unwrap(),
            "Generated"
        );
        assert_eq!(
            default_namespace(Path::new("my-sum.lean")).unwrap(),
            "Mysum"
        );
        assert!(default_namespace(Path::new("1x.lean")).is_err());
        assert!(check_namespace("A.B").is_ok());
        assert!(check_namespace("A.b").is_err());
        assert!(check_namespace("").is_err());
    }
}
