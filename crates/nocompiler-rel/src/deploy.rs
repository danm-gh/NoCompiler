//! `nocompiler verify` on linked ELF files (level 2, docs/deployment/elf-image.md).
//!
//! A side is `FILE.elf:FUNCTION` (a symbol) or `FILE.elf:0xSTART:0xEND` (a region of `.text`,
//! end exclusive; the form for stripped files). The relational proof is the one `prove` emits on
//! the files' `.text` (`codeL`, `codeR`); this module adds, in the same Lean module, that those
//! code images are what the files deliver: the files' bytes are embedded (`elf_file`), parsed
//! (`Deployment.Image.parse`) and bound to the code (`rvBind`) by the kernel. The result is the
//! theorem `RelCheck.deployed_equiv`, whose only hypotheses are the loader assumptions
//! `Holds img 0 m` (category `l2-relocation`), and, for `ET_EXEC`, `RelCheck.linux_loaded{L,R}`:
//! the same binding under the Linux loader model with no hypothesis.
//!
//! With `--in-place` (both files `ET_EXEC`, the two functions at the same address), the module also
//! proves `RelCheck.in_place`: the two files deliver the same bytes and page permissions at every
//! address outside the region `[start, max end)`, and the same entry and program headers
//! (`Deployment.Elf.sameOutside`, checked by the kernel). A change elsewhere in the file (data,
//! other code, the entry, a segment) is rejected.

use crate::prove::{self, Side};
use nocompiler_typed::lean_runtime::{self, Limits, Mode};
use serde_json::{Map, Value, json};
use sha2::{Digest, Sha256};
use std::collections::BTreeMap;

const EM_RISCV: u16 = 243;
pub(crate) const EM_AARCH64: u16 = 183;

/// The file part of a side spec, when it names an ELF file.
pub fn elf_path(spec: &str) -> Option<&str> {
    let path = spec.split(':').next()?;
    let mut magic = [0u8; 4];
    use std::io::Read;
    std::fs::File::open(path)
        .ok()?
        .read_exact(&mut magic)
        .ok()?;
    (magic == *b"\x7fELF").then_some(path)
}

fn num(s: &str) -> Result<u64, String> {
    let t = s.trim();
    match t.strip_prefix("0x") {
        Some(h) => u64::from_str_radix(h, 16),
        None => t.parse(),
    }
    .map_err(|_| format!("{s}: expected an address"))
}

/// A side read from a linked ELF file: its `.text` as the code image, the function or region as
/// the domain. Returns `None` when `spec` does not name an ELF file.
pub fn elf_side(spec: &str) -> Option<Result<Side, String>> {
    let path = elf_path(spec)?.to_string();
    Some(read_side(spec, &path))
}

fn read_side(spec: &str, path: &str) -> Result<Side, String> {
    let rest: Vec<&str> = spec[path.len()..]
        .split(':')
        .filter(|s| !s.is_empty())
        .collect();
    let bytes = std::fs::read(path).map_err(|e| format!("{path}: {e}"))?;
    let e = nocompiler_rv::elf::Elf::parse(&bytes).map_err(|e| format!("{path}: {e}"))?;
    let kind = u16::from_le_bytes([bytes[16], bytes[17]]);
    if kind != 2 && kind != 3 {
        // ET_REL (an object: addresses not final), ET_CORE, …: no image to bind
        return Err(format!(
            "{path}: not an executable (ELF type {kind}; ET_EXEC or ET_DYN)"
        ));
    }
    if e.machine != EM_RISCV && e.machine != EM_AARCH64 {
        return Err(format!("{path}: not an RV64 or AArch64 ELF"));
    }
    // the RV64 step decodes 32-bit words only: compressed code would be read as other instructions
    if e.machine == EM_RISCV && e.flags & nocompiler_rv::EF_RISCV_RVC != 0 {
        return Err(format!(
            "{path}: built with the C extension (e_flags RVC); the RV64 relational step has no compressed instructions"
        ));
    }
    let text = e
        .sections
        .iter()
        .find(|s| s.name == ".text")
        .ok_or(format!("{path}: no .text"))?;
    let data = bytes
        .get(text.offset as usize..(text.offset + text.size) as usize)
        .ok_or(format!("{path}: .text outside the file"))?;
    if data.len() % 4 != 0 || text.addr % 4 != 0 {
        return Err(format!("{path}: .text is not whole aligned 32-bit words"));
    }
    let words: Vec<u32> = data
        .chunks_exact(4)
        .map(|c| u32::from_le_bytes([c[0], c[1], c[2], c[3]]))
        .collect();
    let (func, entry, size) = match rest.as_slice() {
        [f] => {
            let s = e
                .symbols
                .iter()
                .find(|s| s.name == *f && s.shndx != 0)
                .ok_or(format!(
                    "{f}: not a symbol of {path} (stripped? give START:END)"
                ))?;
            // without `.size`: up to the next symbol in `.text`, else the end of `.text`
            let end = text.addr + text.size;
            let size = if s.size != 0 {
                s.size
            } else {
                e.symbols
                    .iter()
                    .filter(|t| t.shndx == s.shndx && t.value > s.value && !t.name.is_empty())
                    .map(|t| t.value)
                    .min()
                    .unwrap_or(end)
                    .saturating_sub(s.value)
            };
            (f.to_string(), s.value, size)
        }
        [a, b] => {
            let (a, b) = (num(a)?, num(b)?);
            if b <= a {
                return Err(format!("{spec}: empty region"));
            }
            (format!("{a:#x}"), a, b - a)
        }
        _ => {
            return Err(format!(
                "{spec}: expected FILE.elf:FUNCTION or FILE.elf:START:END"
            ));
        }
    };
    let end = text.addr + 4 * words.len() as u64;
    if entry % 4 != 0 || size % 4 != 0 || entry < text.addr || entry + size > end {
        return Err(format!(
            "{spec}: the region [{entry:#x}, {:#x}) is not aligned words inside .text [{:#x}, {end:#x})",
            entry + size,
            text.addr
        ));
    }
    let mut labels = BTreeMap::new();
    for s in &e.symbols {
        if s.shndx != 0 && !s.name.is_empty() && s.value >= entry && s.value < entry + size {
            labels.entry(s.name.clone()).or_insert(s.value);
        }
    }
    Ok(Side {
        src: path.to_string(),
        func,
        base: text.addr,
        words,
        entry,
        size,
        elf: path.to_string(),
        elf_sha256: format!("{:x}", Sha256::digest(&bytes)),
        labels,
        callees: Vec::new(),
        export: None,
        signed: false,
    })
}

struct Image {
    path: String,
    sha256: String,
    machine: u16,
    exec: bool,
    base: u64,
}

fn image(s: &Side) -> Result<Image, String> {
    let bytes = std::fs::read(&s.elf).map_err(|e| format!("{}: {e}", s.elf))?;
    if bytes.len() < 20 {
        return Err(format!("{}: truncated", s.elf));
    }
    let path = std::fs::canonicalize(&s.elf)
        .map_err(|e| format!("{}: {e}", s.elf))?
        .to_string_lossy()
        .into_owned();
    if path.contains('"') || path.contains('\\') {
        return Err(format!("{path}: unsupported character in the path"));
    }
    Ok(Image {
        path,
        sha256: format!("{:x}", Sha256::digest(&bytes)),
        machine: u16::from_le_bytes([bytes[18], bytes[19]]),
        exec: u16::from_le_bytes([bytes[16], bytes[17]]) == 2,
        base: s.base,
    })
}

/// The statement of `RelCheck.partial_equiv` in the module `prove` wrote.
fn partial_statement(module: &str) -> Option<String> {
    let start = module.find("theorem partial_equiv :")? + "theorem partial_equiv :".len();
    let len = module[start..].find(":=")?;
    Some(module[start..start + len].trim().to_string())
}

/// The level-2 section, inserted before the module's last `end RelCheck`.
fn section(l: &Image, r: &Image, equiv: &str, linux: bool, region: Option<(u64, u64)>) -> String {
    let a64 = l.machine == EM_AARCH64;
    let d = "NoCompiler.Deployment";
    let mut s = String::from("\n-- Level 2: the code images are what the ELF files deliver.\n");
    for (x, img) in [("L", l), ("R", r)] {
        s += &format!(
            "-- {x}: {} (sha256 {})\n\
             def bytes{x} : ByteArray := elf_file \"{}\"\n\
             def img{x} : {d}.Image.Image := ({d}.Image.parse bytes{x}).getD ({d}.Image.decode ByteArray.empty)\n\
             theorem parsed{x} : {d}.Image.parse bytes{x} = some img{x} := {d}.Image.parse_getD (by decide +kernel)\n\
             theorem bound{x} : {d}.Image.rvBind img{x} {:#x} code{x} = true := by decide +kernel\n",
            img.path, img.sha256, img.path, img.base
        );
    }
    let (mem, view, loaded) = if a64 {
        ("Arm64.Memory", "(A64.Rel.view m{x})", "LoadedA")
    } else {
        ("Word → Shared.Byte", "m{x}", "Loaded")
    };
    let mut hyps = String::new();
    let mut proofs = Vec::new();
    for x in ["L", "R"] {
        let v = view.replace("{x}", x);
        hyps += &format!("\n    (h{x} : {d}.Image.Holds img{x} 0 {v})");
        if a64 {
            hyps += &format!(" (x{x} : {d}.Image.HoldsExec img{x} 0 m{x})");
            proofs.push(format!(
                "{d}.Image.a64Bind_loaded bound{x} h{x} x{x} (by decide)"
            ));
        } else {
            proofs.push(format!(
                "({d}.Image.rvBind_loaded bound{x} h{x} (by decide)).1"
            ));
        }
    }
    s += &format!(
        "\n/-- The equivalence of the code the two ELF files deliver: each file parses, its code image is\n    \
         in any memory that holds the file's executable bytes at their link-time addresses, and the\n    \
         two code images are equivalent. -/\n\
         theorem deployed_equiv (mL mR : {mem}){hyps} :\n    \
         {d}.Image.parse bytesL = some imgL ∧ {d}.Image.parse bytesR = some imgR ∧\n    \
         codeL.{loaded} mL ∧ codeR.{loaded} mR ∧\n    ({equiv}) :=\n  \
         ⟨parsedL, parsedR, {}, {}, partial_equiv⟩\n",
        proofs[0], proofs[1]
    );
    if linux {
        for x in ["L", "R"] {
            if a64 {
                s += &format!(
                    "def elf{x} : {d}.Elf := ({d}.parseElfWith {d}.LinuxA64.pageRules 183 bytes{x}).getD ⟨ByteArray.empty, {d}.linux4K, 0, 0, 0, 0, []⟩\n\
                     theorem linuxParsed{x} : {d}.parseElfWith {d}.LinuxA64.pageRules 183 bytes{x} = some elf{x} :=\n  {d}.Image.eq_some_getD (by decide +kernel)\n\
                     /-- `ET_EXEC` under the Linux loader model: no loader hypothesis. -/\n\
                     theorem linux_loaded{x} (input : {d}.Linux.Input) (layout : {d}.Linux.Layout) :\n    \
                     code{x}.LoadedA ({d}.LinuxA64.memory elf{x} input layout) :=\n  \
                     {d}.Image.a64Linux_loaded (by decide +kernel) (by decide) input layout\n"
                );
            } else {
                s += &format!(
                    "def elf{x} : {d}.Elf := ({d}.parseElf 243 bytes{x}).getD ⟨ByteArray.empty, {d}.linux4K, 0, 0, 0, 0, []⟩\n\
                     theorem linuxParsed{x} : {d}.parseElf 243 bytes{x} = some elf{x} :=\n  {d}.Image.eq_some_getD (by decide +kernel)\n\
                     /-- `ET_EXEC` under the Linux loader model: no loader hypothesis. -/\n\
                     theorem linux_loaded{x} (input : {d}.Linux.Input) (layout : {d}.Linux.Layout) :\n    \
                     code{x}.Loaded ({d}.Linux.memory elf{x} input layout) :=\n  \
                     {d}.Image.rvLinux_loaded (by decide +kernel) input layout\n"
                );
            }
        }
    }
    if let (true, Some((lo, hi))) = (linux, region) {
        s += &format!(
            "\n/-- In place: outside [{lo:#x}, {hi:#x}) the two files deliver the same bytes and page\n    \
             permissions, and they have the same entry and program header table. -/\n\
             theorem in_place : elfL.entry = elfR.entry ∧ elfL.phdr = elfR.phdr ∧ elfL.phnum = elfR.phnum ∧\n    \
             ∀ x : BitVec 64, {d}.inRegion {lo:#x} {hi:#x} x.toNat = false →\n      \
             elfL.byte x = elfR.byte x ∧ elfL.readable x = elfR.readable x ∧\n        \
             elfL.writable x = elfR.writable x ∧ elfL.executable x = elfR.executable x :=\n  \
             {d}.Elf.sameOutside_sound (by decide +kernel)\n\
             #print axioms in_place\n"
        );
    }
    s += "\n#print axioms deployed_equiv\n";
    s
}

fn insert(module: &str, section: &str) -> Option<String> {
    let at = module.rfind("end RelCheck")?;
    let head = &module[..at];
    let imports = "import NoCompiler.Deployment.L2\n";
    Some(format!("{imports}{head}{section}{}", &module[at..]))
}

fn axioms(out: &str, theorem: &str) -> Option<Vec<String>> {
    let tag = format!("'RelCheck.{theorem}' depends on axioms:");
    let line = out.lines().find(|l| l.contains(&tag))?;
    let list = line.split('[').nth(1)?.split(']').next()?;
    Some(list.split(',').map(|a| a.trim().to_string()).collect())
}

/// `nocompiler verify LEFT.elf:… RIGHT.elf:…`: the JSON verdict and the exit code.
pub fn verify(
    left: &str,
    right: &str,
    keep: Option<&str>,
    in_place: bool,
) -> (Map<String, Value>, u8) {
    let mut res = Map::new();
    let fail = |mut res: Map<String, Value>, status: &str, error: String, code: u8| {
        res.insert("status".into(), json!(status));
        res.insert("error".into(), json!(error));
        (res, code)
    };
    let sides = match (read_spec(left), read_spec(right)) {
        (Ok(l), Ok(r)) => (l, r),
        (Err(e), _) | (_, Err(e)) => return fail(res, "invalid-input", e, 3),
    };
    let (l, r) = match (image(&sides.0), image(&sides.1)) {
        (Ok(l), Ok(r)) => (l, r),
        (Err(e), _) | (_, Err(e)) => return fail(res, "invalid-input", e, 3),
    };
    if l.machine != r.machine {
        return fail(
            res,
            "invalid-input",
            "the two files are for different machines".into(),
            3,
        );
    }
    let region = if in_place {
        if !(l.exec && r.exec) {
            return fail(
                res,
                "invalid-input",
                "--in-place needs two ET_EXEC files (the Linux loader model)".into(),
                3,
            );
        }
        if sides.0.entry != sides.1.entry {
            return fail(
                res,
                "invalid-input",
                format!(
                    "--in-place: the functions start at different addresses ({:#x}, {:#x})",
                    sides.0.entry, sides.1.entry
                ),
                3,
            );
        }
        let hi = (sides.0.entry + sides.0.size).max(sides.1.entry + sides.1.size);
        Some((sides.0.entry, hi))
    } else {
        None
    };
    let dir = match keep {
        Some(k) => std::path::PathBuf::from(k),
        None => match lean_runtime::workspace("verify-elf-", None) {
            Ok(w) => w.keep(),
            Err(e) => return fail(res, "tool-error", format!("proof workspace: {e}"), 6),
        },
    };
    let mut args: Vec<String> = vec![
        left.into(),
        right.into(),
        "--prove".into(),
        "--kernel".into(),
    ];
    args.extend(["--keep".into(), dir.to_string_lossy().into_owned()]);
    if l.machine == EM_AARCH64 {
        args.extend(["--outs".into(), "x0".into()]);
    }
    let o = match prove::parse_args(&args) {
        Ok(o) => o,
        Err(e) => return fail(res, "invalid-input", e, 3),
    };
    let (l1, code) = match prove::prove(&o) {
        Ok(x) => x,
        Err(e) => return fail(res, "tool-error", e, 6),
    };
    res.insert("level1".into(), Value::Object(l1.clone()));
    let field = |k: &str| l1.get(k).and_then(Value::as_str);
    if code != 0
        || field("verdict") != Some("accept")
        || field("mode") != Some("kernel")
        || !matches!(field("proof"), Some("partial" | "total"))
    {
        return fail(
            res,
            "not-established",
            "no level-1 equivalence theorem".into(),
            1,
        );
    }
    let Some(module_path) = l1.get("module").and_then(Value::as_str) else {
        return fail(res, "tool-error", "no Stage2 module".into(), 6);
    };
    let module = match std::fs::read_to_string(module_path) {
        Ok(m) => m,
        Err(e) => return fail(res, "tool-error", format!("{module_path}: {e}"), 6),
    };
    let Some(equiv) = partial_statement(&module) else {
        return fail(
            res,
            "tool-error",
            "no partial_equiv in the Stage2 module".into(),
            6,
        );
    };
    let linux = l.exec && r.exec;
    let out = dir.join("Deployed.lean");
    let run_with = |linux: bool| {
        let text = insert(&module, &section(&l, &r, &equiv, linux, region)).unwrap_or_default();
        std::fs::write(&out, text).map_err(|e| e.to_string())?;
        let run = lean_runtime::run(
            &prove::lean_dir(),
            &out,
            Mode::Env,
            Limits {
                wall_secs: Some(3600),
                memory: Some("8G"),
                ..Limits::default()
            },
        );
        Ok::<_, String>(run)
    };
    let mut run = match run_with(linux) {
        Ok(r) => r,
        Err(e) => return fail(res, "tool-error", e, 6),
    };
    let mut linux_model = linux;
    if linux && region.is_none() && !(run.success() && prove::errors(&run.out).is_empty()) {
        // the Linux model's parser rejects the file: state the binding under `Holds` only (the
        // attempt is kept next to the module, its first error in the verdict)
        linux_model = false;
        let _ = std::fs::copy(&out, dir.join("DeployedLinux.lean"));
        let errs = prove::errors(&run.out);
        res.insert(
            "linux_error".into(),
            json!(
                errs.first()
                    .cloned()
                    .unwrap_or_else(|| prove::lean_diagnostic(&run.out).to_string())
            ),
        );
        run = match run_with(false) {
            Ok(r) => r,
            Err(e) => return fail(res, "tool-error", e, 6),
        };
    }
    res.insert("module".into(), json!(out));
    if !run.success() || !prove::errors(&run.out).is_empty() {
        let errs = prove::errors(&run.out);
        let detail = errs
            .first()
            .cloned()
            .unwrap_or_else(|| prove::lean_diagnostic(&run.out).to_string());
        if let Some((lo, hi)) = region
            && run.out.contains(".sameOutside")
            && run.out.contains("is false")
        {
            return fail(
                res,
                "not-established",
                format!(
                    "not in place: the files differ outside [{lo:#x}, {hi:#x}) (bytes, page \
                     permissions, entry, program headers or segments; Elf.sameOutside is false)"
                ),
                1,
            );
        }
        return fail(
            res,
            "not-established",
            format!("the code images are not bound to the files: {detail}"),
            1,
        );
    }
    let axs = axioms(&run.out, "deployed_equiv").unwrap_or_default();
    let standard = ["propext", "Classical.choice", "Quot.sound"];
    let bad =
        |axs: &Vec<String>| axs.is_empty() || axs.iter().any(|a| !standard.contains(&a.as_str()));
    if bad(&axs) || (region.is_some() && bad(&axioms(&run.out, "in_place").unwrap_or_default())) {
        res.insert("axioms".into(), json!(axs));
        return fail(
            res,
            "not-established",
            "nonstandard or missing axiom report".into(),
            1,
        );
    }
    // the files must still be the ones whose bytes the theorem embeds
    for (side, img) in [(&sides.0, &l), (&sides.1, &r)] {
        match image(side) {
            Ok(now) if now.sha256 == img.sha256 => {}
            _ => {
                return fail(
                    res,
                    "tool-error",
                    format!("{} changed during verification", img.path),
                    6,
                );
            }
        }
    }
    res.insert("status".into(), json!("verified-l2"));
    res.insert("theorem".into(), json!("RelCheck.deployed_equiv"));
    res.insert("axioms".into(), json!(axs));
    res.insert(
        "target".into(),
        json!(if l.machine == EM_AARCH64 {
            "aarch64"
        } else {
            "riscv64"
        }),
    );
    let kind = |i: &Image| if i.exec { "ET_EXEC" } else { "ET_DYN" };
    res.insert(
        "images".into(),
        json!({
            "left": {"path": l.path, "sha256": l.sha256, "type": kind(&l), "text": l.base},
            "right": {"path": r.path, "sha256": r.sha256, "type": kind(&r), "text": r.base},
        }),
    );
    let mut hyps = vec![json!({"name": "hL", "category": "l2-relocation",
        "what": "the left file's executable bytes are in memory at their link-time addresses"})];
    hyps.push(json!({"name": "hR", "category": "l2-relocation",
        "what": "the right file's executable bytes are in memory at their link-time addresses"}));
    if l.machine == EM_AARCH64 {
        hyps.push(json!({"name": "xL", "category": "l2-relocation", "what": "… and executable"}));
        hyps.push(json!({"name": "xR", "category": "l2-relocation", "what": "… and executable"}));
    }
    res.insert("hypotheses".into(), Value::Array(hyps));
    if let Some((lo, hi)) = region {
        res.insert(
            "in_place".into(),
            json!({
                "theorem": "RelCheck.in_place",
                "region": [format!("{lo:#x}"), format!("{hi:#x}")],
                "what": "outside the region the two files deliver the same bytes and page permissions, entry and program headers",
            }),
        );
    }
    res.insert(
        "linux_model".into(),
        json!(if linux_model {
            "RelCheck.linux_loadedL, RelCheck.linux_loadedR: ET_EXEC under the Linux loader model, no hypothesis"
        } else if linux {
            "not established: the Linux model's parser rejects a file"
        } else {
            "not applicable: ET_DYN (the relocation assumption stays a hypothesis)"
        }),
    );
    (res, 0)
}

fn read_spec(spec: &str) -> Result<Side, String> {
    elf_side(spec).unwrap_or_else(|| Err(format!("{spec}: not an ELF file")))
}

/// Whether `verify` should take the level-2 path: both sides name ELF files.
pub fn is_elf_pair(left: &str, right: &str) -> bool {
    elf_path(left).is_some() && elf_path(right).is_some()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn statement_and_insert() {
        let m =
            "import X\nnamespace RelCheck\ntheorem partial_equiv : A\n    B := foo\nend RelCheck\n";
        assert_eq!(partial_statement(m).unwrap(), "A\n    B");
        let out = insert(m, "SECTION\n").unwrap();
        assert!(out.starts_with("import NoCompiler.Deployment.L2\nimport X"));
        assert!(out.ends_with("SECTION\nend RelCheck\n"));
    }

    #[test]
    fn axiom_line() {
        let out = "info: x.lean:1:0: 'RelCheck.deployed_equiv' depends on axioms: [propext, Classical.choice, Quot.sound]";
        assert_eq!(
            axioms(out, "deployed_equiv").unwrap(),
            vec!["propext", "Classical.choice", "Quot.sound"]
        );
        assert!(axioms("nothing", "deployed_equiv").is_none());
    }

    #[test]
    fn not_elf() {
        assert!(elf_path("Cargo.toml:f").is_none());
        assert!(num("0x10").unwrap() == 16 && num("12").unwrap() == 12 && num("x").is_err());
    }
}
