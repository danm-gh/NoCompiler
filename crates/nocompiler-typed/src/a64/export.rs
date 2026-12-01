//! The Lean record of a checked AArch64 file (the counterpart of `export.rs`): one
//! `NoCompiler.A64.Fn` per safe function, with its signature, the type before every point,
//! the loops and the variable numbering; and, with a linked image, the code and the theorems
//! `chk_<f> : fn_<f>.check code = true` and `<f>_meets`.
//!
//! Not trusted: the Lean checker re-checks the record against the decoded image.

use super::check::{FnResult, Report, Ty};
use crate::export::{lean_formula, lean_ident, lean_lin, lean_sig};
use crate::syntax::FnKind;
use std::collections::BTreeMap;
use std::fmt::Write as _;

fn lean_ty(t: &Ty) -> String {
    let regs: Vec<String> = t
        .regs
        .iter()
        .map(|(r, e)| format!("({r}, {})", lean_lin(e)))
        .collect();
    let facts: Vec<String> = t.facts.iter().map(lean_formula).collect();
    let flags = match &t.flags {
        None => String::new(),
        Some(fl) => format!(
            ", flags := some {{ sub := {}, a := {}, b := {}, w32 := {} }}",
            fl.sub,
            lean_lin(&fl.a),
            lean_lin(&fl.b),
            fl.w32
        ),
    };
    let slots = if t.slots.is_empty() {
        String::new()
    } else {
        let v: Vec<String> = t
            .slots
            .iter()
            .map(|(c, e)| format!("({c}, {})", lean_lin(e)))
            .collect();
        format!(", slots := [{}]", v.join(", "))
    };
    format!(
        "{{ regs := [{}], facts := [{}]{flags}{slots} }}",
        regs.join(", "),
        facts.join(", ")
    )
}

fn lean_fn(f: &FnResult, entry: u64) -> String {
    let sig = f.sig.as_ref().expect("a checked function has a signature");
    let reg_var: Vec<String> = f
        .reg_var
        .iter()
        .map(|(r, v)| format!("({r}, {})", v.0))
        .collect();
    let loops: Vec<String> = f
        .loops
        .iter()
        .map(|l| {
            let vs: Vec<String> = l.vars.iter().map(|v| v.0.to_string()).collect();
            format!(
                "{{ head := {}, last := {}, vars := [{}], meas := {} }}",
                l.head,
                l.last,
                vs.join(", "),
                lean_lin(&l.meas)
            )
        })
        .collect();
    let types: Vec<String> = f
        .types
        .iter()
        .enumerate()
        .filter_map(|(k, t)| t.as_ref().map(|t| format!("    ({k}, {})", lean_ty(t))))
        .collect();
    let id = lean_ident(&f.name).trim_matches(['«', '»']).to_string();
    let mut s = String::new();
    let _ = writeln!(s, "/-- `{}` (Safe) -/", f.name);
    let _ = writeln!(s, "def sig_{id} : Sig := {}\n", lean_sig(sig));
    // only the record's definition gets larger elaboration limits: its literal (one type per
    // point, each with its facts) grows with the function, and at 96 loads (195 points) it hit
    // the default heartbeats (200000) and recursion depth (512). It is data, no proof search;
    // the kernel's checks (`chk_*`, `meets_*`) are separate declarations with their own options. The doc comment is the line `nocompiler safe prove`
    // reads the record's functions from (as RISC-V's)
    let _ = writeln!(
        s,
        "set_option maxHeartbeats 0 in\nset_option maxRecDepth 100000 in\n/-- `{}`: section .text offset 0x{entry:x}, {} instructions -/",
        f.name,
        f.types.len()
    );
    let _ = writeln!(
        s,
        "def fn_{id} : Fn where\n  sig := sig_{id}\n  entry := 0x{entry:x}#64\n  size := {}\n  regVar := [{}]\n  loops := [{}]\n  fresh := {}\n  types := [\n{}]\n",
        f.types.len(),
        reg_var.join(", "),
        loops.join(", "),
        f.fresh,
        types.join(",\n")
    );
    s
}

/// The module: records of every checked safe function; with `image` (symbol addresses) and
/// `text` (the linked `.text`), also the code, and with `theorems` each function's theorems
/// (`chk_f` by `decide +kernel`, and `meets_f`).
pub fn to_lean(
    rep: &Report,
    module: &str,
    image: Option<&BTreeMap<String, u64>>,
    text: Option<&(u64, Vec<u32>)>,
    theorems: bool,
) -> String {
    let mut s = String::new();
    let _ = writeln!(s, "import NoCompiler.A64.Sound.Main\n");
    let _ = writeln!(
        s,
        "/-! Exported by `nocompiler safe check --export-lean` (AArch64). The record is a hint:\n    `A64.Fn.check` re-checks it against the decoded image. -/\n"
    );
    let _ = writeln!(s, "namespace {module}");
    let _ = writeln!(s, "open NoCompiler NoCompiler.A64");
    let _ = writeln!(s, "open NoCompiler.Typed (Sig TokEnv)\n");
    let fns: Vec<&FnResult> = rep
        .funcs
        .iter()
        .filter(|f| f.kind == FnKind::Safe && f.error.is_none())
        .collect();
    for f in &fns {
        let entry = image.and_then(|m| m.get(&f.name)).copied().unwrap_or(0);
        s.push_str(&lean_fn(f, entry));
    }
    if let (Some(_), Some((base, words))) = (image, text) {
        let ws: Vec<String> = words.iter().map(|w| format!("0x{w:08x}#32")).collect();
        let _ = writeln!(
            s,
            "def code : Code := ⟨0x{base:x}#64, #[{}]⟩\n",
            ws.join(", ")
        );
        for f in fns.iter().filter(|_| theorems) {
            let id = lean_ident(&f.name).trim_matches(['«', '»']).to_string();
            let _ = writeln!(
                s,
                "set_option maxRecDepth 100000 in\ntheorem chk_{id} : fn_{id}.check code = true := by decide +kernel\n"
            );
            let _ = writeln!(
                s,
                "theorem meets_{id} (T : TokEnv) :\n    Meets code [(fn_{id}.entry, 4 * fn_{id}.size)] fn_{id}.entry T sig_{id} :=\n  Fn.check_sound fn_{id} code T chk_{id}\n"
            );
        }
    }
    let _ = writeln!(s, "end {module}");
    s
}

/// The checked record as JSON (`--export-json`): per function, its verdict, the variable
/// numbering, the loops and the type before every point (as the Lean record has them).
pub fn to_json(rep: &Report) -> serde_json::Value {
    let names = &rep.names;
    let lin = |e: &crate::lin::Lin| e.display(names).to_string();
    let funcs: Vec<serde_json::Value> = rep
        .funcs
        .iter()
        .map(|f| {
            let types: Vec<serde_json::Value> = f
                .types
                .iter()
                .enumerate()
                .filter_map(|(k, t)| {
                    let t = t.as_ref()?;
                    let regs: serde_json::Map<String, serde_json::Value> = t
                        .regs
                        .iter()
                        .map(|(r, e)| (super::parse::reg_num_name(*r).to_string(), lin(e).into()))
                        .collect();
                    let facts: Vec<String> =
                        t.facts.iter().map(|p| p.display(names).to_string()).collect();
                    let flags = t.flags.as_ref().map(|fl| {
                        serde_json::json!({"sub": fl.sub, "a": lin(&fl.a), "b": lin(&fl.b), "w32": fl.w32})
                    });
                    Some(serde_json::json!({"point": k, "regs": regs, "facts": facts, "flags": flags}))
                })
                .collect();
            let loops: Vec<serde_json::Value> = f
                .loops
                .iter()
                .map(|l| serde_json::json!({"head": l.head, "last": l.last, "measure": lin(&l.meas)}))
                .collect();
            serde_json::json!({
                "name": f.name,
                "kind": format!("{:?}", f.kind),
                "error": f.error.as_ref().map(|e| serde_json::json!({
                    "rule": e.rule.as_str(), "line": e.line, "msg": e.msg})),
                "fresh": f.fresh,
                "loops": loops,
                "types": types,
            })
        })
        .collect();
    serde_json::json!({"target": "aarch64", "functions": funcs})
}
