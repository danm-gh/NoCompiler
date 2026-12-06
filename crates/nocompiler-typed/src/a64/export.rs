//! The Lean record of a checked AArch64 file (the counterpart of `export.rs`): one
//! `NoCompiler.A64.Fn` per safe function, with its signature, the type before every point,
//! the loops and the variable numbering; and, with a linked image, the code and the theorems
//! `chk_<f> : fn_<f>.check code = true` and `<f>_meets`.
//!
//! Not trusted: the Lean checker re-checks the record against the decoded image.

use super::check::{FnResult, Report, Ty};
use crate::export::{lean_formula, lean_ident, lean_lin, lean_sig, lean_sigcap};
use crate::syntax::FnKind;
use std::collections::BTreeMap;
use std::fmt::Write as _;

fn lean_ty(t: &Ty, facts: &str) -> String {
    let regs: Vec<String> = t
        .regs
        .iter()
        .map(|(r, e)| format!("({r}, {})", lean_lin(e)))
        .collect();
    let flags = match &t.extra.flags {
        None => String::new(),
        Some(fl) => format!(
            ", flags := some {{ sub := {}, a := {}, b := {}, w32 := {} }}",
            fl.sub,
            lean_lin(&fl.a),
            lean_lin(&fl.b),
            fl.w32
        ),
    };
    let slots = if t.slots.wide.is_empty() {
        String::new()
    } else {
        let v: Vec<String> = t
            .slots
            .wide
            .iter()
            .map(|(c, e)| format!("({c}, {})", lean_lin(e)))
            .collect();
        format!(", slots := [{}]", v.join(", "))
    };
    let slots4 = if t.slots.narrow.is_empty() {
        String::new()
    } else {
        let v: Vec<String> = t
            .slots
            .narrow
            .iter()
            .map(|(c, e)| format!("({c}, {})", lean_lin(e)))
            .collect();
        format!(", slots4 := [{}]", v.join(", "))
    };
    let vdirty = if t.extra.vdirty.is_empty() {
        String::new()
    } else {
        let v: Vec<String> = t.extra.vdirty.iter().map(|i| i.to_string()).collect();
        format!(", vdirty := [{}]", v.join(", "))
    };
    let own = if t.caps.is_empty() {
        String::new()
    } else {
        let v: Vec<String> = t
            .caps
            .iter()
            .map(|c| {
                let origin = match c.origin {
                    Some(i) => format!("some {i}"),
                    None => "none".into(),
                };
                format!(
                    "{{ id := {}, cap := {}, origin := {origin} }}",
                    c.id,
                    lean_sigcap(&c.cap)
                )
            })
            .collect();
        format!(", own := [{}]", v.join(", "))
    };
    format!(
        "{{ regs := [{}], facts := {facts}{flags}{slots}{slots4}{vdirty}{own} }}",
        regs.join(", ")
    )
}

/// Share equal suffixes of program-point facts as ordinary Lean definitions.
fn lean_types(f: &FnResult, id: &str, out: &mut String) -> Vec<usize> {
    const BLOCK: usize = 32;
    let mut blocks = BTreeMap::new();
    let mut points = Vec::new();
    for (point, ty) in f.types.iter().enumerate() {
        let Some(ty) = ty else { continue };
        let facts: Vec<_> = ty.facts.iter().map(lean_formula).collect();
        let mut tail = None;
        for block in facts.rchunks(BLOCK) {
            let key = (tail, block.to_vec());
            if let Some(&old) = blocks.get(&key) {
                tail = Some(old);
                continue;
            }
            let index = blocks.len();
            let suffix = tail.map_or("[]".into(), |n| format!("facts_{id}_{n}"));
            let prefix = block
                .iter()
                .map(|f| format!("({f}) :: "))
                .collect::<String>();
            let _ = writeln!(
                out,
                "def facts_{id}_{index} : List NoCompiler.Typed.Constr := {prefix}{suffix}"
            );
            blocks.insert(key, index);
            tail = Some(index);
        }
        let facts = tail.map_or("[]".into(), |n| format!("facts_{id}_{n}"));
        let _ = writeln!(out, "def ty_{id}_{point} : Ty := {}\n", lean_ty(ty, &facts));
        points.push(point);
    }
    points
}

fn ident(name: &str) -> String {
    lean_ident(name).trim_matches(['«', '»']).to_string()
}

fn lean_fn(f: &FnResult, entry: u64, image: Option<&BTreeMap<String, u64>>) -> String {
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
    let id = ident(&f.name);
    let callees = if f.callees.is_empty() {
        String::new()
    } else {
        let v: Vec<String> = f
            .callees
            .iter()
            .map(|g| {
                let a = image.and_then(|m| m.get(g)).copied().unwrap_or(0);
                format!("(0x{a:x}#64, sig_{})", ident(g))
            })
            .collect();
        format!("  callees := [{}]\n", v.join(", "))
    };
    let tau = if f.tau.is_empty() {
        String::new()
    } else {
        let v: Vec<String> = f.tau.iter().map(|k| k.to_string()).collect();
        format!("  tau := [{}]\n", v.join(", "))
    };
    let blrs = if f.blrs.is_empty() {
        String::new()
    } else {
        let v: Vec<String> = f
            .blrs
            .iter()
            .map(|(k, gs)| {
                let ts: Vec<String> = gs
                    .iter()
                    .map(|g| {
                        let a = image.and_then(|m| m.get(g)).copied().unwrap_or(0);
                        format!("0x{a:x}#64")
                    })
                    .collect();
                format!("({k}, [{}])", ts.join(", "))
            })
            .collect();
        format!("  blrs := [{}]\n", v.join(", "))
    };
    let vvar = if f.v_var.is_empty() {
        String::new()
    } else {
        let v: Vec<String> = f
            .v_var
            .iter()
            .map(|(i, x)| format!("({i}, {})", x.0))
            .collect();
        format!("  vVar := [{}]\n", v.join(", "))
    };
    let mut s = String::new();
    let _ = writeln!(s, "/-- `{}` (Safe) -/", f.name);
    let _ = writeln!(s, "def sig_{id} : Sig := {}\n", lean_sig(sig));
    let refs = lean_types(f, &id, &mut s)
        .into_iter()
        .map(|point| format!("    ({point}, ty_{id}_{point})"))
        .collect::<Vec<_>>();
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
        "def fn_{id} : Fn where\n  sig := sig_{id}\n  entry := 0x{entry:x}#64\n  size := {}\n  regVar := [{}]\n  loops := [{}]\n  fresh := {}\n{callees}{blrs}{tau}{vvar}  types := [\n{}]\n",
        f.types.len(),
        reg_var.join(", "),
        loops.join(", "),
        f.fresh,
        refs.join(",\n")
    );
    s
}

/// The safe checked functions in an order where each one's callees come before it (no
/// recursion), each with every callee either earlier or external (`ext`: not a checked
/// function, with a signature and an address in the image); the others are left out.
fn program_order<'a>(
    rep: &'a Report,
    image: &BTreeMap<String, u64>,
    sizes: Option<&BTreeMap<String, u64>>,
) -> (Vec<&'a FnResult>, Vec<String>) {
    // an external callee's domain is its code range in the image: one whose symbol size is
    // unknown is not usable (a guessed range would make `Lib.Ok` false and the theorem vacuous)
    let sized = |c: &str| sizes.and_then(|z| z.get(c)).is_some_and(|n| *n > 0);
    let ok: BTreeMap<&str, &FnResult> = rep
        .funcs
        .iter()
        .filter(|f| f.kind == FnKind::Safe && f.error.is_none())
        .map(|f| (f.name.as_str(), f))
        .collect();
    let mut order: Vec<&FnResult> = Vec::new();
    let mut ext: Vec<String> = Vec::new();
    loop {
        let mut grew = false;
        for (n, f) in &ok {
            if order.iter().any(|g| g.name == *n) {
                continue;
            }
            let ready = f.callees.iter().all(|c| {
                if ok.contains_key(c.as_str()) {
                    order.iter().any(|g| &g.name == c)
                } else {
                    let safe = rep
                        .funcs
                        .iter()
                        .any(|g| &g.name == c && g.kind == FnKind::Safe);
                    !safe && rep.callees.contains_key(c) && image.contains_key(c) && sized(c)
                }
            });
            if ready {
                for c in &f.callees {
                    if !ok.contains_key(c.as_str()) && !ext.contains(c) {
                        ext.push(c.clone());
                    }
                }
                order.push(f);
                grew = true;
            }
        }
        if !grew {
            return (order, ext);
        }
    }
}

/// The module: records of every checked safe function; with `image` (symbol addresses) and
/// `text` (the linked `.text`), also the code, and with `theorems` each function's theorems
/// (`chk_f` by `decide +kernel`, and `meets_f`; for a function with calls, from the program's
/// theorem over the callee-first order, assuming the external callees, `ext`, meet theirs).
pub fn to_lean(
    rep: &Report,
    module: &str,
    image: Option<&BTreeMap<String, u64>>,
    text: Option<&(u64, Vec<u32>)>,
    sizes: Option<&BTreeMap<String, u64>>,
    theorems: bool,
) -> String {
    let mut s = String::new();
    let _ = writeln!(s, "import NoCompiler.A64.Sound.Prog\n");
    let _ = writeln!(
        s,
        "/-! Exported by `nocompiler safe check --export-lean` (AArch64). The record is a hint:\n    `A64.Fn.check` re-checks it against the decoded image. -/\n"
    );
    let _ = writeln!(s, "namespace {module}");
    let _ = writeln!(s, "open NoCompiler NoCompiler.A64");
    let _ = writeln!(
        s,
        "open NoCompiler.Typed (Sig TokEnv rangeAll_succ rangeAll_zero)\n"
    );
    let fns: Vec<&FnResult> = rep
        .funcs
        .iter()
        .filter(|f| f.kind == FnKind::Safe && f.error.is_none())
        .collect();
    // the signatures of the callees that are not checked here
    let mut done: Vec<&str> = fns.iter().map(|f| f.name.as_str()).collect();
    for f in &fns {
        for c in &f.callees {
            if done.contains(&c.as_str()) {
                continue;
            }
            if let Some(g) = rep.callees.get(c) {
                let _ = writeln!(s, "/-- `{c}` (assumed) -/");
                let _ = writeln!(s, "def sig_{} : Sig := {}\n", ident(c), lean_sig(g));
                done.push(c);
            }
        }
    }
    for f in &fns {
        let entry = image.and_then(|m| m.get(&f.name)).copied().unwrap_or(0);
        s.push_str(&lean_fn(f, entry, image));
    }
    if let (Some(img), Some((base, words))) = (image, text) {
        let ws: Vec<String> = words.iter().map(|w| format!("0x{w:08x}#32")).collect();
        let _ = writeln!(
            s,
            "def code : Code := ⟨0x{base:x}#64, #[{}]⟩\n",
            ws.join(", ")
        );
        // a program with calls: the external callees and the callee-first order
        let calls = fns.iter().any(|f| !f.callees.is_empty());
        let (order, ext) = program_order(rep, img, sizes);
        if calls {
            let names: Vec<String> = order
                .iter()
                .map(|f| format!("fn_{}", ident(&f.name)))
                .collect();
            let entries: Vec<String> = ext
                .iter()
                .map(|g| {
                    let a = img[g];
                    // known and nonzero: `program_order` takes no external without it
                    let size = sizes.and_then(|z| z.get(g)).copied().unwrap_or_default();
                    format!("(0x{a:x}#64, sig_{}, [(0x{a:x}#64, {size})])", ident(g))
                })
                .collect();
            let _ = writeln!(
                s,
                "/-- The external callees (declared by signature only), assumed to meet them. -/\ndef ext : Lib := [{}]\n",
                entries.join(", ")
            );
            let _ = writeln!(
                s,
                "/-- The checked functions, callees first. -/\ndef prog : List Fn := [{}]\n",
                names.join(", ")
            );
        }
        if !theorems {
            let _ = writeln!(s, "end {module}");
            return s;
        }
        for f in &fns {
            let id = ident(&f.name);
            // one kernel check per point, then the function's (each point's search is its own
            // declaration: a whole-function `decide` of a large -O0 function needs > 12 GB)
            let size = f.types.len();
            let _ = writeln!(
                s,
                "set_option maxRecDepth 100000 in\ntheorem chk_{id}_s : (fn_{id}.structOk && fn_{id}.edge none fn_{id}.initTy 0) = true := by\n  decide +kernel\n"
            );
            for k in 0..size {
                let _ = writeln!(
                    s,
                    "set_option maxRecDepth 100000 in\ntheorem chk_{id}_{k} : fn_{id}.instr code {k} = true := by decide +kernel\n"
                );
            }
            let mut body = format!(
                "set_option maxRecDepth 100000 in\ntheorem chk_{id} : fn_{id}.check code = true :=\n  Fn.check_of_parts_n _ (n := {size}) rfl chk_{id}_s "
            );
            for _ in 0..size {
                body.push_str("(rangeAll_succ ");
            }
            let _ = write!(body, "(rangeAll_zero (fn_{id}.instr code))");
            for k in 0..size {
                let _ = write!(body, " chk_{id}_{k})");
            }
            let _ = writeln!(s, "{body}\n");
            let partial = f.sig.as_ref().is_some_and(|g| g.partial);
            if f.callees.is_empty() && partial {
                let _ = writeln!(
                    s,
                    "theorem meets_{id} (T : TokEnv) :\n    MeetsFP code [(fn_{id}.entry, 4 * fn_{id}.size)] fn_{id}.entry T sig_{id} :=\n  Fn.check_soundP0 fn_{id} code T chk_{id}\n"
                );
            } else if f.callees.is_empty() {
                let _ = writeln!(
                    s,
                    "theorem meets_{id} (T : TokEnv) :\n    Meets code [(fn_{id}.entry, 4 * fn_{id}.size)] fn_{id}.entry T sig_{id} :=\n  Fn.check_sound fn_{id} code T chk_{id}\n"
                );
            }
        }
        if calls {
            let chks: Vec<String> = order
                .iter()
                .map(|f| format!("chk_{}", ident(&f.name)))
                .collect();
            let _ = writeln!(
                s,
                "set_option maxRecDepth 100000 in\ntheorem prog_checked : Prog.check code ext prog = true := by\n  simp only [prog, Prog.check, {}, Bool.true_and]\n  decide +kernel\n",
                chks.join(", ")
            );
            let hyp = if ext.is_empty() {
                ("", "(Lib.ok_nil code T)")
            } else {
                (" (hE : Lib.Ok code T ext)", "hE")
            };
            for f in order.iter().filter(|f| !f.callees.is_empty()) {
                let id = ident(&f.name);
                let _ = writeln!(
                    s,
                    "theorem meets_{id} (T : TokEnv){} :\n    ∃ D, MeetsFA code D fn_{id}.entry T sig_{id} :=\n  Prog.meets_of_mem prog_checked {} (by simp [prog])\n",
                    hyp.0, hyp.1
                );
            }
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
                    let flags = t.extra.flags.as_ref().map(|fl| {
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
