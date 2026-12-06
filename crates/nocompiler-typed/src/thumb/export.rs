//! Lean export for checked Thumb-2 functions (`NoCompiler.Armv7em.Fn`):
//! emits `sig_<f>`, `fn_<f>`, optional linked `code : Code`, and kernel-checked theorems
//! `chk_<f> : fn_<f>.check Profile.<...> code = true := by decide +kernel` and
//! `meets_<f> : Meets ... := Fn.check_sound fn_<f> code T chk_<f>`.

use super::check::{FnResult, Report, Ty};
use crate::export::{lean_formula, lean_ident, lean_lin, lean_sig};
use crate::syntax::FnKind;
use std::collections::BTreeMap;
use std::fmt::Write as _;

fn ident(name: &str) -> String {
    lean_ident(name).trim_matches(['«', '»']).to_string()
}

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
            ", flags := some {{ sub := {}, a := {}, b := {} }}",
            fl.sub,
            lean_lin(&fl.a),
            lean_lin(&fl.b)
        ),
    };
    let it = if t.it == 0 {
        String::new()
    } else {
        format!(", it := 0x{:02x}#8", t.it)
    };
    let slots4 = if t.slots4.is_empty() {
        String::new()
    } else {
        let s: Vec<String> = t
            .slots4
            .iter()
            .map(|(c, e)| format!("({c}, {})", lean_lin(e)))
            .collect();
        format!(", slots4 := [{}]", s.join(", "))
    };
    format!(
        "{{ regs := [{}], facts := [{}]{flags}{it}{slots4} }}",
        regs.join(", "),
        facts.join(", ")
    )
}

/// Compute exact mixed-width Thumb-2 instruction offsets from a linked `.text` halfword image
/// starting at `entry`, falling back to estimated instruction widths when no image is given.
fn offsets_for(f: &FnResult, entry: u64, text: Option<&(u64, Vec<u16>)>) -> Vec<u64> {
    let count = f.types.len();
    if let Some((base, hws)) = text
        && entry >= *base
        && (entry - *base) % 2 == 0
    {
        let mut idx = ((entry - *base) / 2) as usize;
        let mut offs = Vec::with_capacity(count + 1);
        let mut cur = 0u64;
        offs.push(0);
        let mut ok = true;
        for _ in 0..count {
            let Some(&hw) = hws.get(idx) else {
                ok = false;
                break;
            };
            let step = if hw >= 0xE800 { 4 } else { 2 };
            cur += step;
            idx += (step / 2) as usize;
            offs.push(cur);
        }
        if ok {
            return offs;
        }
    }
    let mut offs = Vec::with_capacity(count + 1);
    let mut cur = 0u64;
    offs.push(0);
    for w in &f.instr_widths {
        cur += *w;
        offs.push(cur);
    }
    offs
}

pub fn to_lean(
    rep: &Report,
    module: &str,
    image: Option<&BTreeMap<String, u64>>,
    text: Option<&(u64, Vec<u16>)>,
    with_theorems: bool,
) -> String {
    let mut out = String::new();
    let _ = writeln!(out, "import NoCompiler.Armv7em.Sound.Main\n");
    let _ = writeln!(out, "set_option maxRecDepth 200000");
    let _ = writeln!(out, "set_option maxHeartbeats 0\n");
    let _ = writeln!(out, "namespace {module}");
    let _ = writeln!(out, "open NoCompiler NoCompiler.Armv7em\n");

    if let Some((base, hws)) = text {
        let hs: Vec<String> = hws.iter().map(|h| format!("0x{h:04x}#16")).collect();
        let _ = writeln!(
            out,
            "def code : Code := ⟨0x{base:x}#32, #[{}]⟩\n",
            hs.join(", ")
        );
    }

    for f in &rep.funcs {
        if f.kind != FnKind::Safe || f.error.is_some() {
            continue;
        }
        let Some(sig) = &f.sig else { continue };
        let id = ident(&f.name);
        let entry = image
            .and_then(|m| m.get(&f.name).copied())
            .unwrap_or(0x0800_0000);
        let offs = offsets_for(f, entry, text);
        let _ = writeln!(out, "def sig_{id} : Typed.Sig := {}\n", lean_sig(sig));
        let mut pts = Vec::new();
        for (k, ty_opt) in f.types.iter().enumerate() {
            let Some(ty) = ty_opt else { continue };
            let _ = writeln!(out, "def ty_{id}_{k} : Ty := {}", lean_ty(ty));
            pts.push(format!("({k}, ty_{id}_{k})"));
        }
        let rv: Vec<String> = f
            .reg_var
            .iter()
            .map(|(r, v)| format!("({r}, {})", v.0))
            .collect();
        let lps: Vec<String> = f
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
        let offs_s: Vec<String> = offs.iter().map(u64::to_string).collect();
        let _ = writeln!(
            out,
            "\ndef fn_{id} : Fn where\n  \
               sig := sig_{id}\n  \
               entry := 0x{entry:x}#32\n  \
               offsets := [{}]\n  \
               regVar := [{}]\n  \
               fresh := {}\n  \
               loops := [{}]\n  \
               types := [{}]\n",
            offs_s.join(", "),
            rv.join(", "),
            f.fresh,
            lps.join(", "),
            pts.join(", ")
        );
        if with_theorems && text.is_some() {
            let prof = if f.uses_dsp {
                "Profile.withDsp"
            } else {
                "Profile.base"
            };
            let _ = writeln!(
                out,
                "theorem chk_{id} : fn_{id}.check {prof} code = true := by decide +kernel\n\n\
                 theorem meets_{id} (T : TokEnv32) :\n    \
                   Meets {prof} code [(fn_{id}.entry, fn_{id}.byteSize)] fn_{id}.entry T fn_{id}.sig :=\n  \
                   Fn.check_sound fn_{id} code T chk_{id}\n"
            );
        }
    }

    let _ = writeln!(out, "end {module}");
    out
}
