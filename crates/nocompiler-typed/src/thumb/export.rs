//! Checked Thumb point records, using the common certificate encoding.

use super::check::{Function, Report, Ty};
use crate::export::{lean_bindings, lean_formula, lean_ident, lean_lin, lean_sig};
use std::collections::BTreeMap;
use std::fmt::Write as _;

pub struct Image {
    pub base: u64,
    pub text: Vec<u16>,
    pub symbols: BTreeMap<String, u64>,
}

fn ident(name: &str) -> String {
    lean_ident(name).trim_matches(['«', '»']).to_string()
}

pub fn theorem_name(name: &str) -> String {
    format!("meets_{}", ident(name))
}

pub(crate) fn program_proof(report: &Report) -> bool {
    report.functions.iter().any(|f| !f.callees.is_empty())
}

fn point(ty: &Ty) -> String {
    let regs = lean_bindings(&ty.regs);
    let slots = lean_bindings(&ty.slots);
    let facts: Vec<_> = ty.facts.iter().map(lean_formula).collect();
    let flags = ty.extra.flags.as_ref().map_or_else(
        || "none".into(),
        |flags| {
            format!(
                "some {{ sub := {}, a := {}, b := {} }}",
                flags.sub,
                lean_lin(&flags.a),
                lean_lin(&flags.b),
            )
        },
    );
    format!(
        "{{ regs := {regs}, facts := [{}], flags := {flags}, it := 0x{:02x}#8, slots4 := {slots} }}",
        facts.join(", "),
        ty.extra.it,
    )
}

fn offsets(function: &Function, image: Option<&Image>) -> Result<(u64, Vec<u64>), String> {
    let mut offsets = vec![0];
    let Some(image) = image else {
        for width in &function.widths {
            offsets.push(offsets.last().unwrap() + width);
        }
        return Ok((0, offsets));
    };
    let entry = image
        .symbols
        .get(&function.name)
        .map(|pc| pc & !1)
        .ok_or_else(|| format!("{} is absent from the linked image", function.name))?;
    let mut index = entry
        .checked_sub(image.base)
        .filter(|n| n % 2 == 0)
        .ok_or_else(|| format!("{} has an invalid .text address", function.name))?
        / 2;
    for _ in &function.types {
        let head = *image
            .text
            .get(index as usize)
            .ok_or_else(|| format!("{} extends past .text", function.name))?;
        let length = if head >= 0xe800 { 2 } else { 1 };
        index += length;
        if index > image.text.len() as u64 {
            return Err(format!("{} ends in a truncated instruction", function.name));
        }
        offsets.push(offsets.last().unwrap() + 2 * length);
    }
    Ok((entry, offsets))
}

pub fn to_lean(
    report: &Report,
    module: &str,
    image: Option<&Image>,
    prove: bool,
) -> Result<String, String> {
    let mut out = format!(
        "import NoCompiler.Armv7em.Sound.Main\n\nset_option maxRecDepth 100000\n\nnamespace {module}\nopen NoCompiler NoCompiler.Armv7em\n\n"
    );
    if let Some(image) = image {
        let text: Vec<_> = image
            .text
            .iter()
            .map(|hw| format!("0x{hw:04x}#16"))
            .collect();
        let _ = writeln!(
            out,
            "def code : Armv7em.Code := ⟨0x{:x}#32, #[{}]⟩\n",
            image.base,
            text.join(", ")
        );
    }
    let program = program_proof(report);
    for f in &report.functions {
        let id = ident(&f.name);
        let (entry, offsets) = offsets(f, image)?;
        let _ = writeln!(out, "def sig_{id} : Typed.Sig := {}", lean_sig(&f.sig));
        let mut points = Vec::new();
        for (k, ty) in f.types.iter().enumerate() {
            if let Some(ty) = ty {
                let _ = writeln!(out, "def ty_{id}_{k} : Ty := {}", point(ty));
                points.push(format!("({k}, ty_{id}_{k})"));
            }
        }
        let regvars: Vec<_> = f
            .reg_var
            .iter()
            .map(|(r, v)| format!("({r}, {})", v.0))
            .collect();
        let loops: Vec<_> = f
            .loops
            .iter()
            .map(|l| {
                let vars: Vec<_> = l.variables.iter().map(|v| v.0).collect();
                format!(
                    "{{ head := {}, last := {}, vars := {vars:?}, meas := {} }}",
                    l.head,
                    l.last,
                    lean_lin(&l.measure)
                )
            })
            .collect();
        let mut callees = Vec::new();
        for callee in &f.callees {
            let addr = image
                .and_then(|image| image.symbols.get(callee))
                .map(|pc| pc & !1)
                .ok_or_else(|| format!("callee {callee} needs a symbol in the linked image"))?;
            callees.push(format!("(0x{addr:x}#32, sig_{})", ident(callee)));
        }
        let _ = writeln!(
            out,
            "\ndef fn_{id} : Fn where\n  sig := sig_{id}\n  entry := 0x{entry:x}#32\n  offsets := {offsets:?}\n  regVar := [{}]\n  fresh := {}\n  loops := [{}]\n  callees := [{}]\n  types := [{}]\n",
            regvars.join(", "),
            f.fresh,
            loops.join(", "),
            callees.join(", "),
            points.join(", ")
        );
        if prove && image.is_some() && !program {
            let profile = if f.uses_dsp {
                "Profile.withDsp"
            } else {
                "Profile.base"
            };
            let _ = writeln!(
                out,
                "theorem chk_{id} : fn_{id}.check {profile} code = true := by decide +kernel\n\n\
                 theorem meets_{id} (T : TokEnv32) :\n  \
                 Meets {profile} code [(fn_{id}.entry, fn_{id}.byteSize)] fn_{id}.entry T fn_{id}.sig :=\n  \
                 Fn.check_sound fn_{id} code T chk_{id}\n"
            );
        }
    }
    if prove && image.is_some() && program {
        let fs: Vec<_> = report
            .functions
            .iter()
            .map(|f| format!("fn_{}", ident(&f.name)))
            .collect();
        let profile = if report.functions.iter().any(|f| f.uses_dsp) {
            "Profile.withDsp"
        } else {
            "Profile.base"
        };
        let _ = writeln!(
            out,
            "def program : List Fn := [{}]\n\n\
             theorem checked_program : Prog.check {profile} code [] program = true := by decide +kernel\n\n\
             theorem program_ok (T : TokEnv32) : Lib.Ok {profile} code T (Prog.lib [] program) :=\n  \
             Prog.check_sound program (by intro _ _ _ h; cases h) checked_program\n",
            fs.join(", ")
        );
    }
    let _ = writeln!(out, "end {module}");
    Ok(out)
}
