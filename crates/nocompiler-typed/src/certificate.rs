//! Common rendering of typed checker certificates for Lean.

use crate::formula::Formula;
use crate::isa::Reg;
use crate::lin::Lin;
use crate::sig::{CapKind, Sig, SigCap};
use crate::syntax::Mode;
use std::collections::BTreeMap;
use std::fmt::Write as _;

pub(crate) fn lean_lin(e: &Lin) -> String {
    let terms: Vec<String> = e
        .terms
        .iter()
        .map(|(v, c)| format!("({c}, {})", v.0))
        .collect();
    format!("⟨{}, [{}]⟩", e.konst, terms.join(", "))
}

pub(crate) fn lean_formula(f: &Formula) -> String {
    match f {
        Formula::True => ".tt".into(),
        Formula::False => ".ff".into(),
        Formula::Ge(e) => format!("(.le ⟨0, []⟩ {})", lean_lin(e)),
        Formula::Eq(e) => format!("(.eq {} ⟨0, []⟩)", lean_lin(e)),
        Formula::Dvd(c, e) => format!("(.dvd {c} {})", lean_lin(e)),
        Formula::And(v) | Formula::Or(v) => {
            let and = matches!(f, Formula::And(_));
            let (op, unit) = if and { (".and", ".tt") } else { (".or", ".ff") };
            let mut it = v.iter().rev();
            match it.next() {
                None => unit.to_string(),
                Some(last) => it.fold(lean_formula(last), |acc, g| {
                    format!("({op} {} {acc})", lean_formula(g))
                }),
            }
        }
        Formula::Not(g) => format!("(.not {})", lean_formula(g)),
    }
}

fn lean_fields(fs: &BTreeMap<i128, Lin>) -> String {
    lean_fields_u8(fs, &BTreeMap::new())
}

/// Word fields, then byte fields.
fn lean_fields_u8(fs: &BTreeMap<i128, Lin>, u8s: &BTreeMap<i128, Lin>) -> String {
    let v: Vec<String> = fs
        .iter()
        .map(|(k, e)| format!("⟨{k}, {}, false⟩", lean_lin(e)))
        .chain(
            u8s.iter()
                .map(|(k, e)| format!("⟨{k}, {}, true⟩", lean_lin(e))),
        )
        .collect();
    format!("[{}]", v.join(", "))
}

fn lean_kind(k: &CapKind) -> String {
    match k {
        CapKind::Token(t) => format!(".token {t:?}"),
        CapKind::Bytes {
            base,
            len,
            mode,
            heap,
            fields,
            u8s,
        } => format!(
            ".bytes {{ base := {}, len := {}, mode := {}, heap := {heap}, fields := {} }}",
            lean_lin(base),
            lean_lin(len),
            if *mode == Mode::Rw { ".rw" } else { ".ro" },
            lean_fields_u8(fields, u8s)
        ),
    }
}

fn lean_cap(guard: &Formula, kind: &CapKind) -> String {
    format!(
        "{{ guard := {}, kind := {} }}",
        lean_formula(guard),
        lean_kind(kind)
    )
}

pub(crate) fn lean_sigcap(c: &SigCap) -> String {
    lean_cap(&c.guard, &c.kind)
}

pub(crate) fn lean_bindings<'a, K: std::fmt::Display>(
    v: impl IntoIterator<Item = (K, &'a Lin)>,
) -> String {
    let bindings: Vec<_> = v
        .into_iter()
        .map(|(key, expr)| format!("({key}, {})", lean_lin(expr)))
        .collect();
    format!("[{}]", bindings.join(", "))
}

fn lean_regs(v: &[(Reg, Lin)]) -> String {
    lean_bindings(v.iter().map(|(r, e)| (r.0, e)))
}

pub(crate) fn conj(fs: &[Formula]) -> Formula {
    Formula::and(fs.to_vec())
}

pub fn lean_sig(s: &Sig) -> String {
    let borrow: Vec<String> = s
        .borrow
        .iter()
        .map(|b| {
            format!(
                "{{ cap := {}, outFields := {} }}",
                lean_sigcap(b),
                lean_fields(&b.exit_fields())
            )
        })
        .collect();
    let take: Vec<String> = s.take.iter().map(lean_sigcap).collect();
    let give: Vec<String> = s.give.iter().map(lean_sigcap).collect();
    let vars = |v: &[crate::lin::Var]| {
        v.iter()
            .map(|x| x.0.to_string())
            .collect::<Vec<_>>()
            .join(", ")
    };
    format!(
        "{{ params := [{}], inRegs := {}, borrow := [{}], take := [{}], pre := {}, outVars := [{}], outRegs := {}, give := [{}], post := {}, stack := {}{}{} }}",
        vars(&s.params),
        lean_regs(&s.ins),
        borrow.join(", "),
        take.join(", "),
        lean_formula(&conj(&s.pre)),
        vars(&s.out_vars),
        lean_regs(&s.outs),
        give.join(", "),
        lean_formula(&conj(&s.post)),
        s.stack,
        // Printed only when set, so total signatures read as before
        if s.partial { ", isPartial := true" } else { "" },
        if s.exits { ", exits := .mayExit" } else { "" }
    )
}

pub(crate) fn lean_held(
    id: impl std::fmt::Display,
    guard: &Formula,
    kind: &CapKind,
    origin: Option<usize>,
) -> String {
    let origin = origin.map_or_else(|| "none".into(), |i| format!("some {i}"));
    let cap = lean_cap(guard, kind);
    format!("{{ id := {id}, cap := {cap}, origin := {origin} }}")
}

/// Emit named point types and their ordered table entries. The renderer can
/// emit dependencies before each type, such as shared suffixes of its facts.
pub(crate) fn point_table<T>(
    out: &mut String,
    id: &str,
    lean_type: &str,
    points: impl IntoIterator<Item = (usize, T)>,
    mut render: impl FnMut(&mut String, T) -> String,
) -> Vec<String> {
    points
        .into_iter()
        .map(|(point, state)| {
            let term = render(out, state);
            let name = format!("ty_{id}_{point}");
            let _ = writeln!(out, "def {name} : {lean_type} := {term}\n");
            format!("({point}, {name})")
        })
        .collect()
}

/// The checked certificate companion to the ordinary Lean export.
pub(crate) fn artifact_path(export: &str) -> String {
    format!("{export}.certs.lean")
}

/// Emit independently kernel-checked decisions for all recorded points.
pub(crate) fn write_point_decisions(
    out: &mut String,
    declaration: &str,
    prefix: &str,
    count: usize,
    proposition: impl Fn(usize) -> String,
) -> Vec<String> {
    (0..count)
        .map(|index| {
            let name = format!("{prefix}_{index}");
            let _ = writeln!(
                out,
                "{declaration} {name} : {} = true := by decide +kernel",
                proposition(index)
            );
            name
        })
        .collect()
}
