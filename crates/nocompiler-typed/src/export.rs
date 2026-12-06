//! Export of a checked program for the Lean checker (docs/typed/checkers.md): signatures,
//! the per-instruction state types (the record), loops, entry-register variables and the
//! variable numbering, as a Lean file of `NoCompiler.Typed` definitions or as JSON.
//!
//! Nothing here is trusted by the Lean side: the instructions it checks come from the
//! decoded image; this is the hint the Lean checker re-checks.

use crate::asm::{Func, Program};
use crate::check::{Cap, Checker, FnExport, Report, State};
use crate::formula::Formula;
use crate::isa::{Instr, Reg, Target};
use crate::lin::Lin;
use crate::sig::{CapKind, Sig, SigCap};
use crate::syntax::Mode;
use serde_json::{Value, json};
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

fn conj(fs: &[Formula]) -> Formula {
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
        "{{ params := [{}], inRegs := {}, borrow := [{}], take := [{}], pre := {}, outVars := [{}], outRegs := {}, give := [{}], post := {}, stack := {}{} }}",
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
        if s.partial { ", isPartial := true" } else { "" }
    )
}

fn lean_hcap(c: &Cap, borrow_ids: &[u32]) -> String {
    let origin = match borrow_ids.iter().position(|i| *i == c.id) {
        Some(i) => format!("some {i}"),
        None => "none".into(),
    };
    format!(
        "{{ id := {}, cap := {}, origin := {origin} }}",
        c.id,
        lean_cap(&c.guard, &c.kind)
    )
}

fn lean_sty(st: &State, borrow_ids: &[u32], extra: &[Formula]) -> String {
    let regs = lean_bindings(Reg::all().skip(1).map(|r| (r.0, &st.regs[r.0 as usize])));
    let facts: Vec<String> = st
        .facts
        .iter()
        .map(|(_, f)| lean_formula(f))
        .chain(extra.iter().map(lean_formula))
        .collect();
    let caps: Vec<String> = st.caps.iter().map(|c| lean_hcap(c, borrow_ids)).collect();
    let slots = lean_bindings(&st.slots);
    format!(
        "{{ regs := {regs}, facts := [{}], caps := [{}], slots := {slots}, depth := {} }}",
        facts.join(", "),
        caps.join(", "),
        st.extra.depth
    )
}

/// The signature as the Lean checker sees it: every data symbol's address is a
/// parameter with its range and alignment in `pre`, and each read-only symbol is an
/// ordinary `borrow ℓ_sym ↦ bytes[size] ro {fields}` clause after the signature's own.
pub fn exported_sig(s: &Sig, ck: &Checker) -> Sig {
    exported_sig_at(s, ck, None)
}

/// The equations `ℓ_sym = address` a linked image gives (docs/typed/checkers.md "Linked image").
fn sym_eqs(ck: &Checker, image: Option<&BTreeMap<String, u64>>) -> Vec<Formula> {
    sym_eqs_used(ck, image, None)
}

fn sym_eqs_used(
    ck: &Checker,
    image: Option<&BTreeMap<String, u64>>,
    used: Option<&std::collections::BTreeSet<String>>,
) -> Vec<Formula> {
    let Some(img) = image else { return vec![] };
    ck.sym_vars
        .iter()
        .filter(|(name, _)| used.is_none_or(|u| u.contains(name.as_str())))
        .filter_map(|(name, v)| {
            let a = *img.get(name)?;
            Formula::eq(&Lin::var(*v), &Lin::konst(a as i128))
        })
        .collect()
}

/// Canonical variable numbering: a signature's parameters 0.. in
/// order, then its `out` variables, then every other variable below `fresh` in increasing
/// order. A bijection of `[0, n)`, so the Lean checker's bounds (`< fresh`) are kept; the same
/// signature text gets the same numbering in every file and function.
fn canon(sig: &Sig, fresh: u32) -> BTreeMap<crate::lin::Var, crate::lin::Var> {
    use crate::lin::Var;
    let mut top = fresh;
    for v in sig
        .params
        .iter()
        .chain(&sig.out_vars)
        .chain(sig.src_names.keys())
    {
        top = top.max(v.0 + 1);
    }
    let mut order: Vec<Var> = Vec::new();
    for v in sig.params.iter().chain(&sig.out_vars) {
        if !order.contains(v) {
            order.push(*v);
        }
    }
    for i in 0..top {
        if !order.contains(&Var(i)) {
            order.push(Var(i));
        }
    }
    order
        .into_iter()
        .enumerate()
        .map(|(new, old)| (old, Var(new as u32)))
        .collect()
}

fn as_lins(m: &BTreeMap<crate::lin::Var, crate::lin::Var>) -> BTreeMap<crate::lin::Var, Lin> {
    m.iter().map(|(a, b)| (*a, Lin::var(*b))).collect()
}

fn ren_lin(e: &Lin, m: &BTreeMap<crate::lin::Var, Lin>) -> Lin {
    e.subst_all(m).unwrap_or_else(|| e.clone())
}

fn ren_formula(f: &Formula, m: &BTreeMap<crate::lin::Var, Lin>) -> Formula {
    f.map_lin(&mut |e| e.subst_all(m))
        .unwrap_or_else(|| f.clone())
}

fn ren_cap(c: &SigCap, m: &BTreeMap<crate::lin::Var, Lin>) -> SigCap {
    let kind = match &c.kind {
        CapKind::Bytes {
            base,
            len,
            mode,
            heap,
            fields,
            u8s,
        } => CapKind::Bytes {
            base: ren_lin(base, m),
            len: ren_lin(len, m),
            mode: *mode,
            heap: *heap,
            fields: fields.iter().map(|(k, e)| (*k, ren_lin(e, m))).collect(),
            u8s: u8s.iter().map(|(k, e)| (*k, ren_lin(e, m))).collect(),
        },
        k => k.clone(),
    };
    SigCap {
        guard: ren_formula(&c.guard, m),
        kind,
        out_fields: c
            .out_fields
            .as_ref()
            .map(|f| f.iter().map(|(k, e)| (*k, ren_lin(e, m))).collect()),
    }
}

/// A signature in another numbering.
fn rename_sig(s: &Sig, vm: &BTreeMap<crate::lin::Var, crate::lin::Var>) -> Sig {
    let m = as_lins(vm);
    let v = |x: &crate::lin::Var| *vm.get(x).unwrap_or(x);
    let mut e = s.clone();
    e.params = s.params.iter().map(v).collect();
    e.out_vars = s.out_vars.iter().map(v).collect();
    e.ins = s.ins.iter().map(|(r, l)| (*r, ren_lin(l, &m))).collect();
    e.outs = s.outs.iter().map(|(r, l)| (*r, ren_lin(l, &m))).collect();
    e.pre = s.pre.iter().map(|f| ren_formula(f, &m)).collect();
    e.post = s.post.iter().map(|f| ren_formula(f, &m)).collect();
    e.borrow = s.borrow.iter().map(|c| ren_cap(c, &m)).collect();
    e.take = s.take.iter().map(|c| ren_cap(c, &m)).collect();
    e.give = s.give.iter().map(|c| ren_cap(c, &m)).collect();
    e
}

/// The linker's split of a pc-relative offset `d` into `%pcrel_hi` (sign-extended, rounded)
/// and `%pcrel_lo` (12-bit signed): `d = (hi << 12) + lo`.
fn hi_lo(d: i128) -> (i128, i128) {
    let hi = (d + 0x800) >> 12;
    (hi, d - (hi << 12))
}

/// The data symbols' variables mapped to their linked addresses.
fn sym_addrs(
    ck: &Checker,
    image: Option<&BTreeMap<String, u64>>,
) -> BTreeMap<crate::lin::Var, Lin> {
    let Some(img) = image else {
        return BTreeMap::new();
    };
    ck.sym_vars
        .iter()
        .filter_map(|(name, v)| Some((*v, Lin::konst(*img.get(name)? as i128))))
        .collect()
}

/// A point's type with every data symbol's variable replaced by its address (with
/// `--image`): the Lean checker then finds constant offsets for accesses at `auipc`'s literal
/// addresses, so fields are read (`capSub` compares bases by entailment, and the entry
/// constraint has `ℓ_sym = address`). Expressions that would overflow are kept as they are.
fn pin_state(st: &State, m: &BTreeMap<crate::lin::Var, Lin>) -> State {
    if m.is_empty() {
        return st.clone();
    }
    let l = |e: &Lin| e.subst_all(m).unwrap_or_else(|| e.clone());
    let f = |p: &Formula| {
        p.map_lin(&mut |e| e.subst_all(m))
            .unwrap_or_else(|| p.clone())
    };
    let mut out = st.clone();
    out.regs = st.regs.iter().map(l).collect();
    out.facts = st.facts.iter().map(|(i, p)| (*i, f(p))).collect();
    out.slots = st.slots.iter().map(|(k, e)| (*k, l(e))).collect();
    for c in &mut out.caps {
        c.guard = f(&c.guard);
        if let CapKind::Bytes {
            base,
            len,
            fields,
            u8s,
            ..
        } = &mut c.kind
        {
            *base = l(base);
            *len = l(len);
            for v in fields.values_mut().chain(u8s.values_mut()) {
                *v = l(v);
            }
        }
    }
    out
}

/// `exported_sig`, with the linked addresses of the data symbols in `pre` when an image is
/// given.
pub fn exported_sig_at(s: &Sig, ck: &Checker, image: Option<&BTreeMap<String, u64>>) -> Sig {
    exported_sig_used(s, ck, image, None)
}

/// `exported_sig_at`, listing only the data symbols in `used` when it
/// is given: a signature then depends on what its function (and its callees) touch, not on
/// the file it is in.
pub fn exported_sig_used(
    s: &Sig,
    ck: &Checker,
    image: Option<&BTreeMap<String, u64>>,
    used: Option<&std::collections::BTreeSet<String>>,
) -> Sig {
    let mut e = s.clone();
    if s.syscall {
        return e;
    }
    let keep = |name: &str| used.is_none_or(|u| u.contains(name));
    for (name, v) in &ck.sym_vars {
        if !keep(name) {
            continue;
        }
        e.params.push(*v);
        let (size, align) = ck.sym_info[name];
        let l = Lin::var(*v);
        e.pre.push(Formula::Ge(l.clone()));
        e.pre.push(
            Formula::le(&l.add_const(size).unwrap(), &Lin::konst(crate::lin::TWO64)).unwrap(),
        );
        if align > 1 {
            e.pre.push(Formula::Dvd(align, l));
        }
    }
    for sd in ck.statics.iter().filter(|sd| keep(&sd.name)) {
        e.borrow.push(SigCap {
            guard: Formula::True,
            kind: CapKind::Bytes {
                base: Lin::var(sd.var),
                len: Lin::konst(sd.size),
                mode: Mode::Ro,
                heap: false,
                fields: sd.fields.clone(),
                u8s: BTreeMap::new(),
            },
            out_fields: None,
        });
    }
    e.pre.extend(sym_eqs_used(ck, image, used));
    e
}

/// The data symbols each function uses: those its own `auipc %pcrel_hi`
/// instructions name, those whose address its signature mentions, and its callees', by a
/// fixpoint over the call graph (finite: S5, no recursion; a cycle would just stop growing).
pub fn used_syms(
    prog: &Program,
    ck: &Checker,
    rep: &Report,
) -> BTreeMap<String, std::collections::BTreeSet<String>> {
    use std::collections::BTreeSet;
    let by_var: BTreeMap<crate::lin::Var, &str> =
        ck.sym_vars.iter().map(|(n, v)| (*v, n.as_str())).collect();
    let mut used: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    for (name, s) in &ck.sigs {
        let mut vs = BTreeSet::new();
        let mut lin_vars = |l: &Lin| vs.extend(l.vars());
        for (_, l) in s.ins.iter().chain(&s.outs) {
            lin_vars(l);
        }
        for c in s.borrow.iter().chain(&s.take).chain(&s.give) {
            if let CapKind::Bytes {
                base,
                len,
                fields,
                u8s,
                ..
            } = &c.kind
            {
                lin_vars(base);
                lin_vars(len);
                fields.values().chain(u8s.values()).for_each(&mut lin_vars);
            }
        }
        let mut fv = BTreeSet::new();
        for f in s.pre.iter().chain(&s.post) {
            f.vars(&mut fv);
        }
        vs.extend(fv);
        let mut u: BTreeSet<String> = vs
            .iter()
            .filter_map(|v| by_var.get(v).map(|n| n.to_string()))
            .collect();
        if let Some(fr) = rep.funcs.iter().find(|f| &f.name == name) {
            if let Some(ex) = &fr.export {
                u.extend(ex.lo_vars.iter().map(|(_, _, sym)| sym.clone()));
            }
        }
        used.insert(name.clone(), u);
    }
    loop {
        let mut changed = false;
        for name in ck.sigs.keys() {
            let add: BTreeSet<String> = checked_callees_in(prog, rep, name)
                .iter()
                .filter_map(|g| used.get(g).cloned())
                .flatten()
                .collect();
            let e = used.entry(name.clone()).or_default();
            let before = e.len();
            e.extend(add);
            changed |= e.len() != before;
        }
        if !changed {
            break;
        }
    }
    used
}

/// Word index of each instruction (a `call`/`tail` pair is two words).
fn word_index(f: &Func) -> Vec<usize> {
    let a0 = f.instrs.first().map(|p| p.addr).unwrap_or(0);
    f.instrs
        .iter()
        .map(|p| ((p.addr - a0) / 4) as usize)
        .collect()
}

pub(crate) fn lean_ident(n: &str) -> String {
    let s: String = n
        .chars()
        .map(|c| {
            if c.is_alphanumeric() || c == '_' {
                c
            } else {
                '_'
            }
        })
        .collect();
    format!("«{s}»")
}

/// A Lean module with one `Sig` per signature and one `Fn` per checked safe function.
pub fn to_lean(prog: &Program, ck: &Checker, rep: &Report, module: &str) -> String {
    to_lean_image(prog, ck, rep, module, None)
}

/// `to_lean` against a linked image: entries and callees at their linked addresses (callees
/// in other files too), and `ℓ_sym = address` in every signature's `pre` and every point's
/// facts, so `auipc`'s literal meets the data capabilities (docs/typed/checkers.md "Linked image").
pub fn to_lean_image(
    prog: &Program,
    ck: &Checker,
    rep: &Report,
    module: &str,
    image: Option<&BTreeMap<String, u64>>,
) -> String {
    to_lean_full(prog, ck, rep, module, image, None)
}

/// The functions a call instruction of `name` names.
fn callees_of(prog: &Program, name: &str, checked: Option<&crate::check::FnExport>) -> Vec<String> {
    let mut direct: Vec<_> = if let Some(checked) = checked {
        checked.reachable_calls.iter().cloned().collect()
    } else {
        prog.funcs
            .iter()
            .find(|g| g.name == name)
            .map(|g| {
                g.instrs
                    .iter()
                    .filter_map(|pi| match &pi.instr {
                        Instr::Jal {
                            target: Target::Symbol(s),
                            ..
                        }
                        | Instr::CallPair {
                            target: Target::Symbol(s),
                            ..
                        } => Some(s.clone()),
                        _ => None,
                    })
                    .collect()
            })
            .unwrap_or_default()
    };
    if let Some(indirect) = prog.indirect_callees.get(name) {
        direct.extend(indirect.iter().cloned());
    }
    direct
}

/// All syntactic direct and possible indirect callees, deduplicated.
pub fn callees_in(prog: &Program, name: &str) -> Vec<String> {
    let mut entries = callees_of(prog, name, None);
    let mut seen = std::collections::BTreeSet::new();
    entries.retain(|callee| seen.insert(callee.clone()));
    entries
}

/// Calls at checked reachable points, plus conservative indirect targets, deduplicated.
/// For a function without a successful check, keep the syntactic call set.
pub fn checked_callees_in(prog: &Program, rep: &Report, name: &str) -> Vec<String> {
    let checked = rep
        .funcs
        .iter()
        .find(|f| f.name == name)
        .and_then(|f| f.export.as_ref());
    let mut v = callees_of(prog, name, checked);
    let mut seen = std::collections::BTreeSet::new();
    v.retain(|callee| seen.insert(callee.clone()));
    v
}

/// The exported (checked) functions, each after the ones it calls (S5 order).
pub fn callee_first(prog: &Program, rep: &Report) -> Vec<String> {
    let exported: Vec<&str> = rep
        .funcs
        .iter()
        .filter(|f| f.export.is_some())
        .map(|f| f.name.as_str())
        .collect();
    let mut order: Vec<&str> = Vec::new();
    while order.len() < exported.len() {
        let next = exported.iter().find(|n| {
            !order.contains(n)
                && checked_callees_in(prog, rep, n)
                    .iter()
                    .all(|c| !exported.contains(&c.as_str()) || order.contains(&c.as_str()))
        });
        match next {
            Some(n) => order.push(n),
            // a cycle (S5 rejects it): keep the rest in file order
            None => order.extend(
                exported
                    .iter()
                    .filter(|n| !order.contains(n))
                    .collect::<Vec<_>>(),
            ),
        }
    }
    order.into_iter().map(String::from).collect()
}

/// Select the partial leaf route using the accepted subset of the checker report.
pub(crate) fn partial_leaves(
    prog: &Program,
    ck: &Checker,
    rep: &Report,
    image: &BTreeMap<String, u64>,
) -> Result<Option<Vec<String>>, String> {
    let names = callee_first(prog, rep);
    let is_partial = |name: &str| ck.sigs.get(name).is_some_and(|sig| sig.partial);
    if !names.iter().any(|name| is_partial(name)) {
        return Ok(None);
    }
    if names.iter().any(|name| !is_partial(name)) {
        return Err("mixed total and partial RV64 proof requests are unsupported".into());
    }
    for name in &names {
        let callees = checked_callees_in(prog, rep, name);
        if !callees.is_empty() {
            return Err(format!(
                "partial RV64 proof requires a leaf: {name} calls {}",
                callees.join(", ")
            ));
        }
        if !image.contains_key(name) {
            return Err(format!("{name} is absent from the linked image"));
        }
    }
    Ok(Some(names))
}

pub(crate) const SEARCH_CHECK_START: &str = "set_option maxRecDepth 100000 in\ntheorem chk_";

pub(crate) fn write_search_check(out: &mut String, id: &str) {
    let _ = writeln!(
        out,
        "{SEARCH_CHECK_START}{id} : fn_{id}.check code = true := by decide +kernel\n"
    );
}

pub(crate) fn write_partial_leaf(out: &mut String, id: &str, record: &str) {
    let _ = writeln!(
        out,
        "theorem meets_{id} (T : TokEnv) :
    MeetsP code [({record}.entry, 4 * {record}.size)] {record}.entry T {record}.sig :=
  Fn.check_soundP_leaf {record} code T chk_{id}
"
    );
}

/// Every callee of every exported function is exported too: theorem D needs no external
/// functions (`Prog.check code [] prog`).
/// The callees of the exported functions that are not exported themselves (declared by
/// signature only), when each has a signature and an address in the image; `None` when one
/// does not (theorem D is then not stated). Empty for a closed program.
pub fn externals(
    prog: &Program,
    ck: &Checker,
    rep: &Report,
    image: &BTreeMap<String, u64>,
) -> Option<Vec<String>> {
    let ex: Vec<&str> = rep
        .funcs
        .iter()
        .filter(|f| f.export.is_some())
        .map(|f| f.name.as_str())
        .collect();
    let mut out: Vec<String> = Vec::new();
    for n in &ex {
        for c in checked_callees_in(prog, rep, n) {
            if ex.contains(&c.as_str()) || out.contains(&c) {
                continue;
            }
            if !ck.sigs.contains_key(&c) || !image.contains_key(&c) {
                return None;
            }
            out.push(c);
        }
    }
    Some(out)
}

pub fn closed(prog: &Program, rep: &Report) -> bool {
    let ex: Vec<&str> = rep
        .funcs
        .iter()
        .filter(|f| f.export.is_some())
        .map(|f| f.name.as_str())
        .collect();
    !ex.is_empty()
        && ex.iter().all(|n| {
            checked_callees_in(prog, rep, n)
                .iter()
                .all(|c| ex.contains(&c.as_str()))
        })
}

/// `to_lean_image`, and with the linked `.text` (`code`) for a closed program, the program's
/// theorem: `prog_checked` (by the kernel) and `prog_meets` (theorem D, `Prog.check_sound_closed`).
/// The ledger records `proved` when this module compiles (main.rs `--prove`).
pub fn to_lean_full(
    prog: &Program,
    ck: &Checker,
    rep: &Report,
    module: &str,
    image: Option<&BTreeMap<String, u64>>,
    code: Option<&(u64, Vec<u32>)>,
) -> String {
    to_lean_text(prog, ck, rep, module, image, code, code, None)
}

/// The addresses of the data symbols the linked image's symbol table does not name
/// (assembler-local `.L` labels such as clang's constant pools), from the code itself: the
/// linked `auipc` and its `%pcrel_lo` instruction compute exactly the symbol's address.
fn recover_sym_addrs(
    prog: &Program,
    rep: &Report,
    image: &BTreeMap<String, u64>,
    text: &(u64, Vec<u32>),
) -> BTreeMap<String, u64> {
    let mut img = image.clone();
    let (base, words) = text;
    let word_at = |a: u64| -> Option<u32> {
        let off = a.checked_sub(*base)?;
        words.get((off / 4) as usize).copied()
    };
    for f in &rep.funcs {
        let Some(ex) = &f.export else { continue };
        let Some(func) = prog.funcs.iter().find(|g| g.name == f.name) else {
            continue;
        };
        let Some(entry) = image.get(&f.name).copied() else {
            continue;
        };
        let wi = word_index(func);
        for (ix, _, sym) in &ex.lo_vars {
            if img.contains_key(sym) {
                continue;
            }
            let Some(j) = func.instrs.iter().position(|pi| {
                matches!(&pi.reloc, Some(crate::asm::Reloc::PcrelLo(l)) if func.labels.get(l) == Some(ix))
            }) else {
                continue;
            };
            let pc = entry + 4 * wi[*ix] as u64;
            let (Some(wa), Some(wl)) = (word_at(pc), word_at(entry + 4 * wi[j] as u64)) else {
                continue;
            };
            let hi = (wa & 0xffff_f000) as i32 as i64;
            let lo = if wl & 0x7f == 0x23 {
                // S-type (stores)
                ((((wl as i32) >> 25) << 5) | ((wl >> 7) & 0x1f) as i32) as i64
            } else {
                ((wl as i32) >> 20) as i64
            };
            img.insert(
                sym.clone(),
                (pc as i64).wrapping_add(hi).wrapping_add(lo) as u64,
            );
        }
    }
    img
}

/// `to_lean_full` with the linked `.text` given separately (`text`, for the addresses of
/// local data symbols) from whether the program's theorem is emitted (`code`).
#[allow(clippy::too_many_arguments)]
pub fn to_lean_text(
    prog: &Program,
    ck: &Checker,
    rep: &Report,
    module: &str,
    image: Option<&BTreeMap<String, u64>>,
    code: Option<&(u64, Vec<u32>)>,
    text: Option<&(u64, Vec<u32>)>,
    sizes: Option<&BTreeMap<String, u64>>,
) -> String {
    let partial = image
        .filter(|_| code.is_some())
        .map_or(Ok(None), |img| partial_leaves(prog, ck, rep, img));
    let recovered = match (image, text) {
        (Some(img), Some(t)) => Some(recover_sym_addrs(prog, rep, img, t)),
        _ => None,
    };
    let image = recovered.as_ref().or(image);
    let pins = sym_addrs(ck, image);
    // Each signature lists only the data symbols its function uses
    let usedm = used_syms(prog, ck, rep);
    let addr_of = |name: &str, fallback: Option<u64>| -> Option<u64> {
        match image {
            Some(img) => img.get(name).copied(),
            None => fallback,
        }
    };
    let mut o = String::new();
    let _ = writeln!(
        o,
        "-- Generated by nocompiler-typed (docs/typed/checkers.md). Hints only: the Lean checker"
    );
    let _ = writeln!(
        o,
        "-- re-checks everything against the decoded image. Do not edit."
    );
    // theorem D (or its relative form, P9) needs Sound.Prog
    let with_thm = code.is_some()
        && partial.is_ok()
        && image.is_some_and(|img| externals(prog, ck, rep, img).is_some());
    let _ = writeln!(
        o,
        "import {}\n",
        if with_thm {
            "NoCompiler.Typed.Sound.Prog"
        } else if image.is_some() {
            // `def prog` below, for `Prog.check`
            "NoCompiler.Typed.Prog"
        } else {
            "NoCompiler.Typed.Check"
        }
    );
    let _ = writeln!(o, "namespace {module}\nopen NoCompiler NoCompiler.Typed\n");
    for (name, s) in &ck.sigs {
        let _ = writeln!(
            o,
            "/-- `{name}` ({:?}{}) -/",
            s.kind,
            if s.partial { ", partial" } else { "" }
        );
        let _ = writeln!(
            o,
            "def sig_{} : Sig :=\n  {}\n",
            lean_ident(name).trim_matches(['«', '»']),
            {
                let es = exported_sig_used(s, ck, image, usedm.get(name));
                lean_sig(&rename_sig(&es, &canon(&es, 0)))
            }
        );
    }
    for f in &rep.funcs {
        let Some(ex) = &f.export else { continue };
        let Some(func) = prog.funcs.iter().find(|g| g.name == f.name) else {
            continue;
        };
        let wi = word_index(func);
        let size = func
            .instrs
            .last()
            .map(|p| wi[wi.len() - 1] + p.instr.words())
            .unwrap_or(0);
        let n = lean_ident(&f.name).trim_matches(['«', '»']).to_string();
        // the record in the signature's canonical numbering
        let fused = usedm.get(&f.name);
        let vm = ck
            .sigs
            .get(&f.name)
            .map(|g| canon(&exported_sig_used(g, ck, image, fused), ex.fresh))
            .unwrap_or_default();
        let lm = as_lins(&vm);
        let vv = |x: &crate::lin::Var| vm.get(x).unwrap_or(x).0;
        let feqs: Vec<Formula> = sym_eqs_used(ck, image, fused)
            .iter()
            .map(|f| ren_formula(f, &lm))
            .collect();
        // the data symbols this function does not use: their capabilities and facts go
        let n_own = ex.borrow_ids.len().saturating_sub(ck.statics.len());
        let unused = |name: &str| fused.is_some_and(|u| !u.contains(name));
        let drop_ids: Vec<u32> = ck
            .statics
            .iter()
            .enumerate()
            .filter(|(_, sd)| unused(&sd.name))
            .filter_map(|(i, _)| ex.borrow_ids.get(n_own + i).copied())
            .collect();
        let drop_vars: std::collections::BTreeSet<crate::lin::Var> = ck
            .sym_vars
            .iter()
            .filter(|(n, _)| unused(n))
            .map(|(_, v)| *v)
            .collect();
        let mut bids: Vec<u32> = ex
            .borrow_ids
            .iter()
            .copied()
            .filter(|i| !drop_ids.contains(i))
            .collect();
        // The exported signature orders its implicit static borrows before
        // the takes. Entry-state IDs allocate explicit borrows, then takes,
        // then statics, so append the take IDs in signature order.
        if let Some(sig) = ck.sigs.get(&f.name) {
            bids.extend((0..sig.take.len()).map(|index| (n_own + index + 1) as u32));
        }
        let trim = |st: &State| -> State {
            let mut t = st.clone();
            t.caps.retain(|c| !drop_ids.contains(&c.id));
            t.facts.retain(|(_, f)| {
                let mut vs = std::collections::BTreeSet::new();
                f.vars(&mut vs);
                vs.is_disjoint(&drop_vars)
            });
            t
        };
        // the point types go in their own defs, inserted here once they are known (T: one
        // long `types := [...]` literal elaborates slowly and overflows the recursion depth)
        let fn_start = o.len();
        let _ = writeln!(
            o,
            "/-- `{}`: section {} offset {:#x} (entry is the symbol's address in the image) -/",
            f.name, func.section, func.instrs[0].addr
        );
        let _ = writeln!(o, "def fn_{n} : Fn where");
        let _ = writeln!(o, "  sig := sig_{n}");
        let entry = addr_of(&f.name, Some(func.instrs[0].addr)).unwrap_or(func.instrs[0].addr);
        let _ = writeln!(o, "  entry := {entry:#x}");
        let _ = writeln!(o, "  size := {size}");
        let rv: Vec<String> = ex
            .reg_var
            .iter()
            .map(|(r, v)| format!("({}, {})", r.0, vv(v)))
            .collect();
        let _ = writeln!(o, "  regVar := [{}]", rv.join(", "));
        if let Some(fr) = ck.sigs.get(&f.name).and_then(|g| g.frame.as_ref()) {
            let slots: Vec<String> = fr.slots.iter().map(|k| k.to_string()).collect();
            let addr: Vec<String> = fr.addr.iter().map(|(o, l)| format!("({o}, {l})")).collect();
            let _ = writeln!(
                o,
                "  frame := some {{ size := {}, slots := [{}], addr := [{}] }}",
                fr.size,
                slots.join(", "),
                addr.join(", ")
            );
        }
        // callees (T's ask 6): each called function's entry address in the image with the
        // signature it is called at; only callees in the same file and section have a known
        // address before linking (docs/typed/checkers.md)
        // a callee called directly only at points the check never reached (a refuted branch's
        // `call abort`, no state there) is left out: the Lean checker only checks reached points
        let indirect = prog.indirect_callees.get(&func.name);
        let called_at_reached = |s: &str| {
            indirect.is_some_and(|v| v.iter().any(|c| c == s))
                || ex.snapshots.iter().any(|&(i, _)| {
                    matches!(&func.instrs[i].instr,
                        Instr::Jal { target: Target::Symbol(t), .. }
                        | Instr::CallPair { target: Target::Symbol(t), .. } if t == s)
                })
        };
        let mut callees: Vec<String> = Vec::new();
        for s in checked_callees_in(prog, rep, &func.name) {
            if !ck.sigs.contains_key(&s) {
                continue;
            }
            if !called_at_reached(&s) {
                continue;
            }
            let local = prog
                .funcs
                .iter()
                .find(|g| g.name == s && g.section == func.section && !g.instrs.is_empty())
                .map(|g| g.instrs[0].addr);
            let Some(a) = addr_of(&s, local) else {
                continue;
            };
            let c = format!("({a:#x}, sig_{})", lean_ident(&s).trim_matches(['«', '»']));
            if !callees.contains(&c) {
                callees.push(c);
            }
        }
        if !callees.is_empty() {
            let _ = writeln!(o, "  callees := [{}]", callees.join(", "));
        }
        // a permutation of all word indices: the checking order, then the rest (unreached
        // points, second words of call pairs) in address order
        // a call pair's second word comes right after its first (one step in the order)
        let mut tw: Vec<usize> = Vec::new();
        for i in &ex.tau {
            tw.push(wi[*i]);
            if matches!(func.instrs[*i].instr, Instr::CallPair { .. }) {
                tw.push(wi[*i] + 1);
            }
        }
        for w in 0..size {
            if !tw.contains(&w) {
                tw.push(w);
            }
        }
        let tau: Vec<String> = tw.iter().map(|w| w.to_string()).collect();
        let _ = writeln!(o, "  tau := [{}]", tau.join(", "));
        // sorted by the head's position in τ (Lean's `Fn.pos`): structOk wants them in that order
        let pos = |w: usize| tw.iter().position(|&x| x == w).unwrap_or(w);
        let mut lps: Vec<_> = ex.loops.iter().collect();
        lps.sort_by_key(|(h, _, _, _)| pos(wi[*h]));
        let loops: Vec<String> = lps
            .into_iter()
            .map(|(h, l, vs, m)| {
                format!(
                    "{{ head := {}, last := {}, vars := [{}], meas := {} }}",
                    wi[*h],
                    wi[*l],
                    vs.iter()
                        .map(|v| vv(v).to_string())
                        .collect::<Vec<_>>()
                        .join(", "),
                    lean_lin(&ren_lin(&m.clone().unwrap_or_default(), &lm))
                )
            })
            .collect();
        let _ = writeln!(o, "  loops := [{}]", loops.join(", "));
        if !ex.xor_bits.is_empty() {
            let kb: Vec<String> = ex.xor_bits.iter().map(|k| k.to_string()).collect();
            let _ = writeln!(o, "  xorBits := [{}]", kb.join(", "));
        }
        if !ex.or_add_bits.is_empty() {
            let kb: Vec<String> = ex.or_add_bits.iter().map(|k| k.to_string()).collect();
            let _ = writeln!(o, "  orAddBits := [{}]", kb.join(", "));
        }
        // with --image: each auipc %pcrel_hi's L is the linker's %pcrel_lo value, so the
        // register is the exact literal pc + (hi << 12) the Lean checker computes (T's ask b)
        let mut fpins = pins.clone();
        if let Some(img) = image {
            for (ix, l, sym) in &ex.lo_vars {
                if let Some(s_addr) = img.get(sym) {
                    let pc = entry as i128 + 4 * wi[*ix] as i128;
                    let (_, lo) = hi_lo(*s_addr as i128 - pc);
                    fpins.insert(*l, Lin::konst(lo));
                }
            }
        }
        // the pins first (on the old variables), the renumbering for the rest
        let comp: BTreeMap<crate::lin::Var, Lin> = vm
            .iter()
            .map(|(old, new)| {
                (
                    *old,
                    fpins.get(old).cloned().unwrap_or_else(|| Lin::var(*new)),
                )
            })
            .collect();
        // xor then mask: `2^k ∣ x ⇔ 2^k ∣ a − b` at each point where x = a xor b and its
        // operands are live, for the widths the Lean checker's xor rule writes (`xorBits`)
        let with_xor = |st: &State| -> State {
            let mut t = st.clone();
            let mut live = std::collections::BTreeSet::new();
            for r in &t.regs {
                live.extend(r.vars());
            }
            for (_, f) in &t.facts {
                f.vars(&mut live);
            }
            for (v, a, b) in &ex.xor_defs {
                let ok = live.contains(v) && a.vars().chain(b.vars()).all(|y| live.contains(&y));
                let Some(d) = a.sub(b).filter(|_| ok) else {
                    continue;
                };
                for k in &ex.xor_bits {
                    let m = 1i128 << k;
                    let x = Lin::var(*v);
                    t.facts.push((
                        u32::MAX,
                        Formula::or(vec![
                            Formula::and(vec![
                                Formula::Dvd(m, x.clone()),
                                Formula::Dvd(m, d.clone()),
                            ]),
                            Formula::and(vec![
                                Formula::negate(Formula::Dvd(m, x)),
                                Formula::negate(Formula::Dvd(m, d.clone())),
                            ]),
                        ]),
                    ));
                }
            }
            // or then mask: `2^k ∣ x ⇔ 2^k ∣ a ∧ 2^k ∣ b`, in the Lean or rule's form
            for (v, a, b) in &ex.or_defs {
                if !(live.contains(v) && a.vars().chain(b.vars()).all(|y| live.contains(&y))) {
                    continue;
                }
                for k in &ex.xor_bits {
                    let m = 1i128 << k;
                    let x = Formula::Dvd(m, Lin::var(*v));
                    let both =
                        Formula::And(vec![Formula::Dvd(m, a.clone()), Formula::Dvd(m, b.clone())]);
                    t.facts.push((
                        u32::MAX,
                        Formula::Or(vec![
                            Formula::And(vec![x.clone(), both.clone()]),
                            Formula::And(vec![
                                Formula::Not(Box::new(x)),
                                Formula::Not(Box::new(both)),
                            ]),
                        ]),
                    ));
                }
            }
            t
        };
        let mut types: Vec<(usize, String)> = Vec::new();
        for (ix, st) in &ex.snapshots {
            let pst = pin_state(
                &with_xor(&trim(st)),
                if vm.is_empty() { &fpins } else { &comp },
            );
            types.push((wi[*ix], lean_sty(&pst, &bids, &feqs)));
            // a call pair is two words: the second one's type is the first one's with the
            // temporary holding auipc's exact value (T's ask a)
            if let Instr::CallPair {
                tmp,
                target: Target::Symbol(g),
                ..
            } = &func.instrs[*ix].instr
            {
                let local = prog
                    .funcs
                    .iter()
                    .find(|h| &h.name == g && h.section == func.section && !h.instrs.is_empty())
                    .map(|h| h.instrs[0].addr);
                if let Some(ga) = addr_of(g, local) {
                    let pc = entry as i128 + 4 * wi[*ix] as i128;
                    let (hi, _) = hi_lo(ga as i128 - pc);
                    let lit = (pc + (hi << 12)).rem_euclid(1i128 << 64);
                    let mut st2 = pst.clone();
                    st2.regs[tmp.0 as usize] = Lin::konst(lit);
                    types.push((wi[*ix] + 1, lean_sty(&st2, &bids, &feqs)));
                }
            }
        }
        let mut defs = String::new();
        for (w, t) in &types {
            let _ = writeln!(defs, "def ty_{n}_{w} : STy := {t}\n");
        }
        o.insert_str(fn_start, &defs);
        let refs: Vec<String> = types
            .iter()
            .map(|(w, _)| format!("({w}, ty_{n}_{w})"))
            .collect();
        let _ = writeln!(o, "  types := [{}]", refs.join(", "));
        // the renumbering is a bijection of [0, vm.len()), which may exceed ex.fresh
        let _ = writeln!(o, "  fresh := {}\n", ex.fresh.max(vm.len() as u32));
        // θ per edge into an annotated point: (source word or none for the entry, target
        // word, [(variable, expression)]) — a hint, re-checked (docs/typed/checkers.md)
        let th: Vec<String> = ex
            .thetas
            .iter()
            .map(|(src, t, m)| {
                let src = if *src == usize::MAX {
                    "none".to_string()
                } else {
                    format!("some {}", wi[*src])
                };
                let b: Vec<String> = m
                    .iter()
                    .map(|(v, e)| format!("({}, {})", vv(v), lean_lin(&ren_lin(e, &lm))))
                    .collect();
                format!("({src}, {}, [{}])", wi[*t], b.join(", "))
            })
            .collect();
        let _ = writeln!(
            o,
            "def theta_{n} : List (Option Nat × Nat × List (Var × IExpr)) := [\n  {}]\n",
            th.join(",\n  ")
        );
    }
    // theorem D (T's ask 8): the exported functions, each after the ones it calls (S5); none
    // when nothing was checked (an empty program is trivially well-typed and says nothing)
    let order = callee_first(prog, rep);
    if let (Some(img), false) = (image, order.is_empty()) {
        let names: Vec<String> = order
            .iter()
            .map(|n| format!("fn_{}", lean_ident(n).trim_matches(['«', '»'])))
            .collect();
        let _ = writeln!(o, "/-- Callee-first (S5): `Prog.check code [] prog`. -/");
        let _ = writeln!(o, "def prog : List Fn := [{}]\n", names.join(", "));
        let ext = externals(prog, ck, rep, img);
        if let (true, Some((base, words)), Some(ext)) = (with_thm, code, ext) {
            // the ledger's evidence (theorem D): the linked image and the program's theorem
            let (proof_base, proof_words) = if words.len() > 512 {
                proof_code_range(prog, &order, &ext, img, sizes, *base, words)
                    .unwrap_or((*base, words))
            } else {
                (*base, words.as_slice())
            };
            write_linked_code(&mut o, proof_base, proof_words);
            // the external callees: each at its address, with its signature and its code
            // range in the image (its symbol's size, at least one word)
            let entries: Vec<String> = ext
                .iter()
                .map(|g| {
                    let a = img[g];
                    let size = sizes.and_then(|z| z.get(g)).copied().unwrap_or(0).max(4);
                    format!(
                        "(0x{a:x}#64, sig_{}, [(0x{a:x}#64, {size})])",
                        lean_ident(g).trim_matches(['«', '»'])
                    )
                })
                .collect();
            let env = if ext.is_empty() {
                "[]".to_string()
            } else {
                "ext".to_string()
            };
            if !ext.is_empty() {
                let _ = writeln!(
                    o,
                    "/-- The callees declared here by signature only, assumed to meet them. -/\ndef ext : Env := [{}]\n",
                    entries.join(", ")
                );
            }
            // one kernel check per function (each needs a few GB), then the program's
            for n in &names {
                write_search_check(&mut o, n.trim_start_matches("fn_"));
            }
            if let Ok(Some(leaves)) = &partial {
                for name in leaves {
                    let id = lean_ident(name);
                    let id = id.trim_matches(['«', '»']);
                    write_partial_leaf(&mut o, id, &format!("fn_{id}"));
                }
                let _ = writeln!(o, "end {module}");
                return o;
            }
            let chks: Vec<String> = names
                .iter()
                .map(|n| format!("chk_{}", n.trim_start_matches("fn_")))
                .collect();
            let _ = writeln!(
                o,
                "set_option maxRecDepth 100000 in\n/-- Theorem D's check, by the kernel. -/\ntheorem prog_checked : Prog.check code {env} prog = true := by\n  simp only [prog, Prog.check, {}, Bool.true_and]\n  decide +kernel\n",
                chks.join(", ")
            );
            if !ext.is_empty() {
                let _ = writeln!(
                    o,
                    "/-- Every function of the program meets its signature, if the external callees meet theirs. -/\ntheorem prog_meets_rel (T : TokEnv) (hE : ∀ e ∈ ext, Meets code e.2.2 e.1 T e.2.1) :\n    ∀ e ∈ Prog.env ext prog, Meets code e.2.2 e.1 T e.2.1 :=\n  Prog.check_sound prog ext hE prog_checked\n"
                );
                let _ = writeln!(o, "end {module}");
                return o;
            }
            let _ = writeln!(
                o,
                "/-- Every function of the program meets its signature (⟦σ⟧, total), for every meaning of tokens. -/"
            );
            let _ = writeln!(
                o,
                "theorem prog_meets (T : TokEnv) :\n    ∀ e ∈ Prog.env [] prog, Meets code e.2.2 e.1 T e.2.1 :=\n  Prog.check_sound_closed prog_checked\n"
            );
        }
    }
    let _ = writeln!(o, "end {module}");
    o
}

/// `link --prove`: one Lean module over several
/// files, for theorem D of the whole linked program. Each file's record goes in its own
/// namespace (without `code`, `ext` or its own `prog`); then the namespaces are opened, the
/// linked `.text` is `code`, and `prog` lists every exported function callee-first across files.
/// A callee declared in one file and defined in another is the same entry in `Prog.check`'s
/// environment: its signatures must be equal, which the canonical form gives.
/// `Err` when a file is rejected or a callee is defined nowhere.
#[allow(clippy::type_complexity)]
pub fn to_lean_linked(
    files: &[(String, Program, Checker, Report)],
    image: &BTreeMap<String, u64>,
    text: &(u64, Vec<u32>),
    sizes: Option<&BTreeMap<String, u64>>,
) -> Result<String, String> {
    let mut bodies = Vec::new();
    let mut modules = Vec::new();
    // (name, callees) of every exported function, each file's callee-first order
    let mut fns: Vec<(String, Vec<String>)> = Vec::new();
    for (path, prog, ck, rep) in files {
        if !rep.ok() {
            return Err(format!("{path}: rejected by the checker"));
        }
        let stem = std::path::Path::new(path)
            .file_stem()
            .and_then(|s| s.to_str())
            .unwrap_or("f");
        let id: String = stem
            .chars()
            .map(|c| if c.is_alphanumeric() { c } else { '_' })
            .collect();
        let module = format!("NoCompiler.Typed.Export.{id}");
        let t = to_lean_text(prog, ck, rep, &module, Some(image), None, Some(text), sizes);
        // drop the import (one for the whole module) and the file's own `prog`
        let mut keep = Vec::new();
        let mut skip_prog = false;
        for line in t.lines() {
            if line.starts_with("import ") {
                continue;
            }
            if line.starts_with("/-- Callee-first (S5)") {
                skip_prog = true;
                continue;
            }
            if skip_prog && line.starts_with("def prog : List Fn") {
                skip_prog = false;
                continue;
            }
            keep.push(line);
        }
        bodies.push(keep.join("\n"));
        modules.push(module);
        for n in callee_first(prog, rep) {
            fns.push((n.clone(), checked_callees_in(prog, rep, &n)));
        }
    }
    // callee-first across files
    let defined: Vec<String> = fns.iter().map(|(n, _)| n.clone()).collect();
    let mut order: Vec<String> = Vec::new();
    while order.len() < fns.len() {
        let before = order.len();
        for (n, cs) in &fns {
            if order.contains(n) {
                continue;
            }
            if let Some(c) = cs.iter().find(|c| !defined.contains(c)) {
                return Err(format!("{n} calls {c}, which no file defines"));
            }
            if cs.iter().all(|c| order.contains(c) || c == n) {
                order.push(n.clone());
            }
        }
        if order.len() == before {
            return Err("the calls between the files form a cycle (S5)".to_string());
        }
    }
    let mut o = String::new();
    let _ = writeln!(
        o,
        "-- Generated by nocompiler-typed link --prove (docs/typed/checkers.md \"Linked programs\").\nimport NoCompiler.Typed.Sound.Prog\n"
    );
    for b in &bodies {
        let _ = writeln!(o, "{b}\n");
    }
    let _ = writeln!(
        o,
        "open {}\nopen NoCompiler NoCompiler.Typed\n",
        modules.join(" ")
    );
    let (base, words) = text;
    write_linked_code(&mut o, *base, words);
    let names: Vec<String> = order
        .iter()
        .map(|n| format!("fn_{}", lean_ident(n).trim_matches(['«', '»'])))
        .collect();
    let _ = writeln!(
        o,
        "/-- Every function of the linked files, callee-first (S5). -/\ndef prog : List Fn := [{}]\n",
        names.join(", ")
    );
    Ok(o)
}

/// A program proof only fetches instructions in the exported function
/// domains and the explicitly assumed external domains.
/// Keep the exact linked bytes and addresses for a contiguous span covering
/// those domains so large unrelated runtime code does not enter the kernel.
fn proof_code_range<'a>(
    prog: &Program,
    order: &[String],
    external: &[String],
    image: &BTreeMap<String, u64>,
    sizes: Option<&BTreeMap<String, u64>>,
    base: u64,
    words: &'a [u32],
) -> Option<(u64, &'a [u32])> {
    let mut start = words.len();
    let mut end = 0;
    for name in order {
        let entry = *image.get(name)?;
        let offset = entry.checked_sub(base)?;
        if offset % 4 != 0 {
            return None;
        }
        let first = usize::try_from(offset / 4).ok()?;
        let function = prog.funcs.iter().find(|function| function.name == *name)?;
        let count = function
            .instrs
            .iter()
            .try_fold(0usize, |count, instruction| {
                count.checked_add(instruction.instr.words())
            })?;
        start = start.min(first);
        end = end.max(first.checked_add(count)?);
    }
    // an external callee only has to lie inside the kept words: its entry may be
    // halfword aligned (compressed code), so keep the words that cover its bytes
    for name in external {
        let offset = image.get(name)?.checked_sub(base)?;
        let bytes = sizes
            .and_then(|map| map.get(name))
            .copied()
            .unwrap_or(0)
            .max(4);
        let first = usize::try_from(offset / 4).ok()?;
        let last = usize::try_from(offset.checked_add(bytes)?.div_ceil(4)).ok()?;
        start = start.min(first);
        end = end.max(last);
    }
    let kept = words.get(start..end)?;
    Some((
        base.checked_add(u64::try_from(start).ok()?.checked_mul(4)?)?,
        kept,
    ))
}

/// Split the literal into declarations so Lean elaborates each chunk within
/// its normal resource limits, even when a linked dependency is large.
///
/// The chunks are lists joined by `List.append` and wrapped by `Array.mk`.
/// The kernel reduces `Code.fetch` in every instruction theorem. `Array.append`
/// and `List.toArray` push one word at a time, so each fetch rebuilt the whole
/// image quadratically (several GiB for a 1268-word image); `List.append` is linear.
fn write_linked_code(out: &mut String, base: u64, words: &[u32]) {
    let mut chunks = Vec::new();
    for (index, words) in words.chunks(512).enumerate() {
        let name = format!("linkedCodeWords{index}");
        let values: Vec<_> = words
            .iter()
            .map(|word| format!("0x{word:08x}#32"))
            .collect();
        let _ = writeln!(
            out,
            "private def {name} : List (BitVec 32) := [{}]",
            values.join(", ")
        );
        chunks.push(name);
    }
    // the chunks are lists, joined under the constructor: a kernel check reads a word by
    // walking the list to it (`Code.instrK`), and `++` of lists unfolds lazily, while
    // `Array.append` would build the whole image
    let image = if chunks.is_empty() {
        "#[]".into()
    } else {
        format!("Array.mk ({})", chunks.join(" ++ "))
    };
    let _ = writeln!(
        out,
        "/-- Machine words from the linked `.text` at their original addresses. -/\ndef code : Code := ⟨0x{base:x}#64, {image}⟩\n"
    );
}

// ---------------------------------------------------------------- JSON

fn j_lin(e: &Lin) -> Value {
    json!({"const": e.konst.to_string(), "terms": e.terms.iter().map(|(v, c)| json!([c.to_string(), v.0])).collect::<Vec<_>>()})
}

fn j_formula(f: &Formula) -> Value {
    match f {
        Formula::True => json!("tt"),
        Formula::False => json!("ff"),
        Formula::Ge(e) => json!({"le": [j_lin(&Lin::default()), j_lin(e)]}),
        Formula::Eq(e) => json!({"eq": [j_lin(e), j_lin(&Lin::default())]}),
        Formula::Dvd(c, e) => json!({"dvd": [c.to_string(), j_lin(e)]}),
        Formula::And(v) => json!({"and": v.iter().map(j_formula).collect::<Vec<_>>()}),
        Formula::Or(v) => json!({"or": v.iter().map(j_formula).collect::<Vec<_>>()}),
        Formula::Not(g) => json!({"not": j_formula(g)}),
    }
}

fn j_kind(k: &CapKind) -> Value {
    match k {
        CapKind::Token(t) => json!({"token": t}),
        CapKind::Bytes {
            base,
            len,
            mode,
            heap,
            fields,
            u8s,
        } => json!({"bytes": {
            "base": j_lin(base), "len": j_lin(len), "mode": if *mode == Mode::Rw { "rw" } else { "ro" }, "heap": heap,
            "fields": fields.iter().map(|(k, e)| json!({"off": k.to_string(), "ty": j_lin(e)})).collect::<Vec<_>>(),
            "u8": u8s.iter().map(|(k, e)| json!({"off": k.to_string(), "ty": j_lin(e)})).collect::<Vec<_>>(),
        }}),
    }
}

fn j_regs(v: &[(Reg, Lin)]) -> Value {
    json!(
        v.iter()
            .map(|(r, e)| json!([r.0, j_lin(e)]))
            .collect::<Vec<_>>()
    )
}

fn j_sig(s: &Sig) -> Value {
    let cap = |c: &SigCap| json!({"guard": j_formula(&c.guard), "kind": j_kind(&c.kind)});
    json!({
        "kind": format!("{:?}", s.kind).to_lowercase(),
        "partial": s.partial,
        "params": s.params.iter().map(|v| v.0).collect::<Vec<_>>(),
        "inRegs": j_regs(&s.ins),
        "borrow": s.borrow.iter().map(|b| json!({"cap": cap(b), "outFields": b.exit_fields().iter().map(|(k, e)| json!({"off": k.to_string(), "ty": j_lin(e)})).collect::<Vec<_>>()})).collect::<Vec<_>>(),
        "take": s.take.iter().map(cap).collect::<Vec<_>>(),
        "pre": j_formula(&conj(&s.pre)),
        "outVars": s.out_vars.iter().map(|v| v.0).collect::<Vec<_>>(),
        "outRegs": j_regs(&s.outs),
        "give": s.give.iter().map(cap).collect::<Vec<_>>(),
        "post": j_formula(&conj(&s.post)),
        "stack": s.stack.to_string(),
        "frame": s.frame.as_ref().map(|f| json!({"size": f.size.to_string(), "slots": f.slots.iter().map(|k| k.to_string()).collect::<Vec<_>>(), "addr": f.addr.iter().map(|(o, l)| json!([o.to_string(), l.to_string()])).collect::<Vec<_>>()})),
    })
}

fn j_state(st: &State, ex: &FnExport, extra: &[Formula]) -> Value {
    let regs: Vec<(Reg, Lin)> = Reg::all()
        .skip(1)
        .map(|r| (r, st.regs[r.0 as usize].clone()))
        .collect();
    json!({
        "regs": j_regs(&regs),
        "facts": st.facts.iter().map(|(_, f)| j_formula(f)).chain(extra.iter().map(j_formula)).collect::<Vec<_>>(),
        "slots": st.slots.iter().map(|(k, e)| json!([k.to_string(), j_lin(e)])).collect::<Vec<_>>(),
        "caps": st.caps.iter().map(|c| json!({"id": c.id, "guard": j_formula(&c.guard), "kind": j_kind(&c.kind),
            "origin": ex.borrow_ids.iter().position(|i| *i == c.id)})).collect::<Vec<_>>(),
        "depth": st.extra.depth.to_string(),
    })
}

/// The same content as JSON. Integers that may exceed 2^53 are strings.
pub fn to_json(prog: &Program, ck: &Checker, rep: &Report) -> Value {
    to_json_image(prog, ck, rep, None)
}

/// `to_json` against a linked image, as `to_lean_image`: `entry` (the linked address, or
/// null), `ℓ_sym = address` in the signatures and every point's facts.
pub fn to_json_image(
    prog: &Program,
    ck: &Checker,
    rep: &Report,
    image: Option<&BTreeMap<String, u64>>,
) -> Value {
    let eqs = sym_eqs(ck, image);
    let names: Vec<Value> = (0..ck.names.len())
        .map(|i| json!(ck.names.name(crate::lin::Var(i as u32))))
        .collect();
    let sigs: serde_json::Map<String, Value> = ck
        .sigs
        .iter()
        .map(|(n, s)| (n.clone(), j_sig(&exported_sig_at(s, ck, image))))
        .collect();
    let mut fns = Vec::new();
    for f in &rep.funcs {
        let Some(ex) = &f.export else { continue };
        let Some(func) = prog.funcs.iter().find(|g| g.name == f.name) else {
            continue;
        };
        let wi = word_index(func);
        fns.push(json!({
            "name": f.name,
            "section": func.section,
            "offset": func.instrs[0].addr,
            "entry": image.and_then(|img| img.get(&f.name)),
            "words": func.instrs.iter().map(|p| p.instr.words()).sum::<usize>(),
            "regVar": ex.reg_var.iter().map(|(r, v)| json!([r.0, v.0])).collect::<Vec<_>>(),
            "loops": ex.loops.iter().map(|(h, l, vs, m)| json!({"head": wi[*h], "last": wi[*l], "vars": vs.iter().map(|v| v.0).collect::<Vec<_>>(), "meas": m.as_ref().map(j_lin)})).collect::<Vec<_>>(),
            "types": ex.snapshots.iter().map(|(ix, st)| json!([wi[*ix], j_state(st, ex, &eqs)])).collect::<Vec<_>>(),
            "thetas": ex.thetas.iter().map(|(src, t, m)| json!({
                "from": if *src == usize::MAX { Value::Null } else { json!(wi[*src]) },
                "to": wi[*t],
                "theta": m.iter().map(|(v, e)| json!([v.0, j_lin(e)])).collect::<Vec<_>>(),
            })).collect::<Vec<_>>(),
            "tau": ex.tau.iter().flat_map(|i| {
                let pair = matches!(func.instrs[*i].instr, Instr::CallPair { .. });
                std::iter::once(wi[*i]).chain(pair.then_some(wi[*i] + 1))
            }).collect::<Vec<_>>(),
            "fresh": ex.fresh,
        }));
    }
    json!({"format": "nocompiler-typed export v0", "names": names, "sigs": sigs, "functions": fns})
}

#[cfg(test)]
mod tests {
    use super::hi_lo;

    /// The linker's %pcrel_hi/%pcrel_lo split: recombines, `lo` is a 12-bit signed immediate.
    #[test]
    fn hi_lo_splits_like_the_linker() {
        let mut d: i128 = -(1 << 31);
        while d < (1 << 31) - 1 {
            for e in [d, d + 0x7ff, d + 0x800, d + 0x801, -d - 1] {
                let (hi, lo) = hi_lo(e);
                assert_eq!((hi << 12) + lo, e, "d = {e}");
                assert!((-2048..2048).contains(&lo), "d = {e}: lo = {lo}");
            }
            d += 0x12345;
        }
    }
}
