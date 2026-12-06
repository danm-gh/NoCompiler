//! The statement audit (docs/audit/statements.md).
//!
//! `docs/audit/statements.toml` lists every public end-to-end theorem with each of its
//! hypotheses: name, category, where it comes from, and its Lean type. The audit reads the
//! statements Lean actually elaborated (`lean/scripts/statements.lean`) and fails when
//!
//! * a listed theorem is missing, or its hypotheses (names, order, types) differ from the file;
//! * a hypothesis is in a forbidden category (a property the checker should establish, or a
//!   restatement of the conclusion), or in no known category;
//! * a `certificate-check` hypothesis is not a Boolean check (`… = true`);
//! * a hypothesis is literally the conclusion, or one of its top-level conjuncts not marked as
//!   handed on (`passthrough`);
//! * a hypothesis's type is headed by a constant the policy marks checker-internal;
//! * a generated theorem's statement in its checked-in instance differs from the generator's
//!   template (the instance would no longer witness what the tool emits).
//!
//! The comparison takes the Lean output as data, so it is tested without Lean.

use serde::Deserialize;
use std::collections::BTreeMap;
use std::path::Path;

/// Hypothesis categories (plan v4 §1 rule 6). The first four are allowed.
pub const ALLOWED: &[(&str, &str)] = &[
    (
        "input-contract",
        "public input contract: what the caller must meet (entry state, signature precondition)",
    ),
    (
        "environment",
        "explicit environment assumption (syscall model, coupled inputs)",
    ),
    ("l2-relocation", "L2 run-time relocation assumption, stated"),
    (
        "certificate-check",
        "a Boolean check of a certificate (`… = true`), discharged by `decide` when the theorem is instantiated",
    ),
];

pub const FORBIDDEN: &[(&str, &str)] = &[
    (
        "forbidden-checker-internal",
        "a property the checker is supposed to establish, left as a hypothesis",
    ),
    (
        "forbidden-restated-conclusion",
        "a restatement of the conclusion",
    ),
];

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct File {
    #[serde(default)]
    pub policy: Policy,
    #[serde(default, rename = "theorem")]
    pub theorems: Vec<Theorem>,
}

#[derive(Debug, Default, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Policy {
    /// Head constants of properties a checker establishes (`PartialEquiv`, `Exec`, …): a
    /// hypothesis headed by one of them is checker-internal whatever its listed category.
    #[serde(default)]
    pub checker_internal_heads: Vec<String>,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Theorem {
    /// Full Lean name.
    pub name: String,
    /// The Lean module that declares it (imported by the audit).
    pub module: String,
    /// What the theorem is: who emits it, which guarantee level.
    pub about: String,
    /// For a theorem the CLI generates per input: the generator source file whose template must
    /// produce the same statement as the checked-in instance in `module`.
    #[serde(default)]
    pub template: Option<String>,
    #[serde(default, rename = "hypothesis")]
    pub hypotheses: Vec<Hypothesis>,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Hypothesis {
    pub name: String,
    pub category: String,
    /// Where it comes from: the caller, the environment, or the certificate that discharges it.
    pub source: String,
    /// The Lean type, pretty-printed with full names (whitespace is not significant).
    #[serde(rename = "type")]
    pub ty: String,
    /// The hypothesis is also a conjunct of the conclusion, handed on to the caller unchanged:
    /// that conjunct is not something the theorem establishes. Never allowed for the whole
    /// conclusion.
    #[serde(default)]
    pub passthrough: bool,
}

/// One statement as `lean/scripts/statements.lean` prints it.
#[derive(Debug, Deserialize)]
pub struct Statement {
    pub name: String,
    #[serde(default)]
    pub missing: bool,
    #[serde(default)]
    pub binders: Vec<Binder>,
    #[serde(default)]
    pub conclusion: String,
    #[serde(default)]
    pub conjuncts: Vec<String>,
}

#[derive(Debug, Deserialize)]
pub struct Binder {
    pub name: String,
    pub binder: String,
    pub prop: bool,
    /// `b = true` with `b : Bool`.
    #[serde(default)]
    pub bool_check: bool,
    pub head: Option<String>,
    #[serde(rename = "type")]
    pub ty: String,
}

pub fn parse_file(text: &str) -> Result<File, String> {
    toml::from_str(text).map_err(|e| e.to_string())
}

/// Parses the JSON lines of `statements.lean`.
pub fn parse_statements(text: &str) -> Result<BTreeMap<String, Statement>, String> {
    let mut out = BTreeMap::new();
    for line in text.lines().filter(|l| l.starts_with('{')) {
        let s: Statement = serde_json::from_str(line).map_err(|e| format!("{e}: {line}"))?;
        out.insert(s.name.clone(), s);
    }
    Ok(out)
}

/// Whitespace-insensitive text.
pub fn norm(s: &str) -> String {
    s.split_whitespace().collect::<Vec<_>>().join(" ")
}

fn category_known(c: &str) -> bool {
    ALLOWED.iter().chain(FORBIDDEN).any(|(k, _)| *k == c)
}

/// The audit proper: every problem found, empty when the file and Lean agree.
pub fn audit(file: &File, stmts: &BTreeMap<String, Statement>) -> Vec<String> {
    let mut errs = Vec::new();
    let mut seen = std::collections::BTreeSet::new();
    for t in &file.theorems {
        let e = |m: String| format!("{}: {m}", t.name);
        if !seen.insert(&t.name) {
            errs.push(e("listed twice".into()));
        }
        let Some(s) = stmts.get(&t.name).filter(|s| !s.missing) else {
            errs.push(e(format!("not found in module {}", t.module)));
            continue;
        };
        let hyps: Vec<&Binder> = s.binders.iter().filter(|b| b.prop).collect();
        let listed: Vec<&str> = t.hypotheses.iter().map(|h| h.name.as_str()).collect();
        let actual: Vec<&str> = hyps.iter().map(|b| b.name.as_str()).collect();
        if listed != actual {
            errs.push(e(format!(
                "hypotheses differ from the file: Lean has [{}], the file lists [{}]",
                actual.join(", "),
                listed.join(", ")
            )));
        }
        let conclusion = norm(&s.conclusion);
        let conjuncts: Vec<String> = s.conjuncts.iter().map(|c| norm(c)).collect();
        for h in &t.hypotheses {
            let e = |m: String| format!("{}: hypothesis {}: {m}", t.name, h.name);
            if !category_known(&h.category) {
                errs.push(e(format!("unknown category {:?}", h.category)));
            } else if let Some((_, why)) = FORBIDDEN.iter().find(|(k, _)| *k == h.category) {
                errs.push(e(format!("forbidden category ({why})")));
            }
            if h.source.trim().is_empty() {
                errs.push(e("no source given".into()));
            }
            let Some(b) = hyps.iter().find(|b| b.name == h.name) else {
                continue;
            };
            let ty = norm(&b.ty);
            if ty != norm(&h.ty) {
                errs.push(e(format!(
                    "type differs from the file: Lean has `{ty}`, the file has `{}`",
                    norm(&h.ty)
                )));
            }
            if h.category == "certificate-check" && !b.bool_check {
                errs.push(e(
                    "category certificate-check needs a Boolean check `… = true`".into(),
                ));
            }
            if ty == conclusion {
                errs.push(e("restates the conclusion".into()));
            } else if conjuncts.contains(&ty) && !h.passthrough {
                errs.push(e(
                    "equals a conjunct of the conclusion (mark `passthrough = true` if the conjunct is only handed on, not established)"
                        .into(),
                ));
            } else if h.passthrough && !conjuncts.contains(&ty) {
                errs.push(e(
                    "marked passthrough but is no conjunct of the conclusion".into()
                ));
            }
            if let Some(head) = &b.head {
                if file.policy.checker_internal_heads.contains(head) {
                    errs.push(e(format!(
                        "headed by {head}, which the checker establishes (policy.checker_internal_heads)"
                    )));
                }
            }
        }
    }
    errs
}

/// The statements of every `theorem <short>` in a source text, each up to its `:=`,
/// whitespace-normalized. `theorem` must start a line (after indentation): a template is a Rust
/// string literal.
pub fn theorem_headers(src: &str, short: &str) -> Vec<String> {
    let key = format!("theorem {short} ");
    let mut out = Vec::new();
    let mut pos = 0;
    for line in src.split_inclusive('\n') {
        let t = line.trim_start();
        if t.starts_with(&key) {
            let rest = &src[pos + (line.len() - t.len())..];
            if let Some(end) = rest.find(":=") {
                out.push(norm(&rest[..end]));
            }
        }
        pos += line.len();
    }
    out
}

fn short_name(name: &str) -> &str {
    name.rsplit('.').next().unwrap_or(name)
}

fn instance_header(root: &Path, t: &Theorem) -> Result<String, String> {
    let path = root
        .join("lean")
        .join(t.module.replace('.', "/"))
        .with_extension("lean");
    let src = std::fs::read_to_string(&path).map_err(|e| format!("{}: {e}", path.display()))?;
    theorem_headers(&src, short_name(&t.name))
        .into_iter()
        .next()
        .ok_or_else(|| format!("no `theorem {}` in {}", short_name(&t.name), path.display()))
}

/// Template drift: the checked-in instance of a generated theorem states what one of the
/// generator's templates of that name emits.
pub fn template_drift(root: &Path, t: &Theorem) -> Option<String> {
    let template = t.template.as_ref()?;
    let result = (|| {
        let inst = instance_header(root, t)?;
        let tmpl =
            std::fs::read_to_string(root.join(template)).map_err(|e| format!("{template}: {e}"))?;
        let all = theorem_headers(&tmpl, short_name(&t.name));
        if all.contains(&inst) {
            Ok(())
        } else {
            Err(format!(
                "the checked-in instance in {} states\n    {inst}\n  but no template `theorem {}` in {template} emits it; regenerate the instance",
                t.module,
                short_name(&t.name)
            ))
        }
    })();
    result.err().map(|m| format!("{}: {m}", t.name))
}

/// Templates in the listed generator files that no checked-in instance witnesses: generated
/// public theorems the audit does not cover yet (reported, not a failure).
pub fn uncovered_templates(root: &Path, theorems: &[Theorem]) -> Vec<String> {
    let mut files: BTreeMap<&str, Vec<&Theorem>> = BTreeMap::new();
    for t in theorems {
        if let Some(f) = &t.template {
            files.entry(f).or_default().push(t);
        }
    }
    let mut out = Vec::new();
    for (file, ts) in files {
        let Ok(src) = std::fs::read_to_string(root.join(file)) else {
            continue;
        };
        let names: std::collections::BTreeSet<&str> =
            ts.iter().map(|t| short_name(&t.name)).collect();
        let covered: Vec<String> = ts
            .iter()
            .filter_map(|t| instance_header(root, t).ok())
            .collect();
        for n in names {
            for h in theorem_headers(&src, n) {
                if !covered.contains(&h) {
                    out.push(format!(
                        "{file}: `theorem {n}` template without a checked-in instance: {}",
                        &h[..h.len().min(160)]
                    ));
                }
            }
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    const STMT: &str = r#"{"name":"X.thm","binders":[
        {"name":"T","binder":"explicit","prop":false,"head":"X.TokEnv","type":"X.TokEnv"},
        {"name":"heL","binder":"explicit","prop":true,"head":"X.Entry","type":"X.Entry  D e s"},
        {"name":"ok","binder":"explicit","prop":true,"bool_check":true,"head":"Eq","type":"X.check c = true"}],
        "conclusion":"X.Safe s ∧ X.Obs s","conjuncts":["X.Safe s","X.Obs s"]}"#;

    fn file(hyps: &str) -> File {
        parse_file(&format!(
            "[policy]\nchecker_internal_heads = [\"X.Exec\"]\n[[theorem]]\nname = \"X.thm\"\nmodule = \"X\"\nabout = \"t\"\n{hyps}"
        ))
        .unwrap()
    }

    fn stmts(line: &str) -> BTreeMap<String, Statement> {
        parse_statements(&line.replace('\n', " ")).unwrap()
    }

    const GOOD: &str = r#"
[[theorem.hypothesis]]
name = "heL"
category = "input-contract"
source = "caller"
type = "X.Entry D e s"
[[theorem.hypothesis]]
name = "ok"
category = "certificate-check"
source = "cert"
type = "X.check c = true"
"#;

    #[test]
    fn accepts_matching_file() {
        assert_eq!(audit(&file(GOOD), &stmts(STMT)), Vec::<String>::new());
    }

    #[test]
    fn rejects_changed_type() {
        let f = file(&GOOD.replace("X.Entry D e s", "X.Entry D e t"));
        let errs = audit(&f, &stmts(STMT));
        assert!(errs.iter().any(|e| e.contains("type differs")), "{errs:?}");
    }

    #[test]
    fn rejects_unlisted_hypothesis() {
        let f = file(&GOOD[..GOOD.find("[[theorem.hypothesis]]\nname = \"ok\"").unwrap()]);
        let errs = audit(&f, &stmts(STMT));
        assert!(
            errs.iter().any(|e| e.contains("hypotheses differ")),
            "{errs:?}"
        );
    }

    #[test]
    fn rejects_missing_theorem() {
        let errs = audit(&file(GOOD), &stmts(r#"{"name":"X.thm","missing":true}"#));
        assert!(errs.iter().any(|e| e.contains("not found")), "{errs:?}");
    }

    /// Plan v4 §4 (audit): a hypothesis in a forbidden category is rejected.
    #[test]
    fn rejects_forbidden_category() {
        let f = file(&GOOD.replace("\"input-contract\"", "\"forbidden-checker-internal\""));
        let errs = audit(&f, &stmts(STMT));
        assert!(
            errs.iter().any(|e| e.contains("forbidden category")),
            "{errs:?}"
        );
        let f = file(&GOOD.replace("\"input-contract\"", "\"trusted\""));
        let errs = audit(&f, &stmts(STMT));
        assert!(
            errs.iter().any(|e| e.contains("unknown category")),
            "{errs:?}"
        );
    }

    /// Plan v4 §4 (audit): a restated conclusion is rejected whatever its listed category.
    #[test]
    fn rejects_restated_conclusion() {
        let s = STMT.replace("\"X.Entry  D e s\"", "\"X.Safe s ∧ X.Obs s\"");
        let f = file(&GOOD.replace("X.Entry D e s", "X.Safe s ∧ X.Obs s"));
        let errs = audit(&f, &stmts(&s));
        assert!(
            errs.iter().any(|e| e.contains("restates the conclusion")),
            "{errs:?}"
        );
    }

    #[test]
    fn conjunct_needs_passthrough() {
        let s = STMT.replace("\"X.Entry  D e s\"", "\"X.Safe s\"");
        let f = file(&GOOD.replace("X.Entry D e s", "X.Safe s"));
        let errs = audit(&f, &stmts(&s));
        assert!(errs.iter().any(|e| e.contains("passthrough")), "{errs:?}");
        let f = file(&GOOD.replace(
            "type = \"X.Entry D e s\"",
            "type = \"X.Safe s\"\npassthrough = true",
        ));
        assert_eq!(audit(&f, &stmts(&s)), Vec::<String>::new());
        let f = file(&GOOD.replace(
            "type = \"X.Entry D e s\"",
            "type = \"X.Entry D e s\"\npassthrough = true",
        ));
        let errs = audit(&f, &stmts(STMT));
        assert!(errs.iter().any(|e| e.contains("no conjunct")), "{errs:?}");
    }

    #[test]
    fn rejects_checker_internal_head() {
        let s = STMT.replace("\"head\":\"X.Entry\"", "\"head\":\"X.Exec\"");
        let errs = audit(&file(GOOD), &stmts(&s));
        assert!(
            errs.iter().any(|e| e.contains("checker establishes")),
            "{errs:?}"
        );
    }

    #[test]
    fn certificate_check_must_be_boolean() {
        let s = STMT
            .replace("X.check c = true", "X.Good c")
            .replace("\"bool_check\":true,", "");
        let f = file(&GOOD.replace("X.check c = true", "X.Good c"));
        let errs = audit(&f, &stmts(&s));
        assert!(errs.iter().any(|e| e.contains("Boolean check")), "{errs:?}");
    }

    #[test]
    fn header_from_source_and_template() {
        let lean = "  theorem foo (a : A)\n    (h : P a) :\n    Q a := by\n  simp\n";
        let rust = "        thms += r#\"\n    theorem foo (a : A) (h : P a) : Q a := by\n\"#;";
        assert_eq!(theorem_headers(lean, "foo"), theorem_headers(rust, "foo"));
        assert_eq!(
            theorem_headers(lean, "foo"),
            vec!["theorem foo (a : A) (h : P a) : Q a"]
        );
        assert!(theorem_headers(lean, "fo").is_empty());
        let two = format!("{lean}\ntheorem foo (b : B) : Q b := rfl\n");
        assert_eq!(theorem_headers(&two, "foo").len(), 2);
    }
}
