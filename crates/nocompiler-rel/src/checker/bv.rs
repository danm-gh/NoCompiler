//! Moved from `prove.rs` (section(s) of `nocompiler-rel prove`; move-only, P10).

#![allow(unused_imports)]

use crate::{rules, sigpre};
use nocompiler_typed::{
    lean_runtime::{self, Completion, Limits, Mode, Run},
    prove::{AxiomPolicy, Evidence},
};
use serde_json::{Map, Value, json};
use sha2::{Digest, Sha256};
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Instant;

#[allow(unused_imports)]
use crate::prove::*;

// ---------------------------------------------------------------------------------------------
// Loop-free functions with branches (`Rel.BvEquiv`, `--bv`)

pub(crate) const BV_SIMPS: &str = "List.cons.injEq, and_true, evalR, evalRW, evalSh, evalShW, evalBr, evalU, w32, bool64, \
sext32, zext32, Bv.sll_bv, Bv.srl_bv, Bv.sra_bv, Bv.sll32_bv, Bv.srl32_bv, Bv.sra32_bv, \
Bv.ror_bv, Bv.rol_bv, Bv.ror32_bv, Bv.rol32_bv";

pub(crate) fn evp_simps() -> String {
    [
        "var", "hv", "lit", "rop", "rwop", "uop", "sh", "shw", "ld", "b2w", "blit", "br", "bnot",
        "ite", "mvar", "st",
    ]
    .iter()
    .map(|c| format!("Bv.evp_{c}"))
    .collect::<Vec<_>>()
    .join(", ")
}

/// The precondition of `--bv` on the entry registers: `--sext r`, `--range r:lo:hi` (signed).
pub(crate) fn bv_pre(o: &Opts) -> Result<String, String> {
    let mut facts = Vec::new();
    for x in o.sext.split(',').filter(|x| !x.trim().is_empty()) {
        let w = format!("((entryEnv s).w {})", reg(x)?);
        facts.push(format!("{w} = sext32 {w}"));
    }
    for x in &o.range {
        let p: Vec<&str> = x.split(':').collect();
        if p.len() != 3 {
            return Err(format!("--range {x}: REG:LO:HI expected"));
        }
        let w = format!("((entryEnv s).w {})", reg(p[0])?);
        facts.push(format!(
            "(BitVec.ofInt 64 ({})).sle {w} = true",
            int0(p[1])?
        ));
        facts.push(format!(
            "{w}.sle (BitVec.ofInt 64 ({})) = true",
            int0(p[2])?
        ));
    }
    Ok(if facts.is_empty() {
        "True".into()
    } else {
        facts.join(" ∧ ")
    })
}

/// The number of top-level elements of a printed Lean list `[a, b, …]`.
pub(crate) fn list_len(text: &str) -> usize {
    let t = text.trim();
    let inner = t
        .strip_prefix('[')
        .and_then(|r| r.strip_suffix(']'))
        .unwrap_or("")
        .trim();
    if inner.is_empty() {
        return 0;
    }
    let mut depth = 0i32;
    let mut n = 1;
    for c in inner.chars() {
        match c {
            '(' | '[' => depth += 1,
            ')' | ']' => depth -= 1,
            ',' if depth == 0 => n += 1,
            _ => {}
        }
    }
    n
}

pub(crate) fn prove_bv(
    o: &Opts,
    l: &Side,
    r: &Side,
    outs: &[u8],
    tmp: &Path,
    res: &mut Map<String, Value>,
) -> Result<bool, String> {
    if o.kernel {
        return Err("--bv uses native proof steps and cannot be combined with --kernel".into());
    }
    let fuel = 4096;
    let olist = format!(
        "[{}]",
        outs.iter()
            .map(|x| x.to_string())
            .collect::<Vec<_>>()
            .join(", ")
    );
    let head = header(l, r, false, "NoCompiler.Rel.Symbolic.BvEquiv");
    // pass 1: the explored paths, printed
    let mut pr = String::new();
    for s in ["L", "R"] {
        pr += &format!(
            "#eval match Bv.exploreOut code{s} D{s} e{s} {fuel} {olist} with
  | some S => S.forM (m := IO) fun o => IO.println s!\"BVPATH {s} {{Std.Format.pretty (repr o.1) 1000000}} @@ {{Std.Format.pretty (repr o.2) 1000000}}\"
  | none => IO.println \"BVNONE {s}\"
"
        );
    }
    let f1 = tmp.join("BvPaths.lean");
    write(&f1, &(head.clone() + &pr + "end RelCheck\n"))?;
    let lr = run_lean(&f1, false, None);
    res.insert("bv_explore_seconds".into(), json!(lr.secs));
    if lr.out.contains("BVNONE") || lr.rc != 0 {
        res.insert("bv".into(), json!("not applicable"));
        res.insert(
            "bv_note".into(),
            json!("a side has a path that does not return with the entry memory (stores, loops, unsupported instructions) or exploration failed"),
        );
        return Ok(false);
    }
    let mut paths: BTreeMap<&str, Vec<(String, String)>> =
        BTreeMap::from([("L", vec![]), ("R", vec![])]);
    for line in lr.out.lines() {
        if let Some(rest) = line.strip_prefix("BVPATH ") {
            let (s, rest) = rest.split_at(1);
            if let Some((ot, ct)) = rest.trim_start().split_once(" @@ ") {
                paths
                    .get_mut(if s == "L" { "L" } else { "R" })
                    .unwrap()
                    .push((ot.to_string(), ct.to_string()));
            }
        }
    }
    res.insert(
        "bv_paths".into(),
        json!([paths["L"].len(), paths["R"].len()]),
    );
    if paths["L"].is_empty() || paths["R"].is_empty() {
        res.insert("bv".into(), json!("not applicable"));
        return Ok(false);
    }
    for (ot, ct) in paths.values().flatten() {
        for bad in ["Tm.hv", "Tm.st", "Tm.ld"] {
            if ot.contains(bad) || ct.contains(bad) {
                res.insert("bv".into(), json!("not applicable"));
                res.insert(
                    "bv_note".into(),
                    json!(format!(
                        "a term the bit-vector translation does not cover: {bad}"
                    )),
                );
                return Ok(false);
            }
        }
    }
    let pre = bv_pre(o)?;
    let mut body = String::from("open NoCompiler.Rel.Bv\n\n");
    for s in ["L", "R"] {
        // each path its own definitions, so that case analyses move names, not terms
        for (k, (ot, ct)) in paths[s].iter().enumerate() {
            body += &format!("def o{s}{k} : List Tm := {ot}\ndef c{s}{k} : Path := {ct}\n");
        }
        let items: Vec<String> = (0..paths[s].len())
            .map(|k| format!("(o{s}{k}, c{s}{k})"))
            .collect();
        body += &format!(
            "def S{s} : List (List Tm × Path) := [{}]\n",
            items.join(", ")
        );
        body += &format!(
            "theorem explore{s} : exploreOut code{s} D{s} e{s} {fuel} {olist} = some S{s} := by native_decide\n"
        );
    }
    body += &format!("\ndef pre (s : State) : Prop := {pre}\n\n");
    let mem = |k: usize| {
        let mut p = "(.head _)".to_string();
        for _ in 0..k {
            p = format!("(.tail _ {p})");
        }
        p
    };
    let sat: u64 = env_or("REL_SAT_SECS", "300").parse().unwrap_or(300);
    let evp = evp_simps();
    let mut names = Vec::new();
    for (i, (_, cl)) in paths["L"].iter().enumerate() {
        for (j, (_, cr)) in paths["R"].iter().enumerate() {
            let n = format!("pair_{i}_{j}");
            // the conditions through `evp` (Tm.rec: the kernel unfolds it cheaply)
            let mut hs: Vec<String> = (0..list_len(cl))
                .map(|k| {
                    format!(
                        "  have hL{k} := (Bv.B_evp _ _).symm.trans (hL _ {})",
                        mem(k)
                    )
                })
                .collect();
            hs.extend((0..list_len(cr)).map(|k| {
                format!(
                    "  have hR{k} := (Bv.B_evp _ _).symm.trans (hR _ {})",
                    mem(k)
                )
            }));
            body += &format!(
                "theorem {n} (s : State) (hpre : pre s)
    (hL : Path.Holds (entryEnv s) cL{i}) (hR : Path.Holds (entryEnv s) cR{j}) :
    (oL{i}).map (·.W (entryEnv s)) = (oR{j}).map (·.W (entryEnv s)) := by
  unfold cL{i} cR{j} at *
  unfold oL{i} oR{j}
{}
  clear hL hR
  -- a step may already close the goal (contradicting path conditions): the rest runs on what is left
  all_goals (try simp only [List.map_cons, List.map_nil, Bv.W_evp, {evp}] at *)
  all_goals (try simp only [pre] at hpre)
  all_goals (try simp only [{BV_SIMPS}] at *)
  all_goals bv_decide (config := {{ timeout := {sat} }})

",
                hs.join("\n")
            );
            names.push(n);
        }
    }
    let (nl, nr) = (paths["L"].len(), paths["R"].len());
    let pat = |k: usize| vec!["rfl"; k].join(" | ");
    body += &format!(
        "theorem agree : PairsAgree pre SL SR := by
  intro s hpre oL hoL oR hoR hpL hpR
  simp only [SL, SR, List.mem_cons, List.mem_nil_iff, or_false] at hoL hoR
  rcases hoL with {} <;> rcases hoR with {}
{}

/-- Any two finished runs from the same entry state satisfying `pre` return equal registers
    {olist} (and leave memory unchanged). -/
theorem partial_equiv : PartialEquiv codeL DL eL codeR DR eR pre ⟨{olist}, 0⟩ :=
  bv_equiv exploreL exploreR agree
",
        pat(nl),
        pat(nr),
        names
            .iter()
            .map(|n| format!("  · exact {n} s hpre hpL hpR"))
            .collect::<Vec<_>>()
            .join("\n")
    );
    let f2 = tmp.join("Bv.lean");
    let evidence = Evidence {
        theorem: PARTIAL_EQUIV,
        policy: AxiomPolicy::Native(&["native_decide", "bv_decide"]),
    };
    write(&f2, &evidence.module(&(head + &body + "end RelCheck\n")))?;
    let secs: u64 = env_or("REL_BV_SECS", "1200").parse().unwrap_or(1200);
    let lr = run_lean(&f2, false, Some(secs));
    res.insert("bv_seconds".into(), json!(lr.secs));
    res.insert("bv_module".into(), json!(f2.to_string_lossy()));
    let errs = errors(&lr.out);
    let axs = evidence.report(&lr).filter(|a| !a.is_empty());
    let bad = axs
        .as_ref()
        .map(|a| evidence.policy.unexpected(a))
        .unwrap_or_default();
    if evidence.accepts(&lr, axs.as_deref()) && errs.is_empty() {
        res.insert("bv".into(), json!("proved"));
        res.insert("proof".into(), json!("partial"));
        res.insert("mode".into(), json!("native"));
        res.insert("module".into(), json!(f2.to_string_lossy()));
        res.insert("pre".into(), json!(pre));
        return Ok(true);
    }
    res.insert("bv".into(), json!("failed"));
    if let Some(e) = errs.first() {
        res.insert(
            "bv_error".into(),
            json!(e.chars().take(400).collect::<String>()),
        );
    } else if lr.rc == 124 || lr.rc == 143 {
        res.insert("bv_error".into(), json!("timed out (REL_BV_SECS)"));
    } else if !bad.is_empty() {
        res.insert(
            "bv_error".into(),
            json!(format!("unexpected axioms {bad:?}")),
        );
    }
    Ok(false)
}
