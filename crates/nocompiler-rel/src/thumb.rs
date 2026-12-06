//! ARMv7E-M / Thumb-2 pairs for `nocompiler equiv prove` / `nocompiler-rel prove`:
//! the same Stage 1 / Stage 2 pipeline as AArch64 (`a64.rs`), backed by the Lean Thumb-2
//! relational checker (`NoCompiler.Armv7em.Rel`) and certificate inference
//! (`NoCompiler.Armv7em.Rel.Infer`).
//!
//! * The target comes from the linked ELF32 (`e_machine = 40`, `EM_ARM`) of both sides,
//!   `--target thumb`, or assembly detection.
//! * Stage 1 (compiled Lean): the certificate (given with `--cert`, or proposed by
//!   `Armv7em.Rel.infer`), its check, and rejection explanations (`Armv7em.Rel.explain`).
//! * Stage 2: the theorem `Armv7em.Rel.PartialEquiv prof codeL DL eL codeR DR eR
//!   (Armv7em.Rel.Pre prof cert) (Armv7em.Rel.obsOf cert)`, by `decide +kernel` (`--kernel`, with
//!   a per-entry refutation table) or `native_decide`.
//!
//! Nothing here is trusted: the verdict is a Lean theorem whose axioms are checked.

use nocompiler_typed::prove::Evidence;
use serde_json::{Map, Value, json};
use std::path::Path;

use crate::prove::{Opts, Side};

/// `EM_ARM`.
pub const EM_ARM: u16 = 40;

/// Is this linked side a Thumb-2 (`EM_ARM` ELF32) image?
pub fn is_thumb(s: &Side) -> bool {
    crate::a64::machine(s) == Some(EM_ARM)
}

/// The result registers: `--outs` in AAPCS32 names (`r0,r1`, `sp`, `lr`, `ip`, `fp`);
/// RISC-V's default `a0` is `r0`.
pub fn outs(o: &Opts) -> Result<Vec<u8>, String> {
    let text = if o.outs == "a0" {
        "r0"
    } else {
        o.outs.as_str()
    };
    text.split(',')
        .filter(|x| !x.trim().is_empty())
        .map(|x| {
            let trimmed = x.trim();
            nocompiler_typed::target::Target::Thumb
                .parse_reg(trimmed)
                .map(|r| r.0)
                .ok_or_else(|| format!("--outs: unknown Thumb register {trimmed}"))
        })
        .collect()
}

/// Conservative stack frame bytes from Thumb `push` / `sub sp, #imm` instructions, rounded up to
/// 8 (AAPCS32 public stack alignment).
pub fn frame_bytes(s: &Side) -> u64 {
    let lo = ((s.entry.saturating_sub(s.base)) / 2) as usize;
    let hi = (lo + (s.size / 2) as usize).min(s.halfwords.len());
    let mut n = 0u64;
    let mut i = lo.min(hi);
    while i < hi {
        let hw = s.halfwords[i];
        if hw >= 0xE800 {
            if i + 1 < hi {
                let hw2 = s.halfwords[i + 1];
                // STMDB sp!, {reglist} (0xE92D <reglist>)
                if hw == 0xE92D {
                    n += 4 * u64::from(hw2.count_ones());
                }
            }
            i += 2;
        } else {
            // SUB (SP minus immediate) T1: 1011 0000 1 imm7 (0xB080..=0xB0FF)
            if (hw & 0xFF80) == 0xB080 {
                n += 4 * u64::from(hw & 0x7F);
            } else if (hw & 0xFE00) == 0xB400 {
                // PUSH {reglist[, lr]} T1: 1011 010 M reglist[7:0]
                n += 4 * u64::from((hw & 0x01FF).count_ones());
            }
            i += 1;
        }
    }
    n.div_ceil(8) * 8
}

fn profile_expr(l: &Side, r: &Side) -> &'static str {
    if l.thumb_dsp || r.thumb_dsp {
        "Armv7em.Profile.withDsp"
    } else {
        "Armv7em.Profile.base"
    }
}

fn code_def(name: &str, s: &Side) -> String {
    let hws: Vec<String> = s
        .halfwords
        .iter()
        .map(|h| format!("0x{h:04x}#16"))
        .collect();
    // the function and the functions it calls (run as part of it)
    let dom: Vec<String> = std::iter::once((s.entry, s.size))
        .chain(s.callees.iter().map(|c| (c.0, c.1)))
        .map(|(a, n)| format!("(0x{a:x}#32, {n})"))
        .collect();
    format!(
        "def code{name} : Armv7em.Code := ⟨0x{:x}#32, #[{}]⟩\n\
         def D{name} : Armv7em.Dom32 := [{}]\n\
         def e{name} : Armv7em.Addr32 := 0x{:x}#32\n",
        s.base,
        hws.join(", "),
        dom.join(", "),
        s.entry
    )
}

fn header(l: &Side, r: &Side) -> String {
    format!(
        "import NoCompiler.Armv7em.Rel.Infer\n\
         set_option maxRecDepth 200000\n\
         set_option maxHeartbeats 0\n\
         namespace RelCheck\n\
         open NoCompiler NoCompiler.Rel\n\n\
         def prof : Armv7em.Profile := {}\n\n\
         {}\n{}\n",
        profile_expr(l, r),
        code_def("L", l),
        code_def("R", r)
    )
}

/// Stage 2: prove `RelCheck.partial_equiv` via `decide +kernel` (`--kernel`) or `native_decide`.
fn prove_cert(
    o: &Opts,
    l: &Side,
    r: &Side,
    cert: &str,
    tmp: &Path,
    res: &mut Map<String, Value>,
) -> Result<u8, String> {
    let mut thms = String::new();
    if o.kernel {
        let (main, ents) = crate::prove::split_table(cert)?;
        for (k, e) in ents.iter().enumerate() {
            thms += &format!("def ref_{k} : List (Tm × Bool) × List Typed.Cert := {e}\n");
        }
        thms += &format!("\ndef cert : Cert := {main}\n\n");
        for k in 0..ents.len() {
            thms += &format!(
                "theorem tab_{k} : refCheck ref_{k}.1 ref_{k}.2 = true := by decide +kernel\n"
            );
        }
        let tab = if ents.is_empty() {
            "trivial".to_string()
        } else {
            let mut v: Vec<String> = (0..ents.len()).map(|k| format!("tab_{k}")).collect();
            v.push("trivial".into());
            format!("⟨{}⟩", v.join(", "))
        };
        thms += &format!(
            "theorem tab_ok : TableOk cert.table := {tab}\n\
             theorem rel_ok : Armv7em.Rel.checkV prof codeL DL eL codeR DR eR cert = true := by decide +kernel\n\
             theorem partial_equiv : Armv7em.Rel.PartialEquiv prof codeL DL eL codeR DR eR (Armv7em.Rel.Pre prof cert)\n    \
             (Armv7em.Rel.obsOf cert) := Armv7em.Rel.checkV_sound rel_ok tab_ok\n"
        );
    } else {
        thms += &format!(
            "@[irreducible] def cert : Cert := {cert}\n\n\
             theorem rel_ok : Armv7em.Rel.check prof codeL DL eL codeR DR eR cert = true := by native_decide\n\
             theorem partial_equiv : Armv7em.Rel.PartialEquiv prof codeL DL eL codeR DR eR (Armv7em.Rel.Pre prof cert)\n    \
             (Armv7em.Rel.obsOf cert) := Armv7em.Rel.check_sound rel_ok\n"
        );
    }
    let module = format!("{}{thms}\nend RelCheck\n", header(l, r));
    let f2 = tmp.join("Stage2.lean");
    let evidence = Evidence {
        theorem: crate::prove::PARTIAL_EQUIV,
        policy: crate::prove::relational_policy(o.kernel),
    };
    std::fs::write(&f2, evidence.module(&module)).map_err(|e| e.to_string())?;
    let lr = crate::prove::run_lean(&f2, !o.kernel, None);
    res.insert("kernel_seconds".into(), json!(lr.secs));
    let errs = crate::prove::errors(&lr.out);
    let axs = evidence.report(&lr).filter(|a| !a.is_empty());
    res.insert(
        "mode".into(),
        json!(if o.kernel { "kernel" } else { "native" }),
    );
    let mut ax_list = axs.clone().unwrap_or_default();
    ax_list.sort();
    ax_list.dedup();
    res.insert("axioms".into(), json!(ax_list));
    let good = evidence.accepts(&lr, axs.as_deref()) && errs.is_empty();
    res.insert(
        "proof".into(),
        json!(if good { "partial" } else { "failed" }),
    );
    res.insert("module".into(), json!(f2.to_string_lossy()));
    if let Some(e) = errs.first() {
        res.insert("error".into(), json!(e));
    }
    Ok(if good {
        0
    } else {
        crate::prove::record_proof_failure(res, &lr, axs.as_deref())
    })
}

/// The Thumb-2 relational checker: returns exit code (0 accept/proved, 1 reject, 2 error).
pub fn general(
    o: &Opts,
    l: &Side,
    r: &Side,
    outs: &[u8],
    zone: u64,
    tmp: &Path,
    res: &mut Map<String, Value>,
) -> Result<u8, String> {
    let zone = if o.zone.is_some() || zone > 0 {
        zone
    } else {
        frame_bytes(l).max(frame_bytes(r))
    };
    res.insert("zone".into(), json!(zone));
    res.insert("typed".into(), json!(false));
    res.insert(
        "profile".into(),
        json!(if l.thumb_dsp || r.thumb_dsp {
            "armv7e-m+dsp"
        } else {
            "armv7-m"
        }),
    );

    let outs_lean = format!(
        "[{}]",
        outs.iter()
            .map(|x| x.to_string())
            .collect::<Vec<_>>()
            .join(", ")
    );
    let mut given_pre = Vec::new();
    for p in &o.pre {
        if p.trim_start().starts_with('(') {
            given_pre.push(p.clone());
        } else {
            let t = crate::relcert::parse_expr(p, &std::collections::BTreeMap::new())
                .map_err(|e| format!("--pre {p}: {e}"))?;
            given_pre.push(crate::relcert::lean(&t));
        }
    }
    let pre = format!("([{}] : List Tm)", given_pre.join(", "));
    let outs64: Vec<u64> = outs.iter().map(|&x| u64::from(x)).collect();
    let prepare = format!(
        "fun (X : Cert) => {{ X with outs := (X.outs ++ ({outs_lean} : List Reg)).eraseDups, pre := X.pre ++ {pre}{cut_pre} }}",
        // the given entry facts at every cut too (entry values are fixed; the checker
        // re-establishes them at each cut from the entry's)
        cut_pre = if given_pre.is_empty() {
            String::new()
        } else {
            format!(", cuts := X.cuts.map fun (C : Cut) => {{ C with facts := {pre} ++ C.facts }}")
        }
    );
    let make = if let Some(cf) = &o.cert {
        let text = std::fs::read_to_string(cf)
            .map_err(|e| format!("{cf}: {e}"))?
            .trim()
            .to_string();
        let gv = if text.starts_with('{') {
            text
        } else {
            match crate::relcert::text_to_cert(
                &text,
                Some(outs64),
                Some(zone),
                Some(&l.labels),
                Some(&r.labels),
            ) {
                Ok(c) => c,
                Err(e) => {
                    res.insert("verdict".into(), json!("cert-error"));
                    res.insert("error".into(), json!(e));
                    return Ok(2);
                }
            }
        };
        format!(
            "let X0 : Cert := {gv}\n  let X0 := ({prepare}) X0\n  \
             let ok0 := Armv7em.Rel.check prof codeL DL eL codeR DR eR X0\n  \
             let X := if ok0 && {k} then Armv7em.Rel.withTable prof codeL DL eL codeR DR eR X0 else X0\n  \
             let ok := ok0",
            k = o.kernel
        )
    } else if o.infer == "rust" {
        // the Rust proposer (samples of the lifted code); the Lean check decides
        res.insert("inference".into(), json!("rust"));
        let start = std::time::Instant::now();
        let proposed = crate::thumb_infer::propose(l, r, outs, zone);
        res.insert(
            "propose_seconds".into(),
            json!(start.elapsed().as_secs_f64()),
        );
        let candidates = match proposed {
            Ok(candidates) => candidates,
            Err(reason) => {
                res.insert("candidates".into(), json!(0));
                res.insert("verdict".into(), json!("reject"));
                res.insert(
                    "why".into(),
                    json!([format!("no Rust certificate proposed: {}", reason.message)]),
                );
                res.insert(
                    "inference_failure".into(),
                    json!({"code": reason.code, "message": reason.message}),
                );
                return Ok(1);
            }
        };
        let candidates = candidates
            .iter()
            .map(|text| {
                crate::relcert::text_to_cert(
                    text,
                    Some(outs64.clone()),
                    Some(zone),
                    Some(&l.labels),
                    Some(&r.labels),
                )
            })
            .collect::<Result<Vec<_>, _>>()?;
        res.insert("candidates".into(), json!(candidates.len()));
        format!(
            "let candidates : List Cert := [{}]
  let prepare : Cert → Cert := {prepare}
  let (X0, ok) := candidates.foldl (fun acc cand =>
    if acc.2 then acc else
    let Y := Armv7em.Rel.houdini prof (prepare cand) codeL DL eL codeR DR eR 8
    (Y, Armv7em.Rel.check prof codeL DL eL codeR DR eR Y))
    (prepare {{ outs := [], zone := {zone} }}, false)
  let X := if ok && {} then Armv7em.Rel.withTable prof codeL DL eL codeR DR eR X0 else X0",
            candidates.join(", "),
            o.kernel,
        )
    } else {
        res.insert("inference".into(), json!("lean"));
        format!(
            "let (X, ok) := Armv7em.Rel.infer prof codeL DL eL codeR DR eR {outs_lean} {zone} {pre} {}",
            o.kernel
        )
    };
    let stage1 = format!(
        "{}\n\
         #eval show IO Unit from do\n  \
           let start ← IO.monoNanosNow\n  \
           {make}\n  \
           let elapsed := (← IO.monoNanosNow) - start\n  \
           IO.println s!\"REL search_ns {{elapsed}}\"\n  \
           IO.println s!\"REL verdict {{ok && {}}}\"\n  \
           IO.println s!\"REL cert {{X.toLean}}\"\n  \
           IO.println \"REL end\"\n  \
           if !ok then\n    \
             for l in Armv7em.Rel.explain prof codeL DL eL codeR DR eR X do IO.println s!\"REL why {{l}}\"\n\
         end RelCheck\n",
        header(l, r),
        if o.kernel {
            "Armv7em.Rel.checkV prof codeL DL eL codeR DR eR X"
        } else {
            "true"
        },
    );
    let f1 = tmp.join("Stage1.lean");
    std::fs::write(&f1, &stage1).map_err(|e| e.to_string())?;
    let lr = crate::prove::run_lean(&f1, true, None);
    res.insert("infer_seconds".into(), json!(lr.secs));
    if let Some(ns) =
        crate::prove::rel_line(&lr.out, "search_ns").and_then(|s| s.parse::<u64>().ok())
    {
        res.insert("lean_search_seconds".into(), json!(ns as f64 / 1e9));
    }
    let Some(verdict) = crate::prove::rel_line(&lr.out, "verdict") else {
        let err = crate::prove::lean_diagnostic(&lr.out);
        res.insert("verdict".into(), json!("lean-error"));
        res.insert("error".into(), json!(err));
        return Ok(2);
    };
    let ok = verdict.trim() == "true";
    let cert = crate::prove::rel_cert(&lr.out).ok_or("no certificate printed")?;
    res.insert(
        "verdict".into(),
        json!(if ok { "accept" } else { "reject" }),
    );
    res.insert("nodes".into(), json!(cert.matches("pcL :=").count()));
    let why: Vec<String> = lr
        .out
        .lines()
        .filter_map(|x| x.strip_prefix("REL why "))
        .map(crate::relcert::explain_text)
        .collect();
    res.insert("why".into(), json!(why));
    let cert_lean = tmp.join("cert.lean");
    std::fs::write(&cert_lean, format!("{cert}\n")).map_err(|e| e.to_string())?;
    match crate::relcert::cert_to_text(&cert, Some(&l.labels), Some(&r.labels)) {
        Ok(t) => {
            let p = tmp.join("cert.txt");
            std::fs::write(&p, &t).map_err(|e| e.to_string())?;
            res.insert("cert_text".into(), json!(p.to_string_lossy()));
        }
        Err(e) => {
            res.insert("cert_text_error".into(), json!(e));
        }
    }
    if !ok || !o.prove {
        if ok {
            res.insert("cert".into(), json!(cert_lean.to_string_lossy()));
        }
        return Ok(if ok { 0 } else { 1 });
    }
    prove_cert(o, l, r, &cert, tmp, res)
}
