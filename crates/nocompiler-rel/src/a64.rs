//! AArch64 pairs for `nocompiler equiv prove` (docs/specification/equivalence.md, "AArch64"): the same pipeline as RISC-V's
//! general checker, with the AArch64 relational checker in Lean (`NoCompiler.A64.Rel`).
//!
//! * The target comes from the linked ELF (`e_machine` 183) of both sides, or `--target aarch64`.
//! * Stage 1 (compiled Lean): the certificate (given with `--cert`, or proposed by
//!   `A64.Rel.infer`: loop-head cuts, symbolic samples, affine invariants, Houdini), its check, the
//!   reasons of a rejection (`A64.Rel.explain`).
//! * Stage 2: the theorem `A64.Rel.PartialEquiv codeL DL eL codeR DR eR (A64.Rel.Pre cert) …`,
//!   by the library tactics (`NoCompiler.Tactic`: `nocompiler_table`, one kernel check per entry of
//!   the table of refutation certificates, `nocompiler_kernel`, `nocompiler_check`), each part in
//!   the kernel (`--kernel`) or by `native_decide` (`set_option nocompiler.native true`).
//!
//! Nothing here is trusted: the verdict is a Lean theorem whose axioms are checked.

use nocompiler_typed::prove::Evidence;
use serde_json::{Map, Value, json};
use std::path::Path;

use crate::prove::{Opts, Side};

/// `EM_AARCH64`.
pub const EM_AARCH64: u16 = 183;

/// The ELF machine of a linked side.
pub fn machine(s: &Side) -> Option<u16> {
    let b = std::fs::read(&s.elf).ok()?;
    (b.len() > 20 && b[..4] == *b"\x7fELF").then(|| u16::from_le_bytes([b[18], b[19]]))
}

pub fn is_a64(s: &Side) -> bool {
    machine(s) == Some(EM_AARCH64)
}

/// The result registers: `--outs` in AArch64 names (`x0,x1`); RISC-V's default `a0` is `x0`.
pub fn outs(o: &Opts) -> Result<Vec<u8>, String> {
    let text = if o.outs == "a0" {
        "x0"
    } else {
        o.outs.as_str()
    };
    text.split(',')
        .filter(|x| !x.trim().is_empty())
        .map(|x| {
            crate::relcert::regidx(x.trim())
                .map(|r| r as u8)
                .ok_or(format!("--outs: unknown AArch64 register {x}"))
        })
        .collect()
}

/// The stack bytes a function's frame takes: the sum of its `sub sp, sp, #imm` (either shift)
/// and pre-indexed `stp …, [sp, #-k]!`/`str …, [sp, #-k]!` adjustments, rounded up to 16. The
/// zone of the observation when `--zone` is not given (each side's frame is dead after the
/// return; the checker still compares everything above it).
pub fn frame_bytes(s: &Side) -> u64 {
    // a callee's frame lies below its caller's: the zone covers the deepest chain (bounded
    // by the sum of the callees' frames)
    frame_of(s, s.entry, s.size) + s.callees.iter().map(|c| frame_of(s, c.0, c.1)).sum::<u64>()
}

fn frame_of(s: &Side, entry: u64, size: u64) -> u64 {
    let lo = ((entry - s.base) / 4) as usize;
    let hi = (lo + (size / 4) as usize).min(s.words.len());
    let mut n = 0u64;
    for &w in &s.words[lo.min(hi)..hi] {
        if w & 0xff80_03ff == 0xd100_03ff {
            // SUB (immediate), 64-bit, Rd = Rn = sp
            let imm = ((w >> 10) & 0xfff) as u64;
            n += if (w >> 22) & 1 == 1 { imm << 12 } else { imm };
        } else if w & 0x7fc0_03e0 == 0x2980_03e0 || w & 0xffe0_0fe0 == 0xf800_0fe0 {
            // STP pre-index (32/64-bit) or STR (64-bit) pre-index, base sp, negative offset
            let off = if w & 0x7fc0_03e0 == 0x2980_03e0 {
                let imm7 = ((w >> 15) & 0x7f) as i64;
                let imm7 = if imm7 & 0x40 != 0 { imm7 - 0x80 } else { imm7 };
                imm7 * if w >> 31 == 1 { 8 } else { 4 }
            } else {
                let imm9 = ((w >> 12) & 0x1ff) as i64;
                if imm9 & 0x100 != 0 {
                    imm9 - 0x200
                } else {
                    imm9
                }
            };
            if off < 0 {
                n += (-off) as u64;
            }
        }
    }
    n.div_ceil(16) * 16
}

/// Both sides have a signature the type checker accepted (its export).
pub fn typed(l: &Side, r: &Side) -> bool {
    l.export.is_some() && r.export.is_some()
}

/// The namespace a side's export is put in: the export's, made unique by the side's tag.
fn side_ns(s: &Side, ns: &str) -> String {
    let tag = Path::new(&s.elf)
        .file_stem()
        .map(|t| t.to_string_lossy().into_owned())
        .unwrap_or_default();
    format!("{ns}_{tag}")
}

/// The image and region of one side; for a typed side the region is the record's
/// (`[(fn.entry, 4 * fn.size)]`, what `A64.Fn.check_sound` speaks of).
fn code_def(name: &str, s: &Side) -> String {
    match &s.export {
        Some((_, ns, id)) => {
            let ns = side_ns(s, ns);
            let ws: Vec<String> = s.words.iter().map(|w| format!("0x{w:08x}#32")).collect();
            format!(
                "open {ns} in\ndef sig{name} : Typed.Sig := sig_{id}\nopen {ns} in\ndef fn{name} : A64.Fn := fn_{id}\n\
                 def code{name} : Code := ⟨0x{:x}#64, #[{}]⟩\n\
                 def D{name} : Dom := [(fn{name}.entry, 4 * fn{name}.size)]\ndef e{name} : Word := fn{name}.entry\n",
                s.base,
                ws.join(", ")
            )
        }
        None => {
            let ws: Vec<String> = s.words.iter().map(|w| format!("0x{w:08x}#32")).collect();
            // the function and the functions it calls (run as part of it)
            let mut dom = vec![format!("(0x{:x}, {})", s.entry, s.size)];
            dom.extend(s.callees.iter().map(|c| format!("(0x{:x}, {})", c.0, c.1)));
            format!(
                "def code{name} : Code := ⟨0x{:x}#64, #[{}]⟩\ndef D{name} : Dom := [{}]\ndef e{name} : Word := 0x{:x}\n",
                s.base,
                ws.join(", "),
                dom.join(", "),
                s.entry
            )
        }
    }
}

fn header(l: &Side, r: &Side) -> String {
    let mut h = String::from(
        "import NoCompiler.ISA.AArch64.Rel.Infer\nimport NoCompiler.ISA.AArch64.Rel.SigPre\nimport NoCompiler.ISA.AArch64.Rel.DagRun\nimport NoCompiler.ISA.AArch64.Typed.Checker.Soundness\nimport NoCompiler.Tactic\n",
    );
    h += "set_option maxRecDepth 200000\nset_option maxHeartbeats 0\n";
    if typed(l, r) {
        for s in [l, r] {
            if let Some((t, ns, _)) = &s.export {
                // one namespace per side (the two exports may come from files with the same stem)
                h += &t.replace(ns.as_str(), &side_ns(s, ns));
                h.push('\n');
            }
        }
    }
    h + &format!(
        "namespace RelCheck\nopen NoCompiler NoCompiler.Rel\n\n{}\n{}\n",
        code_def("L", l),
        code_def("R", r)
    )
}

/// Stage 2: the theorem. `Ok(true)` when proved with acceptable axioms.
#[allow(clippy::too_many_arguments)]
fn prove_cert(
    o: &Opts,
    l: &Side,
    r: &Side,
    cert: &str,
    weaker: bool,
    uni: bool,
    tmp: &Path,
    res: &mut Map<String, Value>,
) -> Result<u8, String> {
    // the library tactics check each part in the kernel, or by `native_decide` in native mode
    let mut thms = if o.kernel {
        String::new()
    } else {
        "set_option nocompiler.native true\n".to_string()
    };
    // with unary facts at the cuts (typed leaf pairs): `checkU`, whose entry condition `PreU`
    // the typed checkers discharge (`equiv_of_sigU`)
    let (chk, chk_v, pre_t, snd, snd_v) = if uni {
        (
            "A64.Rel.checkU",
            "A64.Rel.checkUV",
            "(A64.Rel.PreU codeL DL codeR DR eR cert)",
            "A64.Rel.checkU_sound",
            "A64.Rel.checkUV_sound",
        )
    } else {
        (
            "A64.Rel.check",
            "A64.Rel.checkV",
            "(A64.Rel.Pre cert)",
            "A64.Rel.check_sound",
            "A64.Rel.checkV_sound",
        )
    };
    if o.kernel {
        let (main, ents) = crate::prove::split_table(cert)?;
        for (k, e) in ents.iter().enumerate() {
            thms += &format!("def ref_{k} : List (Tm × Bool) × List Typed.Cert := {e}\n");
        }
        thms += &format!("\ndef cert : Cert := {main}\n\n");
        thms += &format!(
            "theorem tab_ok : TableOk cert.table := by nocompiler_table\n\
             theorem rel_ok : {chk_v} codeL DL eL codeR DR eR cert = true := by nocompiler_kernel\n\
             theorem partial_equiv : A64.Rel.PartialEquiv codeL DL eL codeR DR eR {pre_t}\n    \
             (A64.Rel.obsOf cert) := {snd_v} rel_ok tab_ok\n"
        );
    } else {
        thms += &format!(
            "@[irreducible] def cert : Cert := {cert}\n\n\
             theorem rel_ok : {chk} codeL DL eL codeR DR eR cert = true := by nocompiler_kernel\n\
             theorem partial_equiv : A64.Rel.PartialEquiv codeL DL eL codeR DR eR {pre_t}\n    \
             (A64.Rel.obsOf cert) := {snd} rel_ok\n"
        );
    }
    if typed(l, r) {
        let dec = "nocompiler_kernel";
        let (uni_thms, total, total_left) = if uni {
            (
                format!(
                    "theorem uni_ok : A64.Rel.uniOkWith fnL fnR cert = true := by {dec}
theorem leafL : A64.Rel.typedLeafOk fnL codeL = true := by {dec}
theorem leafR : A64.Rel.typedLeafOk fnR codeR = true := by {dec}
"
                ),
                "A64.Rel.equiv_of_sigU leafL leafR rfl rfl partial_equiv uni_ok pre_ok outs_ok s a b heL hpL
    hmL heR hpR hmR hkL hkR",
                "A64.Rel.equiv_of_sigU_left leafL leafR rfl rfl partial_equiv uni_ok pre_ok outs_ok weaker_ok
    s a heL hpL hmL heR hkL hkR",
            )
        } else {
            (
                String::new(),
                "A64.Rel.equiv_of_sig (A64.Fn.check_sound fnL codeL T chkL) (A64.Fn.check_sound fnR codeR T chkR)
    partial_equiv pre_ok outs_ok s a b heL hpL hmL heR hpR hmR hkL hkR",
                "A64.Rel.equiv_of_sig_left (A64.Fn.check_sound fnL codeL T chkL) (A64.Fn.check_sound fnR codeR T chkR)
    partial_equiv pre_ok outs_ok weaker_ok s a heL hpL hmL heR hkL hkR",
            )
        };
        thms += &format!(
            "
theorem chkL : fnL.check codeL = true := by nocompiler_check
theorem chkR : fnR.check codeR = true := by nocompiler_check
theorem pre_ok : A64.Rel.sigPreOk2 sigL sigR cert.pre = true := by {dec}
theorem outs_ok : A64.Rel.outsOk sigL sigR cert = true := by {dec}
{uni_thms}
/-- Both functions finish, meet their signatures, and agree on what the caller observes. -/
theorem total_equiv (T : Typed.TokEnv) (s : Arm64.State) (a b : Typed.Val × Typed.TokFp)
    (heL : A64.Entry DL eL s) (hpL : (A64.Sig.spec sigL T).pre a s)
    (hmL : A64.Mapped ((A64.Sig.spec sigL T).perm a s) s.mem)
    (heR : A64.Entry DR eR (s.setPC eR)) (hpR : (A64.Sig.spec sigR T).pre b (s.setPC eR))
    (hmR : A64.Mapped ((A64.Sig.spec sigR T).perm b (s.setPC eR)) (s.setPC eR).mem)
    (hkL : A64.Protected codeL ((A64.Sig.spec sigL T).perm a s))
    (hkR : A64.Protected codeR ((A64.Sig.spec sigR T).perm b (s.setPC eR))) :
    (∃ sL sR, A64.Rel.Run codeL DL s sL ∧ A64.Rel.Run codeR DR (s.setPC eR) sR) ∧
    (∀ sL, A64.Rel.Run codeL DL s sL → (A64.Sig.spec sigL T).Done a s sL) ∧
    (∀ sR, A64.Rel.Run codeR DR (s.setPC eR) sR → (A64.Sig.spec sigR T).Done b (s.setPC eR) sR) ∧
    (∀ sL sR, A64.Rel.Run codeL DL s sL → A64.Rel.Run codeR DR (s.setPC eR) sR →
      (A64.Rel.obsOf cert).Eq s sL sR) :=
  {total}
"
        );
        if weaker {
            thms += &format!(
                "
theorem weaker_ok : A64.Rel.sigWeaker sigL sigR = true := by {dec}

/-- On every input of the left function: the right one asks no more. -/
theorem total_equiv_left (T : Typed.TokEnv) (s : Arm64.State) (a : Typed.Val × Typed.TokFp)
    (heL : A64.Entry DL eL s) (hpL : (A64.Sig.spec sigL T).pre a s)
    (hmL : A64.Mapped ((A64.Sig.spec sigL T).perm a s) s.mem) (heR : A64.Entry DR eR (s.setPC eR))
    (hkL : A64.Protected codeL ((A64.Sig.spec sigL T).perm a s))
    (hkR : A64.Protected codeR ((A64.Sig.spec sigL T).perm a s)) :
    (∃ sL sR, A64.Rel.Run codeL DL s sL ∧ A64.Rel.Run codeR DR (s.setPC eR) sR) ∧
    (∀ sL, A64.Rel.Run codeL DL s sL → (A64.Sig.spec sigL T).Done a s sL) ∧
    (∀ sR, A64.Rel.Run codeR DR (s.setPC eR) sR → (A64.Sig.spec sigR T).Done a (s.setPC eR) sR) ∧
    (∀ sL sR, A64.Rel.Run codeL DL s sL → A64.Rel.Run codeR DR (s.setPC eR) sR →
      (A64.Rel.obsOf cert).Eq s sL sR) :=
  {total_left}
"
            );
        }
    }
    let theorem = if !typed(l, r) {
        crate::prove::PARTIAL_EQUIV
    } else if weaker {
        crate::prove::TOTAL_EQUIV_LEFT
    } else {
        crate::prove::TOTAL_EQUIV
    };
    let module = format!("{}{thms}\nend RelCheck\n", header(l, r));
    let f2 = tmp.join("Stage2.lean");
    let evidence = Evidence {
        theorem,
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
        json!(if !good {
            "failed"
        } else if typed(l, r) && weaker {
            "total-left"
        } else if typed(l, r) {
            "total"
        } else {
            "partial"
        }),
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

/// The AArch64 general checker: the exit code (0 accept, 1 reject, 2 error).
/// A region `REG:OFF:LEN[:ro]` in AArch64 names (`x0:0:40`), writable unless `:ro`.
fn region_a64(text: &str) -> Result<String, String> {
    let p: Vec<&str> = text.split(':').collect();
    if p.len() != 3 && !(p.len() == 4 && p[3] == "ro") {
        return Err(format!("{text}: REG:OFF:LEN[:ro] expected"));
    }
    let r = crate::relcert::regidx(p[0]).ok_or(format!("{text}: unknown AArch64 register"))?;
    let num = |t: &str| -> Result<i64, String> {
        let (neg, t) = t.strip_prefix('-').map_or((false, t), |r| (true, r));
        let v = if let Some(h) = t.strip_prefix("0x") {
            i64::from_str_radix(h, 16)
        } else {
            t.parse::<i64>()
        }
        .map_err(|e| format!("{text}: {e}"))?;
        Ok(if neg { -v } else { v })
    };
    Ok(format!(
        "({r}, {}, {}, {})",
        num(p[1])?,
        num(p[2])?,
        p.len() == 3
    ))
}

/// The shared-graph checker (`A64.Rel.Dag`, straight-line code with calls into the image):
/// stage 1 finds the hints and checks natively, stage 2 proves `dagA_sound`. `Ok(None)` when
/// the checker does not accept the pair (the general checker is tried next).
pub fn dag(
    o: &Opts,
    l: &Side,
    r: &Side,
    outs: &[u8],
    zone: u64,
    tmp: &Path,
    res: &mut Map<String, Value>,
) -> Result<Option<u8>, String> {
    let mut regs: Vec<String> = o
        .region
        .iter()
        .map(|x| region_a64(x))
        .collect::<Result<_, _>>()?;
    if zone > 0 {
        regs.push(format!("(31, -{zone}, {zone}, true)"));
    }
    let outs_l = format!(
        "[{}]",
        outs.iter()
            .map(|x| x.to_string())
            .collect::<Vec<_>>()
            .join(", ")
    );
    let c0 = format!(
        "def C0 : A64.Rel.Dag.DAGCert := {{ outs := {outs_l}, zone := {zone}, regions := [{}] }}\n",
        regs.join(", ")
    );
    let stage1 = format!(
        "{}{c0}
#eval show IO Unit from do
  let hs := A64.Rel.Dag.hintsOf codeL DL eL codeR DR eR C0
  IO.println s!\"REL dag {{A64.Rel.Dag.dagCheckA codeL DL eL codeR DR eR {{ C0 with hints := hs }}}}\"
  IO.println s!\"REL hints {{hs}}\"
end RelCheck
",
        header(l, r)
    );
    let f1 = tmp.join("Dag1.lean");
    std::fs::write(&f1, stage1).map_err(|e| e.to_string())?;
    let r1 = crate::prove::run_lean(&f1, true, None);
    res.insert("dag_seconds".into(), json!(r1.secs));
    if crate::prove::rel_line(&r1.out, "dag") != Some("true") {
        if let Some(e) = crate::prove::errors(&r1.out).first() {
            res.insert("dag_error".into(), json!(e));
        }
        return Ok(None);
    }
    let hints = crate::prove::rel_line(&r1.out, "hints")
        .unwrap_or("[]")
        .to_string();
    let native = if o.kernel {
        ""
    } else {
        "set_option nocompiler.native true\n"
    };
    let stage2 = format!(
        "{}{native}{c0}
def C : A64.Rel.Dag.DAGCert := {{ C0 with hints := {hints} }}

theorem dag_ok : A64.Rel.Dag.dagCheckA codeL DL eL codeR DR eR C = true := by nocompiler_kernel

/-- Any two finished runs from the same entry state where the regions are disjoint end at the
    same place with the same results, callee-saved registers and memory outside the zone. -/
theorem partial_equiv : A64.Rel.PartialEquiv codeL DL eL codeR DR eR (A64.Rel.Dag.RegionsOk C.regions)
    ⟨C.outs, C.zone⟩ := A64.Rel.Dag.dagA_sound dag_ok
end RelCheck
",
        header(l, r)
    );
    let f2 = tmp.join("Stage2.lean");
    let theorem = crate::prove::PARTIAL_EQUIV;
    let evidence = Evidence {
        theorem,
        policy: crate::prove::relational_policy(o.kernel),
    };
    std::fs::write(&f2, evidence.module(&stage2)).map_err(|e| e.to_string())?;
    let lr = crate::prove::run_lean(&f2, !o.kernel, None);
    res.insert("kernel_seconds".into(), json!(lr.secs));
    let errs = crate::prove::errors(&lr.out);
    let axs = evidence.report(&lr).filter(|a| !a.is_empty());
    let mut ax_list = axs.clone().unwrap_or_default();
    ax_list.sort();
    ax_list.dedup();
    res.insert("axioms".into(), json!(ax_list));
    res.insert(
        "mode".into(),
        json!(if o.kernel { "kernel" } else { "native" }),
    );
    res.insert("checker".into(), json!("dag"));
    res.insert("regions".into(), json!(regs));
    res.insert("zone".into(), json!(zone));
    res.insert("module".into(), json!(f2.to_string_lossy()));
    let good = evidence.accepts(&lr, axs.as_deref()) && errs.is_empty();
    res.insert(
        "proof".into(),
        json!(if good { "partial" } else { "failed" }),
    );
    if let Some(e) = errs.first() {
        res.insert("error".into(), json!(e));
    }
    if good {
        res.insert("verdict".into(), json!("accept"));
        Ok(Some(0))
    } else {
        Ok(Some(crate::prove::record_proof_failure(
            res,
            &lr,
            axs.as_deref(),
        )))
    }
}

pub fn general(
    o: &Opts,
    l: &Side,
    r: &Side,
    outs: &[u8],
    zone: u64,
    tmp: &Path,
    res: &mut Map<String, Value>,
) -> Result<u8, String> {
    res.insert("target".into(), json!("aarch64"));
    // a typed pair's zone is the larger `stack` of the signatures (the theorem requires
    // `zone ≤ max stack`, `outsOk`); an untyped pair's, without `--zone`, the larger frame
    let zone = if o.zone.is_some() || zone > 0 || typed(l, r) {
        zone
    } else {
        frame_bytes(l).max(frame_bytes(r))
    };
    res.insert("zone".into(), json!(zone));
    // straight-line untyped pairs (calls into the image followed): the shared-graph checker
    // first; it fails fast on a branch it cannot follow
    let rust = o.infer == "rust" && o.cert.is_none();
    if !o.no_dag && o.cert.is_none() && !typed(l, r) {
        if let Some(code) = dag(o, l, r, outs, zone, tmp, res)? {
            return Ok(code);
        }
    }
    let given_outs = format!(
        "[{}]",
        outs.iter()
            .map(|x| x.to_string())
            .collect::<Vec<_>>()
            .join(", ")
    );
    // a typed pair compares at least every output register of both signatures (`outsOk`): a
    // narrower `--outs` (even `''`) cannot leave out an output a signature promises
    let outs_lean = if typed(l, r) {
        format!(
            "(({given_outs} : List Reg) ++ sigL.outRegs.map Prod.fst ++ sigR.outRegs.map Prod.fst).eraseDups"
        )
    } else {
        given_outs
    };
    // the signatures' entry facts (each entailed by one of them, re-checked in stage 2)
    let auto = if typed(l, r) {
        "(A64.Rel.sigBounds sigL ++ A64.Rel.sigBounds sigR).eraseDups"
    } else {
        "[]"
    };
    res.insert("typed".into(), json!(typed(l, r)));
    // `--pre`: a Lean term, or the certificate notation (`x0 <=u x0 + 8*x1`)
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
    // the Lean proposer: the buffers' entry facts from sample runs (no wrap, no overlap with the
    // stack zone or a written buffer), as the Rust proposers put in their certificates
    if !rust && o.cert.is_none() {
        for f in crate::a64_infer::buffer_pre(l, r, outs, zone) {
            let t = crate::relcert::parse_expr(&f, &std::collections::BTreeMap::new())
                .map_err(|e| format!("buffer fact {f}: {e}"))?;
            given_pre.push(crate::relcert::lean(&t));
        }
    }
    let pre = format!("(([{}] : List Tm) ++ {auto})", given_pre.join(", "));
    // the facts every cut gets: the signatures' (typed), else the given entry facts (entry values
    // are fixed, so the checker re-establishes them at each cut from the entry's)
    let cut_facts = if typed(l, r) || given_pre.is_empty() {
        auto.to_string()
    } else {
        pre.clone()
    };
    let outs64: Vec<u64> = outs.iter().map(|&x| x as u64).collect();
    let prepare = format!(
        "fun (X : Cert) => {{ X with outs := (X.outs ++ {outs_lean}).eraseDups, pre := X.pre ++ {pre}, cuts := X.cuts.map fun (C : Cut) => {{ C with facts := {cut_facts} ++ C.facts }} }}"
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
                Some(outs64.clone()),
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
             let ok0 := A64.Rel.check codeL DL eL codeR DR eR X0\n  \
             let X := if ok0 && {k} then A64.Rel.withTable codeL DL eL codeR DR eR X0 else X0\n  \
             let ok := ok0",
            k = o.kernel
        )
    } else if rust {
        res.insert("inference".into(), json!("rust"));
        let start = std::time::Instant::now();
        let proposed = crate::a64_infer::propose(l, r, outs, zone);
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
    let Y := A64.Rel.houdini (prepare cand) codeL DL eL codeR DR eR 8
    (Y, A64.Rel.check codeL DL eL codeR DR eR Y))
    (prepare {{ outs := [], zone := {zone} }}, false)
  let X := if ok && {} then A64.Rel.withTable codeL DL eL codeR DR eR X0 else X0",
            candidates.join(", "),
            o.kernel,
        )
    } else {
        res.insert("inference".into(), json!("lean"));
        // a typed pair: the types' unary facts at the cuts when `infer` finds no certificate
        let f = if typed(l, r) && !o.no_sty {
            "A64.Rel.inferT fnL fnR"
        } else {
            "A64.Rel.infer"
        };
        format!(
            "let (X, ok) := {f} codeL DL eL codeR DR eR {outs_lean} {zone} {pre} {}",
            o.kernel
        )
    };
    // native mode keeps the sampled certificate (`minimize` runs only for the kernel's table); a
    // typed pair's theorem needs the signatures to imply its entry facts (`pre_ok`, `sigPreOk2`),
    // so when they do not, the certificate is minimized (cut facts, then entry facts) as in
    // kernel mode, and kept only if it still checks
    let fit = if !o.kernel && typed(l, r) && o.cert.is_none() {
        "let X := if ok && A64.Rel.uniCount X == 0 && !A64.Rel.sigPreOk2 sigL sigR X.pre then
      let Xm := A64.Rel.minimize X codeL DL eL codeR DR eR
      if A64.Rel.check codeL DL eL codeR DR eR Xm then Xm else X
    else X"
    } else {
        "pure ()"
    };
    let stage1 = format!(
        "{}
#eval show IO Unit from do
  let start ← IO.monoNanosNow
  {make}
  {fit}
  let elapsed := (← IO.monoNanosNow) - start
  IO.println s!\"REL search_ns {{elapsed}}\"
  IO.println s!\"REL verdict {{ok && {}}}\"
  {paths}
  {weaker}
  IO.println s!\"REL cert {{X.toLean}}\"
  IO.println \"REL end\"
  if !ok then
    for l in A64.Rel.explain codeL DL eL codeR DR eR X do IO.println s!\"REL why {{l}}\"
end RelCheck
",
        header(l, r),
        if o.kernel && typed(l, r) {
            "(if A64.Rel.uniCount X > 0 then A64.Rel.checkUV codeL DL eL codeR DR eR X else A64.Rel.checkV codeL DL eL codeR DR eR X)"
        } else if o.kernel {
            "A64.Rel.checkV codeL DL eL codeR DR eR X"
        } else {
            "true"
        },
        paths = if typed(l, r) {
            "IO.println s!\"REL paths {A64.Rel.pathCountU X codeL DL eL codeR DR eR}\"\n  \
             IO.println s!\"REL uni {A64.Rel.uniCount X}\""
        } else {
            "IO.println s!\"REL paths {A64.Rel.pathCount X codeL DL eL codeR DR eR}\""
        },
        weaker = if typed(l, r) {
            "IO.println s!\"REL weaker {A64.Rel.sigWeaker sigL sigR}\""
        } else {
            "pure ()"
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
    if let Some(p) = crate::prove::rel_line(&lr.out, "paths") {
        let nums: Vec<u64> = p
            .trim_matches(|c| c == '(' || c == ')')
            .split(',')
            .filter_map(|x| x.trim().parse().ok())
            .collect();
        if nums.len() == 2 {
            res.insert("paths_max".into(), json!(nums[0]));
            res.insert("paths".into(), json!(nums[1]));
        }
    }
    res.insert("nodes".into(), json!(cert.matches("pcL :=").count()));
    let uni = crate::prove::rel_line(&lr.out, "uni")
        .and_then(|u| u.trim().parse::<u64>().ok())
        .unwrap_or(0);
    if typed(l, r) {
        res.insert("uni_facts".into(), json!(uni));
    }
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
    let weaker = crate::prove::rel_line(&lr.out, "weaker").is_some_and(|w| w.trim() == "true");
    if typed(l, r) {
        res.insert("pre_weaker".into(), json!(weaker));
    }
    prove_cert(o, l, r, &cert, weaker, uni > 0, tmp, res)
}
