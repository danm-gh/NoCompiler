//! AArch64 implementation of [`super::isa::L4Isa`].
//!
//! Reuses `nocompiler_arch::aarch64::{decode_word, format, Style}` and
//! `nocompiler_typed::a64::parse::parse` — no separate decoder or parser.

use std::collections::BTreeSet;
use std::fmt::Write as _;

use nocompiler_arch::aarch64::{Style, decode_word, format as format_a64};
use nocompiler_arch::insn::{Flow, Operand, RegClass};
use nocompiler_core::Addr;

use super::isa::{IsaLean, L4Isa};
use super::{Text, deadstack, hex, pick_chain, split_list, table_thms};

pub(crate) struct A64Isa;

pub(crate) static A64_ISA: A64Isa = A64Isa;

/// All 32 AArch64 general registers (`x0`–`x30`, `sp`), observed when no dead-register map is used.
const ALL_OUTS: &str = "x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15,x16,x17,x18,x19,x20,x21,x22,x23,x24,x25,x26,x27,x28,x29,x30,sp";
const ABI_KEPT: &str = "x19,x20,x21,x22,x23,x24,x25,x26,x27,x28,x29,x30,sp";

const A64_LEAN: IsaLean = IsaLean {
    emachine: 183,
    isa_label: "AArch64",
    page_rules: "LinuxA64.pageRules",
    image_type: "A64Image",
    choice_type: "LinuxA64.Choice",
    coupled_pred: "Linux.CoupledA64",
    fp_binder: "",
    fp_imp_binder: "",
    fp_arg: "",
    init_l: "initM elfL inL chL",
    init_r: "initM elfR inR chR",
    agm_init: "agm_initial h aux entry_eq rfl rfl same_bytes",
    region_ok_imports: "import NoCompiler.Rel.Replacement.Mixed.AArch64Scan",
    region_ok_opens: "open NoCompiler NoCompiler.Rel NoCompiler.Rel.ReplaceMixedA64Scan",
    elf_imports: "import NoCompiler.Rel.Replacement.Mixed.AArch64Scan",
    elf_opens: "open NoCompiler NoCompiler.Deployment NoCompiler.Rel\nopen NoCompiler.Rel.ReplaceMixedElf (PTree getP toByte treeBytes treeBytes_get treeBytes_size patchElf patchBytes patch_size patch_get patchElf_entry patchElf_segmentAt patchOkB byte_patch codeLeBytes)\nopen NoCompiler.Rel.ReplaceMixedA64Elf NoCompiler.Rel.ReplaceMixedA64Scan\nopen NoCompiler.Rel.ReplaceMixed (inRegion_lt dom_mem_single freePre segmentAt_of_covers segCovers treeGet treePatchGet)",
    cfi_imports: "",
    cfi_opens: "open NoCompiler NoCompiler.Deployment NoCompiler.Rel\nopen NoCompiler.Rel.ReplaceMixedElf (PTree getP toByte)\nopen NoCompiler.Rel.ReplaceMixedA64Elf NoCompiler.Rel.ReplaceMixedA64Scan\nopen NoCompiler.Rel.ReplaceMixed (walkT treeGet)",
    hyps_imports: "",
    hyps_opens: "open NoCompiler NoCompiler.Deployment NoCompiler.Rel\nopen NoCompiler.Rel.ReplaceMixedA64Elf NoCompiler.Rel.ReplaceMixedA64Scan\nopen NoCompiler.Rel.ReplaceMixed (scan4 scan4_region freePre)",
    addr_imports: "",
    addr_opens: "open NoCompiler NoCompiler.Deployment NoCompiler.Rel\nopen NoCompiler.Rel.ReplaceMixedElf (PTree getP toByte)\nopen NoCompiler.Rel.ReplaceMixedA64Elf NoCompiler.Rel.ReplaceMixedA64Scan\nopen NoCompiler.Rel.ReplaceMixed (walkT dataLeaf dataFree_of_walk le32At)",
    main_imports: "",
    main_opens: "open NoCompiler NoCompiler.Deployment NoCompiler.Rel\nopen NoCompiler.Rel.ReplaceMixedA64Elf NoCompiler.Rel.ReplaceMixedA64Scan\nopen NoCompiler.Rel.ReplaceMixed (inRegion_lt freePre)",
    multi_elf_imports: "import NoCompiler.Rel.Replacement.Mixed.AArch64Scan",
    multi_elf_opens: "open NoCompiler NoCompiler.Deployment NoCompiler.Rel\nopen NoCompiler.Rel.ReplaceMixedElf (PTree getP toByte treeBytes treeBytes_get treeBytes_size patchElf patchBytes patch_size patch_get patchElf_entry patchElf_segmentAt patchOkB byte_patch codeLeBytes)\nopen NoCompiler.Rel.ReplaceMixedA64Elf NoCompiler.Rel.ReplaceMixedA64Scan\nopen NoCompiler.Rel.ReplaceMixed (inRegion_lt dom_mem_single freePre segmentAt_of_covers segCovers treeGet)",
    no_sys_name: "noSvc",
    agm_pred: "ReplaceMixedGeneric.AgM A64.Lower.isa Z l r",
    seg_of_eq_name: "Seg.ofEq",
};

/// Precheck mirror of `ReplaceMixedA64Scan.addrOk` at `pc`.
fn addr_ok_a64(t: &Text, e: u64, pc: u64) -> bool {
    let Some(w) = t.get(pc, 4) else {
        return true;
    };
    let Some(insn) = decode_word(w, Addr(pc)) else {
        return true;
    };
    let ops = insn.operands();
    match insn.mnemonic {
        "adr" => match ops {
            [Operand::Reg(rd), Operand::Addr(Addr(target))] => {
                rd.class == RegClass::Zr || *target != e
            }
            _ => true,
        },
        "adrp" => match ops {
            [Operand::Reg(rd), Operand::Addr(Addr(hi))] => {
                if rd.class == RegClass::Zr || (e & !0xfff) != *hi {
                    return true;
                }
                let Some(w2) = t.get(pc + 4, 4) else {
                    return false;
                };
                let Some(next) = decode_word(w2, Addr(pc + 4)) else {
                    return false;
                };
                match (next.mnemonic, next.operands()) {
                    ("add", [Operand::Reg(rd2), Operand::Reg(rn2), Operand::Imm(imm)]) => {
                        rd2.num == rd.num
                            && rd2.class == RegClass::Gpr
                            && rn2.num == rd.num
                            && rn2.class == RegClass::Gpr
                            && hi.wrapping_add(*imm as u64) != e
                    }
                    ("ldr", [Operand::Reg(rt), Operand::Mem(m)]) => {
                        rt.num == rd.num
                            && rt.class == RegClass::Gpr
                            && m.base
                                .is_some_and(|b| b.num == rd.num && b.class == RegClass::Gpr)
                            && m.index.is_none()
                    }
                    _ => false,
                }
            }
            _ => true,
        },
        _ => true,
    }
}

/// Find the exported left/right namespaces in an AArch64 `Stage1.lean` (`open <ns> in\ndef sigL ...`).
fn find_stage1_ns(stage1: &str, side: &str) -> Result<String, String> {
    let target = format!("def sig{side} : Typed.Sig :=");
    let lines: Vec<&str> = stage1.lines().collect();
    for (i, line) in lines.iter().enumerate() {
        if line.starts_with(&target)
            && i > 0
            && let Some(rest) = lines[i - 1].trim().strip_prefix("open ")
            && let Some(ns) = rest.strip_suffix(" in")
        {
            return Ok(ns.trim().to_owned());
        }
    }
    Err(format!("Stage1.lean: no `open <ns> in` before `{target}`"))
}

impl L4Isa for A64Isa {
    fn target_name(&self) -> &'static str {
        "aarch64"
    }

    fn lean(&self) -> &'static IsaLean {
        &A64_LEAN
    }

    fn all_outs(&self) -> &'static str {
        ALL_OUTS
    }

    fn abi_outs(&self, results: Option<&[u8]>) -> String {
        match results {
            Some(o) => o.iter().map(|r| format!("x{r},")).collect::<String>() + ABI_KEPT,
            None => ALL_OUTS.into(),
        }
    }

    fn obs_list(&self, closed: bool, results: Option<&[u8]>) -> String {
        let v: Vec<u8> = match results {
            Some(r) if closed => r
                .iter()
                .copied()
                .chain([19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31])
                .collect(),
            _ => (0..32).collect(),
        };
        v.iter().map(u8::to_string).collect::<Vec<_>>().join(", ")
    }

    fn sig_outs(&self, src: &str, fname: &str) -> Option<Vec<u8>> {
        let prog = nocompiler_typed::a64::parse::parse(src).ok()?;
        let (sig, _) = prog.sigs.iter().find(|(s, _)| s.name == fname)?;
        sig.outs
            .iter()
            .map(|o| (0..=7).contains(&o.reg.0).then_some(o.reg.0))
            .collect()
    }

    fn disassemble_region(
        &self,
        text: &Text,
        header: &[&str],
        fname: &str,
        lo: u64,
        hi: u64,
    ) -> Result<String, String> {
        let in_region = |x: u64| lo <= x && x < hi;
        let mut instrs = Vec::new();
        let mut targets = BTreeSet::new();
        for pc in (lo..hi).step_by(4) {
            let w = text.get(pc, 4).ok_or("region outside the text")?;
            let insn = decode_word(w, Addr(pc))
                .ok_or_else(|| format!("{}: undecodable AArch64 word ({w:#010x})", hex(pc)))?;
            match insn.flow {
                Flow::Branch(Addr(t)) | Flow::CondBranch(Addr(t)) => {
                    if !in_region(t) {
                        return Err(format!("{}: static branch out of the region", hex(pc)));
                    }
                    targets.insert(t);
                }
                Flow::Call(_) | Flow::IndirectCall | Flow::IndirectBranch | Flow::Syscall => {
                    return Err(format!(
                        "{}: unsupported control transfer `{}` in leaf region",
                        hex(pc),
                        insn.mnemonic
                    ));
                }
                Flow::Next | Flow::Return | Flow::Trap => {}
            }
            instrs.push((pc, insn));
        }
        let mut orig = String::new();
        for l in header {
            let _ = writeln!(orig, "{l}");
        }
        let _ = writeln!(orig, "\t.text\n\t.globl\t{fname}\n\t.p2align\t2\n{fname}:");
        for (pc, insn) in &instrs {
            if targets.contains(pc) {
                let _ = writeln!(orig, ".Lt{pc:x}:");
            }
            let mut s = format_a64(insn, Style::default());
            if let Flow::Branch(Addr(t)) | Flow::CondBranch(Addr(t)) = insn.flow {
                let h = hex(t);
                if let Some(prefix) = s.strip_suffix(&h) {
                    s = format!("{prefix}.Lt{t:x}");
                }
            }
            let _ = writeln!(orig, "\t{s}");
        }
        Ok(orig)
    }

    fn check_linked_region(&self, image: &Text, lo: u64, hi: u64) -> Result<Vec<u32>, String> {
        let mut words = Vec::new();
        for pc in (lo..hi).step_by(4) {
            let w = image
                .get(pc, 4)
                .ok_or("linked candidate region is truncated")?;
            let insn = decode_word(w, Addr(pc))
                .ok_or_else(|| format!("{}: invalid linked candidate word", hex(pc)))?;
            let dep = match insn.flow {
                Flow::Branch(Addr(t)) | Flow::CondBranch(Addr(t)) => Some((t, "control flow")),
                Flow::Call(Addr(t)) => Some((t, "call target")),
                _ => match insn.mnemonic {
                    "adr" | "adrp" => insn.operands().iter().find_map(|op| match op {
                        Operand::Addr(Addr(t)) => Some((*t, "data")),
                        _ => None,
                    }),
                    _ => None,
                },
            };
            if let Some((addr, kind)) = dep.filter(|(a, _)| !(lo..hi).contains(a)) {
                return Err(format!(
                    "linked candidate requires external {kind} at {} (instruction {})",
                    hex(addr),
                    hex(pc)
                ));
            }
            words.push(w);
        }
        Ok(words)
    }

    fn call_sites(&self, text: &Text, a: u64, b: u64, entry: u64) -> BTreeSet<u64> {
        let mut sites = BTreeSet::new();
        for pc in (a..b).step_by(4) {
            if let Some(w) = text.get(pc, 4)
                && let Some(insn) = decode_word(w, Addr(pc))
                && matches!(insn.flow, Flow::Call(Addr(t)) if t == entry)
            {
                sites.insert(pc);
            }
        }
        sites
    }

    fn precheck_text(&self, text: &Text, lo: u64, hi: u64) -> (BTreeSet<u64>, Vec<String>) {
        let in_region = |x: u64| lo <= x && x < hi;
        let mut sites = BTreeSet::new();
        let mut problems = Vec::new();
        for pc in (text.base..text.base + text.size).step_by(4) {
            let Some(w) = text.get(pc, 4) else {
                continue;
            };
            let Some(insn) = decode_word(w, Addr(pc)) else {
                continue;
            };
            if let Flow::Call(Addr(t)) = insn.flow
                && t == lo
            {
                if in_region(pc + 4) {
                    problems.push(format!(
                        "call site {}: return address lies in the region (callOk)",
                        hex(pc)
                    ));
                }
                sites.insert(pc);
            }
            if in_region(pc) {
                match insn.flow {
                    Flow::Syscall => {
                        problems.push(format!("{}: svc inside the region (noSvc)", hex(pc)))
                    }
                    Flow::Return => {}
                    Flow::Next => {
                        if !in_region(pc + 4) {
                            problems.push(format!(
                                "{}: instruction falls through past region end (regionOk)",
                                hex(pc)
                            ));
                        }
                    }
                    Flow::Branch(Addr(t)) => {
                        if !in_region(t) || (t - lo) % 4 != 0 {
                            problems.push(format!(
                                "{}: branch target {} leaves region (regionOk)",
                                hex(pc),
                                hex(t)
                            ));
                        }
                    }
                    Flow::CondBranch(Addr(t)) => {
                        if !in_region(t) || (t - lo) % 4 != 0 || !in_region(pc + 4) {
                            problems.push(format!(
                                "{}: conditional branch leaves region (regionOk)",
                                hex(pc)
                            ));
                        }
                    }
                    Flow::Call(_) | Flow::IndirectCall | Flow::IndirectBranch | Flow::Trap => {
                        problems.push(format!(
                            "{}: unsupported control flow inside region (regionOk)",
                            hex(pc)
                        ));
                    }
                }
                continue;
            }
            match insn.flow {
                Flow::Next => {
                    if in_region(pc + 4) {
                        problems.push(format!(
                            "{}: falls through into the region (cfiCallOk)",
                            hex(pc)
                        ));
                    }
                }
                Flow::CondBranch(Addr(t)) => {
                    if in_region(pc + 4) {
                        problems.push(format!(
                            "{}: falls through into the region (cfiCallOk)",
                            hex(pc)
                        ));
                    }
                    if in_region(t) {
                        problems.push(format!(
                            "{}: conditional branch into the region (cfiCallOk)",
                            hex(pc)
                        ));
                    }
                }
                Flow::Branch(Addr(t)) => {
                    if in_region(t) {
                        problems.push(format!(
                            "{}: static branch into the region (cfiCallOk)",
                            hex(pc)
                        ));
                    }
                }
                Flow::Call(Addr(t)) => {
                    if in_region(t) && t != lo {
                        problems.push(format!(
                            "{}: bl into middle of the region (cfiCallOk)",
                            hex(pc)
                        ));
                    }
                }
                Flow::IndirectBranch
                | Flow::IndirectCall
                | Flow::Return
                | Flow::Trap
                | Flow::Syscall => {}
            }
            if !addr_ok_a64(text, lo, pc) {
                problems.push(format!(
                    "{}: adr/adrp pair may materialize the entry (addrOk)",
                    hex(pc)
                ));
            }
        }
        (sites, problems)
    }

    fn dead_regs(
        &self,
        spec: Option<&str>,
        _outs: Option<&[u8]>,
    ) -> Result<Option<BTreeSet<u8>>, String> {
        if spec.is_some() {
            return Err("--dead-regs is not yet supported for AArch64".into());
        }
        Ok(None)
    }

    fn dead_map(
        &self,
        _text: &Text,
        _rets: &[u64],
        _k0: &BTreeSet<u8>,
        _lo: u64,
        _hi: u64,
    ) -> Option<Vec<(u64, Vec<u8>)>> {
        None
    }

    fn dead_map_x(
        &self,
        _text: &Text,
        _elf_bytes: &[u8],
        _rets: &[u64],
        _k0: &BTreeSet<u8>,
        _lo: u64,
        _hi: u64,
    ) -> Option<(Vec<(u64, Vec<u8>)>, Vec<u64>)> {
        None
    }

    fn stack_map(
        &self,
        _text: &Text,
        _elf_bytes: &[u8],
        _rets: &[u64],
        _dead: &[(u64, Vec<u8>)],
        _zone: u64,
        _lo: u64,
        _hi: u64,
    ) -> Result<deadstack::StackMapX, String> {
        Err("--stack-zone > 0 is not yet supported for AArch64".into())
    }

    fn stage1_exports(&self, stage1: &str, p: &str) -> Result<String, String> {
        let ns_l = find_stage1_ns(stage1, "L")?;
        let ns_r = find_stage1_ns(stage1, "R")?;
        let start_tok = format!("namespace {ns_l}");
        let end_tok = format!("end {ns_r}");
        let a = stage1
            .find(&start_tok)
            .ok_or_else(|| format!("Stage1.lean: no `{start_tok}`"))?;
        let b = stage1
            .find(&end_tok)
            .ok_or_else(|| format!("Stage1.lean: no `{end_tok}`"))?;
        Ok(stage1[a..b + end_tok.len()]
            .replace(&ns_l, &format!("{p}.Left"))
            .replace(&ns_r, &format!("{p}.Right")))
    }

    fn region_module(
        &self,
        p: &str,
        stage1: &str,
        cert: Option<&str>,
        fname: &str,
        orig: &str,
        cand: &str,
        infer: &str,
    ) -> Result<String, String> {
        let exports = self.stage1_exports(stage1, p)?;
        let line = |pre: &str| {
            stage1
                .lines()
                .find(|l| l.starts_with(pre))
                .map(str::to_owned)
                .ok_or(format!("Stage1.lean: no `{pre}`"))
        };
        Ok(format!(
            "import NoCompiler.ISA.AArch64.Rel.SigPre\nimport NoCompiler.ISA.AArch64.Typed.Checker.Soundness\nset_option maxRecDepth 200000\nset_option maxHeartbeats 0\n\n\
/-!\nGenerated by `nocompiler-rel l4` (crates/nocompiler-rel/src/l4gen.rs): `nocompiler-rel prove orig.s:{fname} {cand}:{fname} --target aarch64 --outs <all 32> --zone 0 --infer {infer} --kernel`,\n\
both sides linked at the region's address (`orig.s`: the region of `{orig}`, disassembled).\nThe typed exports `Left` (the original's words)\n\
and `Right` (the candidate), and the region certificate `R.cert` (none when a hand-written region\n\
proof replaces it).\n-/\n\
{exports}\n\nnamespace {p}.R\nopen NoCompiler NoCompiler.Rel\n{code_l}\n{code_r}\nopen {p}.Left in\ndef fnL : A64.Fn := fn_{fname}\nopen {p}.Right in\ndef fnR : A64.Fn := fn_{fname}\n\
{tabs}\nend {p}.R\n",
            code_l = line("def codeL : Code")?,
            code_r = line("def codeR : Code")?,
            tabs = match cert {
                Some(c) => table_thms(c.trim())?,
                None => String::new(),
            },
        ))
    }

    fn sig_pre_thms(&self, cert: &str) -> Result<String, String> {
        let dec = nocompiler_typed::prove::decide_tactic();
        let (_, pres) = split_list(cert, "pre := [", "pre")?;
        let mut t = String::new();
        let mut names = Vec::new();
        for k in 0..pres.len() {
            t += &format!(
                "theorem pre_ok_{k} : (A64.Rel.sigEntails fnL.sig pre_{k} || A64.Rel.sigEntails fnR.sig pre_{k}) = true := by\n  {dec}\n\n"
            );
            names.push(format!("pre_ok_{k}"));
        }
        let list: Vec<String> = (0..pres.len()).map(|k| format!("pre_{k}")).collect();
        t += &format!(
            "theorem sig_pre : A64.Rel.sigPreOk2 fnL.sig fnR.sig cert.pre = true := by\n  unfold A64.Rel.sigPreOk2\n  rw [show cert.pre = [{}] from rfl]\n  simp only [List.all_cons, List.all_nil{}{}]\n",
            list.join(", "),
            names.iter().map(|n| format!(", {n}")).collect::<String>(),
            ", Bool.and_true"
        );
        Ok(t)
    }

    fn region_ok_body(&self, sig_pre: &str) -> String {
        let dec = nocompiler_typed::prove::decide_tactic();
        format!(
            "theorem left_ok : (A64.Rel.typedLeafOk fnL codeL && fnL.callees.isEmpty) = true := by {dec}\n\n\
theorem right_ok : (A64.Rel.typedLeafOk fnR codeR && fnR.callees.isEmpty) = true := by {dec}\n\n\
theorem rel_ok : A64.Rel.checkUV codeL (regionDL fnL []) fnL.entry codeR (regionDR fnR []) fnR.entry cert =\n    true := by\n  {dec}\n\n\
theorem uni_ok : A64.Rel.uniOkWith fnL fnR cert = true := by {dec}\n\n\
{sig_pre}\n\
theorem sig_ok : A64.Rel.sigPreOk2 fnL.sig fnR.sig cert.pre = true ∧ A64.Rel.sigWeaker fnL.sig fnR.sig = true ∧\n    fnR.sig.memFree = true := by\n  refine ⟨sig_pre, ?_, ?_⟩ <;> {dec}\n\n\
theorem pure_ok : (codeL.base == fnL.entry && codeL.words.size == fnL.size &&\n    codeR.base == fnR.entry && codeR.words.size == fnR.size &&\n    noFlagsAuxCode codeL && noFlagsAuxCode codeR) = true := by\n  {dec}\n\n\
theorem region_ok : regionChecks codeL codeR fnL fnR cert = true := by\n  unfold regionChecks\n  have hl := left_ok\n  have hr := right_ok\n  have hp := pure_ok\n  simp only [Bool.and_eq_true] at hl hr hp ⊢\n  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hl.1, hl.2⟩, hr.1⟩, hr.2⟩, rel_ok⟩, uni_ok⟩,\n    sig_ok.1⟩, sig_ok.2.1⟩, sig_ok.2.2⟩, hp.1.1.1.1.1⟩, hp.1.1.1.1.2⟩,\n    hp.1.1.1.2⟩, hp.1.1.2⟩, hp.1.2⟩, hp.2⟩"
        )
    }

    fn elf_fetch_before(&self, _base: u64, _lo: u64) -> String {
        String::new()
    }

    fn elf_hfetch_proof(&self, jlo: u64, len: u64) -> String {
        format!(
            "  rw [region_eq] at h; rw [fetchL, fetchR]\n  exact fetchG_eq_outside (JLO := {}) (len := {len}) (by decide) (by decide) (by decide)\n    (by decide) (by decide) (fun _ hj => getL_getR hj) pc h",
            hex(jlo)
        )
    }

    fn elf_invm_expr(&self, p: &str) -> String {
        format!(
            "InvMM E imgL imgR fullDom (initM elfL inL chL) Z\n        [typedSeg T {p}.RegionOk.region_ok tab_ok outs_ok zone_ok noFp_ok bindL bindR dom_ok entry_ok]"
        )
    }

    fn elf_l4_proof(&self, p: &str, _rd_arg: &str) -> String {
        format!(
            "  ⟨imageLoaded_of (img := imgL) fun i hi => byteL i (imgL_size ▸ hi),\n    imageLoaded_of (img := imgR) fun i hi => byteR i (imgR_size ▸ hi),\n    refineMR T {p}.RegionOk.region_ok tab_ok outs_ok zone_ok noFp_ok bindL bindR dom_ok\n      entry_ok hfetch (fun _ _ => fullDom_mem _) (agm_initial h aux entry_eq rfl rfl same_bytes)\n      hsafe hterm hcfi hentry hmiss hsys⟩"
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn cfi_body(
        &self,
        tcs: &[(u64, u64)],
        base: u64,
        t0: u64,
        tsz: u64,
        fsize: u64,
        d: u64,
        lo: u64,
        sites_l: &str,
    ) -> String {
        let mut out = format!(
            "/-- The call sites (`bl` targeting `{}`). -/\ndef callSites : List Word := {sites_l}\n\n",
            hex(lo)
        );
        for (i, (a, b)) in tcs.iter().enumerate() {
            let _ = writeln!(
                out,
                "theorem walk_{i} : walkT (chkLeaf {} {} {} D {} callSites {a2} {b2}) {a2} {b2} {d} origTree 0 0 = true := by\n  decide +kernel\n",
                hex(base),
                hex(t0),
                hex(tsz),
                hex(lo),
                a2 = hex(*a),
                b2 = hex(*b)
            );
        }
        let _ = writeln!(
            out,
            "theorem walks (x : Nat) (h1 : {} ≤ x) (h2 : x < {} + {}) : ∃ lo hi, lo ≤ x ∧ x < hi ∧\n    walkT (chkLeaf {} {} {} D {} callSites lo hi) lo hi {d} origTree 0 0 = true := by",
            hex(t0),
            hex(t0),
            hex(tsz),
            hex(base),
            hex(t0),
            hex(tsz),
            hex(lo)
        );
        pick_chain(&mut out, tcs, "walk");
        let _ = write!(
            out,
            "\ntheorem getL_tree : getL = treeGet {d} origTree {} {} {fsize} := by\n  funext j; rfl\n\n\
theorem fnL_entry_cfi : fnL.entry = {} := by decide +kernel\n\n\
/-- **Unified CFI + static-call scan**: outside `D`, static successors leave `D` or enter `fnL.entry` from `callSites`. -/\n\
theorem scan_calls (pc : Word) : cfiCallOk imgL.fetch (regionDL fnL []) fnL.entry callSites pc = true := by\n  \
  rw [regD, fetchL, getL_tree, fnL_entry_cfi]\n  \
  exact cfiCallOk_of_walks (by decide) (by decide) (by decide) (by decide) walks pc\n\n\
theorem scan (pc : Word) : cfiOk imgL.fetch (regionDL fnL []) fnL.entry pc = true := by\n  \
  exact cfiOk_of_cfiCallOk (scan_calls pc)",
            hex(t0),
            hex(tsz),
            hex(lo)
        );
        out
    }

    #[allow(clippy::too_many_arguments)]
    fn hyps_body(
        &self,
        p: &str,
        base: u64,
        lo: u64,
        len: u64,
        nw: u64,
        _nh: u64,
        _sites_l: &str,
        entry: u64,
        free: &str,
        pre_param: &str,
        pre_arg: &str,
    ) -> String {
        format!(
            "/-- The call sites (`bl` targeting `{lo_h}`). -/\n\
abbrev callSites : List Word := {p}.Cfi.callSites\n\n\
theorem fnL_entry : fnL.entry = {lo_h} := by decide +kernel\n\n\
theorem calls_all : callSites.all (callOk (fetchG getL {base_h}) [({lo_h}, {len})] {lo_h}) = true := by\n  \
  decide +kernel\n\n\
theorem calls_ok : ∀ pc ∈ callSites, callOk imgL.fetch (regionDL fnL []) fnL.entry pc = true := by\n  \
  rw [region_eq, fetchL, fnL_entry]; exact List.all_eq_true.mp calls_all\n\n\
theorem region_scan : scan4 (regionOk (fetchG getL {base_h}) [({lo_h}, {len})] {lo_h}) {lo_h} {nw} = true := by\n  \
  decide +kernel\n\n\
theorem region_ok' : ∀ pc, (regionDL fnL []).mem pc → (pc - fnL.entry).toNat % 4 = 0 →\n    \
  regionOk imgL.fetch (regionDL fnL []) fnL.entry pc = true := by\n  \
  rw [region_eq, fetchL, fnL_entry]; exact scan4_region region_scan (by decide)\n\n\
{free}\n\
theorem entry_mem : (regionDL fnL []).mem fnL.entry := by rw [region_eq, fnL_entry]; decide\n\n\
/-- The process starts outside the region. -/\n\
theorem entry_out : ¬ (regionDL fnL []).mem elfL.entry := by\n  \
  rw [region_eq, show elfL.entry = {entry_h} from rfl]; decide\n\n\
theorem init_out {{inL : Linux.Input}} {{chL : LinuxA64.Choice}} :\n    \
  EntInv (regionDL fnL []) fnL.entry (initM elfL inL chL) :=\n  \
  entInv_of_out entry_out\n\n\
/-- **H-entry**, from the checks, the CFI+call scan, H-dyn and the input contracts H-call and H-callsp. -/\n\
theorem entry (E : SysEnv) {{inL : Linux.Input}} {{chL : LinuxA64.Choice}}\n    \
  (T : Typed.TokEnv)\n    \
  (hdyn : DynHyp E imgL fullDom (initM elfL inL chL) (regionDL fnL []) fnL.entry)\n    \
  (hcall : CallHyp E imgL fullDom (initM elfL inL chL) (regionDL fnL []) fnL.entry callSites)\n    \
  (hsp : CallSpHyp E imgL fullDom (initM elfL inL chL) callSites){pre_param} :\n    \
  EntryHypM E imgL fullDom (initM elfL inL chL) fnL T :=\n  \
  entryHyp_of_scanP T (cfiHyp_of_scan {p}.Cfi.scan ({p}.Cfi.atEntry0 inL chL) hdyn)\n    \
    {p}.Cfi.scan_calls region_ok' calls_ok {pre_arg} entry_mem init_out hcall hsp\n\n\
theorem noEcall_scan : scan4 (noSvc (fetchG getL {base_h})) {lo_h} {nw} = true := by\n  \
  decide +kernel\n\n\
theorem noEcall_ok : ∀ pc, (regionDL fnL []).mem pc → noSvc imgL.fetch pc = true := by\n  \
  intro pc hmem\n  \
  rw [region_eq] at hmem; rw [fetchL]\n  \
  by_cases hal : (pc - {lo_h}).toNat % 4 = 0\n  \
  · exact scan4_region noEcall_scan (by decide) pc hmem hal\n  \
  · unfold noSvc fetchG ReplaceMixedScan.fetchW4\n    \
    have hoff : (pc - {base_h}).toNat % 4 ≠ 0 := by\n      \
      have h1 := BitVec.toNat_sub pc {lo_h}\n      \
      have h2 := BitVec.toNat_sub pc {base_h}\n      \
      have hpc := pc.isLt\n      \
      simp only [BitVec.toNat_ofNat] at h1 h2\n      \
      omega\n    \
    dsimp only; rw [ite_eq_left_iff.mpr (fun hc => absurd hoff hc)]; rfl\n\n\
/-- **H-sys**, from environment locality (environment assumption) and the input contract H-sysmiss. -/\n\
theorem sys (E : SysEnv) {{inL : Linux.Input}} {{chL : LinuxA64.Choice}}\n    \
  (hloc : EnvLocal E linuxFoot)\n    \
  (hmiss : SysMissHyp E imgL fullDom (initM elfL inL chL) linuxFoot Z) :\n    \
  SysHypM E imgL imgR fullDom (initM elfL inL chL) Z :=\n  \
  sysHyp_of_local hloc hmiss noEcall_ok hfetch",
            lo_h = hex(lo),
            base_h = hex(base),
            entry_h = hex(entry),
        )
    }

    fn multi_hfetch_proof(
        &self,
        p1: &str,
        base: u64,
        rs: &[(u64, u64)],
        _prevs: &[String],
    ) -> String {
        let mut rcases_d = String::new();
        for (i, _) in rs.iter().enumerate() {
            if i > 0 {
                rcases_d.push_str(" | ");
            }
            let _ = write!(rcases_d, "⟨rfl, rfl⟩");
        }
        let mut hjs = String::new();
        for (i, (lo, hi)) in rs.iter().enumerate() {
            let k = i + 1;
            let len = hi - lo;
            let _ = writeln!(hjs, "    have hj{k} := hj {} {len} (by simp [D])", hex(*lo));
        }
        let fetch_l = if p1.is_empty() {
            "fetchL".to_owned()
        } else {
            format!("{p1}.Elf.fetchL")
        };
        format!(
            "  rw [{fetch_l}, fetchR]\n  \
refine fetchG_eq_outside_list (base := {}) (D := D) (by decide) (fun lo len hm => by\n    \
simp only [D, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm\n    \
rcases hm with {rcases_d} <;> decide) (fun j hj => by\n\
{hjs}    apply getL_getR <;> bv_omega) pc h",
            hex(base),
        )
    }

    fn straddle_prev(&self, _r_lo: u64) -> Option<u64> {
        None
    }

    fn cfi_scan_ty(&self, fn_l: &str, sites: &str) -> String {
        format!("∀ pc, cfiCallOk imgL.fetch (regionDL {fn_l} []) {fn_l}.entry {sites} pc = true")
    }

    fn call_scan_ty(&self, fn_l: &str, sites: &str) -> String {
        format!("∀ pc ∈ {sites}, callOk imgL.fetch (regionDL {fn_l} []) {fn_l}.entry pc = true")
    }

    fn cfi_from_scan(&self, _reg_eq: &str, hscan_cfi: &str) -> String {
        format!("(fun pc => cfiOk_of_cfiCallOk ({hscan_cfi} pc))")
    }

    fn entry_from_scan(
        &self,
        hcfi_term: &str,
        hscan_cfi: &str,
        _zero_out: &str,
        hscan_reg: &str,
        hscan_calls: &str,
        pre_arg: &str,
        entry_mem: &str,
        init_out: &str,
        hcall: &str,
        hcallsp: &str,
    ) -> String {
        format!(
            "entryHyp_of_scanP T {hcfi_term} {hscan_cfi} {hscan_reg} {hscan_calls} {pre_arg} {entry_mem} {init_out} {hcall} {hcallsp}"
        )
    }

    fn multi_entry_term(&self, entry_term: &str) -> String {
        format!("fun l hr hl hpc => ({entry_term}) l hr hl.2 hpc")
    }

    fn static_succs(&self, text: &Text, pc: u64) -> Option<(u64, Vec<u64>)> {
        let w = text.get(pc, 4)?;
        let insn = decode_word(w, Addr(pc))?;
        let mut out = Vec::new();
        match insn.flow {
            Flow::Next | Flow::Syscall | Flow::IndirectCall => out.push(pc + 4),
            Flow::Branch(Addr(t)) => out.push(t),
            Flow::CondBranch(Addr(t)) => {
                out.push(pc + 4);
                out.push(t);
            }
            Flow::Call(Addr(t)) => {
                out.push(pc + 4);
                out.push(t);
            }
            Flow::Return | Flow::IndirectBranch | Flow::Trap => {}
        }
        Some((4, out))
    }

    fn max_jump_range(&self) -> u64 {
        0x0800_0000
    }

    fn encode_jump(&self, from: u64, to: u64) -> Result<Vec<u8>, String> {
        let diff = to as i128 - from as i128;
        if diff % 4 != 0 {
            return Err(format!(
                "AArch64 branch target {} from {} is not 4-aligned",
                hex(to),
                hex(from)
            ));
        }
        if !(-(0x0800_0000i128)..0x0800_0000i128).contains(&diff) {
            return Err(format!(
                "AArch64 branch target {} is out of ±128 MiB range from {}",
                hex(to),
                hex(from)
            ));
        }
        let imm26 = ((diff >> 2) as i32 as u32) & 0x03ff_ffff;
        let w = 0x1400_0000u32 | imm26;
        match decode_word(w, Addr(from)) {
            Some(insn) if matches!(insn.flow, Flow::Branch(Addr(t)) if t == to) => {
                Ok(w.to_le_bytes().to_vec())
            }
            other => Err(format!(
                "internal error: encoded AArch64 branch {w:#010x} decoded to {other:?}"
            )),
        }
    }

    fn nop_pad(&self, bytes: u64) -> Result<Vec<u8>, String> {
        if bytes % 4 != 0 {
            return Err(format!("AArch64 NOP pad length {bytes} is not 4-aligned"));
        }
        let mut out = Vec::with_capacity(bytes as usize);
        for _ in 0..(bytes / 4) {
            out.extend_from_slice(&0xd503_201fu32.to_le_bytes()); // nop
        }
        Ok(out)
    }

    fn displaced_prefix(
        &self,
        text: &Text,
        slot_lo: u64,
        slot_hi: u64,
        min_bytes: u64,
    ) -> Result<(u64, Vec<u8>), String> {
        let need = min_bytes.div_ceil(4) * 4;
        if slot_lo + need > slot_hi {
            return Err(format!(
                "slot [{}, {}) is too small for hot-patch branch ({need} bytes)",
                hex(slot_lo),
                hex(slot_hi)
            ));
        }
        let mut bytes = Vec::with_capacity(need as usize);
        for pc in (slot_lo..slot_lo + need).step_by(4) {
            let w = text
                .get(pc, 4)
                .ok_or_else(|| format!("{}: truncated displaced prologue", hex(pc)))?;
            let insn = decode_word(w, Addr(pc))
                .ok_or_else(|| format!("{}: undecodable displaced word", hex(pc)))?;
            let pc_rel = !matches!(insn.flow, Flow::Next)
                || matches!(insn.mnemonic, "adr" | "adrp")
                || insn
                    .operands()
                    .iter()
                    .any(|op| matches!(op, Operand::Addr(_)));
            if pc_rel {
                return Err(format!(
                    "{}: displaced prologue instruction `{}` is PC-relative or control-flow",
                    hex(pc),
                    insn.mnemonic
                ));
            }
            bytes.extend_from_slice(&w.to_le_bytes());
        }
        Ok((need, bytes))
    }

    fn precheck_placement(&self, text: &Text, place_lo: u64, place_hi: u64) -> Vec<String> {
        let in_place = |x: u64| place_lo <= x && x < place_hi;
        let mut problems = Vec::new();
        for pc in (text.base..text.base + text.size).step_by(4) {
            if in_place(pc) {
                continue;
            }
            let Some(w) = text.get(pc, 4) else {
                continue;
            };
            let Some(insn) = decode_word(w, Addr(pc)) else {
                continue;
            };
            match insn.flow {
                Flow::Next => {
                    if in_place(pc + 4) {
                        problems.push(format!("{}: falls through into placement", hex(pc)));
                    }
                }
                Flow::CondBranch(Addr(t)) => {
                    if in_place(pc + 4) {
                        problems.push(format!("{}: falls through into placement", hex(pc)));
                    }
                    if in_place(t) {
                        problems.push(format!("{}: static branch into placement", hex(pc)));
                    }
                }
                Flow::Branch(Addr(t)) | Flow::Call(Addr(t)) => {
                    if in_place(t) {
                        problems.push(format!("{}: static jump/call into placement", hex(pc)));
                    }
                }
                Flow::IndirectBranch
                | Flow::IndirectCall
                | Flow::Return
                | Flow::Trap
                | Flow::Syscall => {}
            }
            if !addr_ok_a64(text, place_lo, pc) {
                problems.push(format!(
                    "{}: adr/adrp pair may materialize placement",
                    hex(pc)
                ));
            }
        }
        problems
    }

    fn oop_ns(&self) -> &'static str {
        "NoCompiler.Rel.ReplaceMixedOutOfPlaceA64"
    }

    fn oop_cfi_scan_ty(&self, dom: &str, fn_l: &str, sites: &str) -> String {
        format!("∀ pc, cfiCallOk imgL.fetch ({dom}) {fn_l}.entry {sites} pc = true")
    }

    fn oop_call_scan_ty(&self, dom: &str, fn_l: &str, sites: &str) -> String {
        format!("∀ pc ∈ {sites}, callOk imgL.fetch ({dom}) {fn_l}.entry pc = true")
    }

    fn oop_pre_param(&self, fn_l: &str, dom: &str, binder: &str) -> String {
        format!(
            "\n    ({binder} : NoCompiler.Rel.ReplaceMixedOutOfPlaceA64.PreHypOOP E imgL fullDom (initM elfL inL chL) {fn_l} ({dom}) T)"
        )
    }

    fn oop_pre_arg(&self, free: bool, free_ok: &str, binder: &str) -> String {
        if free {
            format!("(NoCompiler.Rel.ReplaceMixedOutOfPlaceA64.preHypOOP_of_free {free_ok})")
        } else {
            binder.to_owned()
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn oop_inv_term(
        &self,
        disj: &str,
        ent_mem: &str,
        hcfi: &str,
        hscan_cfi: &str,
        _zero_out: &str,
        hscan_reg: &str,
        hscan_calls: &str,
        entry_out: &str,
        hcall: &str,
        hcallsp: &str,
        reach: &str,
    ) -> String {
        format!(
            "NoCompiler.Rel.ReplaceMixedOutOfPlaceA64.entInvOOP_reached {disj} {ent_mem} {hcfi} {hscan_cfi} {hscan_reg} {hscan_calls} {entry_out} {hcall} {hcallsp} {reach}"
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn oop_entry_term(
        &self,
        disj: &str,
        ent_mem: &str,
        hcfi: &str,
        hscan_cfi: &str,
        _zero_out: &str,
        hscan_reg: &str,
        hscan_calls: &str,
        pre_arg: &str,
        entry_out: &str,
        hcall: &str,
        hcallsp: &str,
    ) -> String {
        format!(
            "NoCompiler.Rel.ReplaceMixedOutOfPlaceA64.entryHypOOP_of_scanP T {disj} {ent_mem} {hcfi} {hscan_cfi} {hscan_reg} {hscan_calls} {pre_arg} {entry_out} {hcall} {hcallsp}"
        )
    }

    fn live_pred(&self) -> &'static str {
        "ReplaceMixedA64.live"
    }

    fn pc_of(&self) -> &'static str {
        "l.pc"
    }
}

#[cfg(test)]
mod tests {
    use std::path::PathBuf;

    use super::*;
    use crate::l4gen::isa::{EM_AARCH64, isa_for_machine};
    use crate::l4gen::{find_symbol, l4_hypothesis_kind, parse_elf};
    use nocompiler_proof::report::AssumptionKind;

    fn root() -> PathBuf {
        PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..")
    }

    fn text_from_words(base: u64, words: &[u32]) -> Vec<u8> {
        let mut out = Vec::with_capacity(words.len() * 4);
        for w in words {
            out.extend_from_slice(&w.to_le_bytes());
        }
        let _ = base;
        out
    }

    #[test]
    fn caller2_a64_elf_scans_clean() {
        let elf_path = root().join("examples/l4gen/caller2_a64.elf");
        if !elf_path.is_file() {
            return;
        }
        let bytes = std::fs::read(&elf_path).unwrap();
        let elf = parse_elf(bytes).unwrap();
        assert_eq!(elf.machine, EM_AARCH64);
        let isa = isa_for_machine(elf.machine).unwrap();
        assert_eq!(isa.target_name(), "aarch64");
        let ts = elf.segs.iter().find(|s| s.flags & 1 != 0).unwrap();
        let text = Text {
            bytes: &elf.bytes,
            base: ts.vaddr,
            off: ts.off,
            size: ts.filesz,
        };
        for (sym, expected_calls) in [("inc3", 2usize), ("mul5", 1usize)] {
            let (lo, sz) = find_symbol(&elf.bytes, sym).unwrap();
            let (sites, problems) = isa.precheck_text(&text, lo, lo + sz);
            assert!(problems.is_empty(), "{sym}: {problems:?}");
            assert_eq!(sites.len(), expected_calls, "{sym}: {sites:?}");
            let asm = isa
                .disassemble_region(&text, &["#: fn inc3(x0) -> x0"], sym, lo, lo + sz)
                .unwrap();
            assert!(asm.contains("ret"), "{asm}");
        }
        let cand = std::fs::read_to_string(root().join("examples/l4gen/inc3_fast_a64.s")).unwrap();
        assert_eq!(isa.sig_outs(&cand, "inc3"), Some(vec![0]));
    }

    #[test]
    fn a64_precheck_rejects_fallthrough_svc_branch_and_adr() {
        let base = 0x100000u64;
        // [0x100000]: nop (falls through into region [0x100004, 0x100010))
        // [0x100004]: svc #0 (syscall inside region)
        // [0x100008]: b 0x100000 (branch leaving region)
        // [0x10000c]: ret
        // [0x100010]: adr x0, 0x100004 (materializes region entry)
        let bytes = text_from_words(
            base,
            &[
                0xd503_201f, // nop
                0xd400_0001, // svc #0
                0x17ff_fffe, // b -8 -> 0x100000
                0xd65f_03c0, // ret
                0x10ff_ffa0, // adr x0, -12 -> 0x100004
            ],
        );
        let text = Text {
            bytes: &bytes,
            base,
            off: 0,
            size: bytes.len() as u64,
        };
        let (_, problems) = A64_ISA.precheck_text(&text, 0x100004, 0x100010);
        assert!(
            problems.iter().any(|p| p.contains("cfiCallOk")),
            "{problems:?}"
        );
        assert!(problems.iter().any(|p| p.contains("noSvc")), "{problems:?}");
        assert!(
            problems.iter().any(|p| p.contains("regionOk")),
            "{problems:?}"
        );
        assert!(
            problems.iter().any(|p| p.contains("addrOk")),
            "{problems:?}"
        );
    }

    #[test]
    fn hypothesis_kind_marks_tool_checked_scans() {
        assert_eq!(l4_hypothesis_kind("hscan_cfi"), AssumptionKind::ToolChecked);
        assert_eq!(
            l4_hypothesis_kind("hscan_nosys2"),
            AssumptionKind::ToolChecked
        );
        assert_eq!(
            l4_hypothesis_kind("hdyn1"),
            AssumptionKind::OriginalProgramObligation
        );
        assert_eq!(l4_hypothesis_kind("hloc"), AssumptionKind::Environment);
        assert_eq!(l4_hypothesis_kind("h"), AssumptionKind::Deployment);
    }
}
