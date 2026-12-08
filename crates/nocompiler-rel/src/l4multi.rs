//! The L4 theorem instance for replacing several functions of one static RV64 ELF in place
//! (docs/implementation/multi-region.md). No CLI of its own: the entry is `verify ORIG.elf:F1,F2 CANDIDATE`.
//!
//! From `ORIG.elf` and regions `START:END:CAND.s[:FUNCTION]` (or `FUNC:CAND.s[:FUNCTION]`), it
//! 1. runs the single-region generation once per region (`l4gen::L4Args::generate`, in process;
//!    `L4Gen.<NAME>R<k>`, an unchanged single-region instance over the same original file). Each gives the region's checks, its scans, and its
//!    H-cfi and H-entry, which are statements about the original only;
//! 2. writes `L4Gen.<NAME>.{Elf, Main}`. The candidate file is the original patched once per
//!    region. `Elf.l4` is `refineMM` over the regions' segment certificates: `typedSeg` from the
//!    region's checks, or `Seg.ofEq` of a hand-written region equivalence (`…@Module.theorem`,
//!    of type `∀ T, RegionEq codeL codeR (regionDL fnL []) fnL.entry (sigPre fnL T)`);
//!    `Main.l4_contracts` is the theorem under the input contracts and the environment assumption
//!    only;
//! 3. with `--build`, builds them (through `nc-lean` when it is on `PATH`).

use std::fmt::Write as _;
use std::fs;
use std::path::PathBuf;

use crate::l4gen::{fill, find_symbol, hex, parse_elf, parse_hex, relative, sha256_hex};

/// A multi-region L4 request. No CLI of its own: `verify ORIG.elf:F1,F2 CANDIDATE` (E) builds
/// one and calls [`MultiSpec::generate`].
pub struct MultiSpec {
    /// The original static RV64 ELF.
    pub elf: String,
    /// The replaced regions with their candidates: `START:END:CAND.s[:FN]` (hex addresses, END
    /// exclusive) or `FUNC:CAND.s[:FN]` (a function symbol of the ELF's `.symtab`), optionally
    /// followed by `@Module.theorem`, a hand-written region equivalence used in place of the
    /// region's checks. The candidate is typed assembly with a `#:` signature header.
    pub regions: Vec<String>,
    /// Module name: the modules are `L4Gen.<NAME>.*`, the regions `L4Gen.<NAME>R<k>.*`.
    pub name: String,
    /// The Lean project directory.
    pub lean: PathBuf,
    /// Work directory (one subdirectory per region).
    pub keep: Option<PathBuf>,
    /// Build the generated modules (`lake build L4Gen.<NAME>.Main`, through `nc-lean` if found).
    pub build: bool,
    /// Passed to each region's single-region generation: write the modules even if a precheck of
    /// a kernel scan fails. The multi-region modules import each region's `Hyps`, not its `Addr`
    /// (the address-taken scan that supports H-call), so a failing address-taken scan does not
    /// block them; it is reported in the region's `prechecks`.
    pub force: bool,
    /// Replace existing `L4Gen/<NAME>` and `L4Gen/<NAME>R<k>` directories.
    pub overwrite: bool,
    /// Opt-in: also generate per-binary Lean scan modules under `L4GenScan/<NAME>*`.
    pub kernel_scans: bool,
    /// Optional per-function out-of-place placement addresses (`FUNC=HEX` or single `HEX`).
    pub place: Vec<String>,
    /// Hot-patch mode forwarded to each region's generation.
    pub hot_patch: bool,
}

struct Region {
    name: String,
    lo: u64,
    hi: u64,
    cand: String,
    /// A hand-written region equivalence (`…@Module.theorem`), used in place of the checks.
    proof: Option<String>,
    /// Optional explicit out-of-place placement address.
    place: Option<String>,
}

struct OopPlace {
    start: u64,
    code_end: u64,
    jump_len: u64,
}

struct PatchWin {
    fo: u64,
    len: u64,
    va: u64,
    bytes_expr: String,
    len_thm: String,
}

impl MultiSpec {
    fn region(&self, bytes: &[u8], spec: &str) -> Result<Region, String> {
        let (spec, proof) = match spec.rsplit_once('@') {
            Some((s, t)) => {
                if !t.contains('.') || t.split('.').any(|c| c.is_empty()) {
                    return Err(format!(
                        "{t}: expected a fully qualified theorem name (Module.theorem)"
                    ));
                }
                (s, Some(t.to_owned()))
            }
            None => (spec, None),
        };
        let mut r = self.region_range(bytes, spec)?;
        r.proof = proof;
        Ok(r)
    }

    fn region_range(&self, bytes: &[u8], spec: &str) -> Result<Region, String> {
        let parts: Vec<&str> = spec.splitn(3, ':').collect();
        match parts[..] {
            [a, b, cand] if parse_hex(a).is_ok() && parse_hex(b).is_ok() => Ok(Region {
                name: format!("{a}:{b}"),
                lo: parse_hex(a)?,
                hi: parse_hex(b)?,
                cand: cand.to_owned(),
                proof: None,
                place: None,
            }),
            _ => {
                let (sym, cand) = spec
                    .split_once(':')
                    .ok_or_else(|| format!("{spec}: expected START:END:CAND.s or FUNC:CAND.s"))?;
                let (v, n) = find_symbol(bytes, sym)?;
                eprintln!("multi-region: {sym} = [{}, {})", hex(v), hex(v + n));
                Ok(Region {
                    name: sym.to_owned(),
                    lo: v,
                    hi: v + n,
                    cand: cand.to_owned(),
                    proof: None,
                    place: None,
                })
            }
        }
    }

    /// Generate (and with `build`, build) the multi-region instance. Returns the report: the
    /// modules, the theorem, and per region its module, range, call sites and prechecks.
    pub fn generate(&self) -> Result<serde_json::Value, String> {
        if !self
            .name
            .chars()
            .next()
            .is_some_and(|c| c.is_ascii_uppercase())
            || !self.name.chars().all(|c| c.is_ascii_alphanumeric())
        {
            return Err("--name must be an identifier starting with a capital letter".into());
        }
        let elf_path = fs::canonicalize(&self.elf).map_err(|e| format!("{}: {e}", self.elf))?;
        let elf = parse_elf(fs::read(&elf_path).map_err(|e| format!("{}: {e}", self.elf))?)?;
        let isa = crate::l4gen::isa::isa_for_machine(elf.machine)?;
        let lean = isa.lean();
        let mut rs = self
            .regions
            .iter()
            .map(|s| self.region(&elf.bytes, s))
            .collect::<Result<Vec<_>, _>>()?;
        for pspec in &self.place {
            if let Some((fname, addr)) = pspec.split_once('=') {
                let Some(r) = rs.iter_mut().find(|r| r.name == fname) else {
                    return Err(format!("--place {pspec}: unknown function `{fname}`"));
                };
                r.place = Some(addr.to_owned());
            } else if rs.len() == 1 {
                rs[0].place = Some(pspec.clone());
            } else {
                return Err(format!(
                    "--place {pspec}: use FUNC=HEX when replacing multiple functions"
                ));
            }
        }
        rs.sort_by_key(|r| r.lo);
        for w in rs.windows(2) {
            if w[1].lo < w[0].hi {
                return Err(format!(
                    "regions [{}, {}) and [{}, {}) overlap",
                    hex(w[0].lo),
                    hex(w[0].hi),
                    hex(w[1].lo),
                    hex(w[1].hi)
                ));
            }
        }
        let xs: Vec<_> = elf.segs.iter().filter(|s| s.flags & 1 != 0).collect();
        let [ts] = xs[..] else {
            return Err("expected exactly one executable LOAD segment".into());
        };
        for r in &rs {
            if r.lo < ts.vaddr || r.hi > ts.vaddr + ts.filesz || r.hi <= r.lo {
                return Err(format!(
                    "region [{}, {}) is not inside the executable segment",
                    hex(r.lo),
                    hex(r.hi)
                ));
            }
        }
        let dir = self.lean.join("L4Gen").join(&self.name);
        if dir.exists() && !self.overwrite {
            return Err(format!(
                "{} exists (--overwrite replaces it)",
                dir.display()
            ));
        }
        let keep = match &self.keep {
            Some(k) => k.clone(),
            None => std::env::temp_dir().join(format!("nocompiler-multi-{}", self.name)),
        };
        fs::create_dir_all(&keep).map_err(|e| format!("{}: {e}", keep.display()))?;

        // One single-region instance per region (`l4gen::L4Args::generate`, in process).
        // Reserve every original slot (and every already-chosen placement) so regions never collide.
        let mut reserved: Vec<(u64, u64)> = rs.iter().map(|r| (r.lo, r.hi)).collect();
        let mut sites = Vec::new();
        let mut oop_places: Vec<Option<OopPlace>> = Vec::new();
        for (i, r) in rs.iter().enumerate() {
            let k = i + 1;
            let sub = format!("{}R{k}", self.name);
            eprintln!(
                "multi-region: region {k}: [{}, {}) with {} (L4Gen.{sub})",
                hex(r.lo),
                hex(r.hi),
                r.cand
            );
            let one = crate::l4gen::L4Args {
                region: format!("{}:{}:{}", self.elf, hex(r.lo), hex(r.hi)),
                cand: r.cand.clone(),
                name: sub,
                lean: self.lean.clone(),
                keep: Some(keep.join(format!("r{k}"))),
                force: self.force,
                overwrite: self.overwrite,
                kernel_scans: self.kernel_scans,
                place: r.place.clone(),
                hot_patch: self.hot_patch,
                reserved: reserved.clone(),
                ..Default::default()
            };
            let report = one
                .generate()
                .map_err(|e| format!("region {k} ({}): {e}", hex(r.lo)))?;
            let free = report["free_pre"].as_bool().unwrap_or(true);
            let pl = if let Some(obj) = report["placement"].as_object() {
                let start = parse_hex(obj["start"].as_str().ok_or("bad placement.start")?)?;
                let code_end =
                    parse_hex(obj["code_end"].as_str().ok_or("bad placement.code_end")?)?;
                let end = parse_hex(obj["end"].as_str().ok_or("bad placement.end")?)?;
                let jump_len = obj["jump_bytes"]
                    .as_u64()
                    .ok_or("bad placement.jump_bytes")?;
                reserved.push((start, end));
                Some(OopPlace {
                    start,
                    code_end,
                    jump_len,
                })
            } else {
                None
            };
            oop_places.push(pl);
            sites.push((
                report["call_sites"].clone(),
                report["prechecks"].clone(),
                free,
                report["placement"].clone(),
            ));
        }
        let any_oop = oop_places.iter().any(Option::is_some);

        // The multi-region modules.
        let p = format!("L4Gen.{}", self.name);
        let pk = |k: usize| format!("{p}R{k}");
        let p1 = pk(1);
        let n = rs.len();
        let fsize = elf.bytes.len() as u64;
        let d = (0..64).find(|d| 8u64 << d >= fsize).unwrap_or(63);
        let (base, t0, tsz) = (ts.vaddr, ts.off, ts.filesz);
        let fo_of = |va: u64| ts.off + va - ts.vaddr;
        let len = |r: &Region| r.hi - r.lo;
        let ks = || (1..=n).zip(rs.iter());
        let join = |f: &dyn Fn(usize, &Region) -> String, sep: &str| {
            ks().map(|(k, r)| f(k, r)).collect::<Vec<_>>().join(sep)
        };

        // Patch windows (1 per in-place region, 2 per out-of-place region) and domain intervals.
        let mut wins: Vec<PatchWin> = Vec::new();
        let mut doms: Vec<(u64, u64)> = Vec::new();
        let mut dom_owners: Vec<(usize, bool)> = Vec::new(); // (region k, is_placement)
        for (k, r) in ks() {
            let q = pk(k);
            if let Some(ref pl) = oop_places[k - 1] {
                wins.push(PatchWin {
                    fo: fo_of(r.lo),
                    len: pl.jump_len,
                    va: r.lo,
                    bytes_expr: format!("{q}.Elf.jumpBytes"),
                    len_thm: format!("{q}.Elf.jumpBytes_length"),
                });
                wins.push(PatchWin {
                    fo: fo_of(pl.start),
                    len: pl.code_end - pl.start,
                    va: pl.start,
                    bytes_expr: format!("{q}.Elf.candBytes"),
                    len_thm: format!("{q}.Elf.candBytes_length"),
                });
                doms.push((r.lo, r.hi));
                dom_owners.push((k, false));
                doms.push((pl.start, pl.code_end));
                dom_owners.push((k, true));
            } else {
                wins.push(PatchWin {
                    fo: fo_of(r.lo),
                    len: len(r),
                    va: r.lo,
                    bytes_expr: format!("{q}.Elf.candBytes"),
                    len_thm: format!("{q}.Elf.candBytes_length"),
                });
                doms.push((r.lo, r.hi));
                dom_owners.push((k, false));
            }
        }
        let nwins = wins.len();
        let in_any_dom = |x: u64| doms.iter().any(|&(a, b)| a <= x && x < b);
        let mut prevs: Vec<String> = Vec::new();
        for &(lo_d, _) in &doms {
            if let Some(prev) = isa.straddle_prev(lo_d)
                && !in_any_dom(prev)
            {
                prevs.push(hex(prev));
            }
        }

        let mut elfs = String::new();
        let mut sizes = String::new();
        let mut patchoks = String::new();
        let mut samebytes = String::new();
        for (idx, w) in wins.iter().enumerate() {
            let m = idx + 1;
            let (f, l) = (hex(w.fo), w.len);
            let _ = writeln!(
                elfs,
                "noncomputable def elf{m} : Elf := patchElf elf{} {f} {}",
                m - 1,
                w.bytes_expr
            );
            let _ = writeln!(
                sizes,
                "theorem hs{m} : {f} + {be}.length ≤ elf{j}.bytes.size := by\n  \
                 rw [{lt}, size{j}]; decide\n\
                 theorem size{m} : elf{m}.bytes.size = {fsize} := (patch_size hs{m}).trans size{j}\n\
                 theorem get{m} (i : Nat) : elf{m}.bytes.data[i]? =\n    \
                 if {f} ≤ i ∧ i < {f} + {l} then {be}[i - {f}]? else elf{j}.bytes.data[i]? := by\n  \
                 show (patchBytes elf{j}.bytes _ _).data[i]? = _\n  \
                 rw [patch_get hs{m}, {lt}]\n",
                j = m - 1,
                be = w.bytes_expr,
                lt = w.len_thm
            );
            let _ = writeln!(
                patchoks,
                "theorem patch_ok{m} : patchOkB elf{} {f} {}.length {} = true := by\n  \
                 rw [{}]; decide +kernel",
                m - 1,
                w.bytes_expr,
                hex(w.va),
                w.len_thm
            );
            let _ = writeln!(
                samebytes,
                "  have e{m} : elf{}.byte x = elf{m}.byte x :=\n    \
                 byte_patch patch_ok{m} hs{m} x (by rw [{}]; omega)",
                m - 1,
                w.len_thm
            );
        }
        let chain = (2..=nwins).fold("e1".to_owned(), |a, m| format!("({a}).trans e{m}"));
        let _ = write!(samebytes, "  exact {chain}");

        let oop_ns = isa.oop_ns();
        let mut binds = String::new();
        let mut segdefs = String::new();
        let mut rhyps = String::new();
        let mut cfis = String::new();
        let mut entries = String::new();
        let mut oop_invs = String::new();
        for (k, r) in ks() {
            let q = pk(k);
            let is_oop_k = oop_places[k - 1].is_some();
            let _ = writeln!(
                binds,
                "theorem bindR{k} : bindB imgR {q}.R.codeR = true := by\n  rw [bindB_eq, fetchR]; decide +kernel"
            );
            if is_oop_k {
                let _ = writeln!(
                    binds,
                    "theorem bindJump{k} : {oop_ns}.bindJumpB imgR {q}.R.fnL.entry {q}.R.fnR.entry = true := by\n  rw [{oop_ns}.bindJumpB_eq, fetchR]; decide +kernel"
                );
            }
            let _ = match (&r.proof, is_oop_k) {
                (None, false) => writeln!(
                    segdefs,
                    "/-- Region {k}'s segment certificate (`typedSeg` from its kernel-checked region checks). -/\n\
                     noncomputable def seg{k} (E : SysEnv) (T : Typed.TokEnv) : Seg E imgL imgR Z :=\n  \
                     typedSeg T {q}.RegionOk.region_ok {q}.R.tab_ok {q}.Elf.outs_ok\n    \
                     {q}.Elf.zone_ok {q}.Elf.noFp_ok {q}.Elf.bindL bindR{k}\n    \
                     {q}.Elf.dom_ok {q}.Elf.entry_ok\n"
                ),
                (None, true) => writeln!(
                    segdefs,
                    "/-- Region {k}'s out-of-place segment certificate (`typedSegOutOfPlace`). -/\n\
                     noncomputable def seg{k} (E : SysEnv) (T : Typed.TokEnv) : Seg E imgL imgR Z :=\n  \
                     {oop_ns}.typedSegOutOfPlace T {q}.RegionOk.region_ok {q}.R.tab_ok {q}.Elf.outs_ok\n    \
                     {q}.Elf.zone_ok {q}.Elf.noFp_ok {q}.Elf.bindL bindR{k} bindJump{k}\n    \
                     {q}.Elf.entry_mem\n"
                ),
                (Some(t), _) => writeln!(
                    segdefs,
                    "/-- Region {k}'s segment certificate from the hand-written region equivalence\n    \
                     `{t}` (`Seg.ofEq`). -/\n\
                     noncomputable def seg{k} (E : SysEnv) (T : Typed.TokEnv) : Seg E imgL imgR Z :=\n  \
                     Seg.ofEq ({t} T) {q}.Elf.bindL bindR{k}\n"
                ),
            };
            let fn_l = format!("{q}.R.fnL");
            let fn_r = format!("{q}.R.fnR");
            let cs = format!("{q}.Elf.callSites");
            let free_k = sites[k - 1].2;
            let init_l = lean.init_l;
            if is_oop_k {
                let dom_k = format!("regionDL {fn_l} [] ++ regionDR {fn_r} []");
                let cfi_ty = isa.oop_cfi_scan_ty(&dom_k, &fn_l, &cs);
                let call_ty = isa.oop_call_scan_ty(&dom_k, &fn_l, &cs);
                let pre_hyp = if free_k {
                    String::new()
                } else {
                    isa.oop_pre_param(&fn_l, &dom_k, &format!("hpre{k}"))
                };
                let _ = writeln!(
                    rhyps,
                    "    (hscan_cfi{k} : {cfi_ty})\n    \
                     (hscan_reg{k} : ∀ pc, (regionDL {fn_l} []).mem pc → (pc - {fn_l}.entry).toNat % 4 = 0 →\n      \
                     {oop_ns}.regionOkClosed imgL.fetch (regionDL {fn_l} []) {fn_l}.entry pc = true)\n    \
                     (hscan_calls{k} : {call_ty})\n    \
                     (hscan_nosys{k} : ∀ pc, (regionDL {fn_l} []).mem pc → {no_sys} imgL.fetch pc = true)\n    \
                     (hdyn{k} : DynHyp E imgL fullDom ({init_l})\n      \
                     ({dom_k}) {fn_l}.entry)\n    \
                     (hcall{k} : CallHyp E imgL fullDom ({init_l})\n      \
                     ({dom_k}) {fn_l}.entry {cs})\n    \
                     (hcallsp{k} : CallSpHyp E imgL fullDom ({init_l}) {cs}){pre_hyp}",
                    no_sys = lean.no_sys_name,
                );
                let cfi_scan_k =
                    isa.cfi_from_scan(&format!("{q}.Elf.zero_out_D"), &format!("hscan_cfi{k}"));
                let cfi_term_k = format!(
                    "(cfiHyp_of_scan {cfi_scan_k} (atEntry_of_out (s := {init_l}) {q}.Elf.entry_out_D) hdyn{k})"
                );
                let pre_arg_k =
                    isa.oop_pre_arg(free_k, &format!("{q}.Elf.free_ok"), &format!("hpre{k}"));
                let _ = writeln!(cfis, "      · exact {cfi_term_k}");
                let entry_term_k = isa.oop_entry_term(
                    &format!("{q}.Elf.disj_LR"),
                    &format!("{q}.Elf.entry_mem"),
                    &cfi_term_k,
                    &format!("hscan_cfi{k}"),
                    &format!("{q}.Elf.zero_out_D"),
                    &format!("hscan_reg{k}"),
                    &format!("hscan_calls{k}"),
                    &pre_arg_k,
                    &format!("{q}.Elf.entry_out_D"),
                    &format!("hcall{k}"),
                    &format!("hcallsp{k}"),
                );
                let _ = writeln!(entries, "      · exact {entry_term_k}");
                let inv_term_k = isa.oop_inv_term(
                    &format!("{q}.Elf.disj_LR"),
                    &format!("{q}.Elf.entry_mem"),
                    &cfi_term_k,
                    &format!("hscan_cfi{k}"),
                    &format!("{q}.Elf.zero_out_D"),
                    &format!("hscan_reg{k}"),
                    &format!("hscan_calls{k}"),
                    &format!("{q}.Elf.entry_out_D"),
                    &format!("hcall{k}"),
                    &format!("hcallsp{k}"),
                    "reach",
                );
                let _ = writeln!(
                    oop_invs,
                    "  have hinv{k} := fun {{l}} (reach : ReachedM E imgL fullDom ({init_l}) l) =>\n    {inv_term_k}"
                );
            } else {
                let cfi_ty = isa.cfi_scan_ty(&fn_l, &cs);
                let call_ty = isa.call_scan_ty(&fn_l, &cs);
                let pre_hyp = if free_k {
                    String::new()
                } else {
                    format!("\n    (hpre{k} : PreHyp E imgL fullDom ({init_l}) {fn_l} T)")
                };
                let _ = writeln!(
                    rhyps,
                    "    (hscan_cfi{k} : {cfi_ty})\n    \
                     (hscan_reg{k} : ∀ pc, (regionDL {fn_l} []).mem pc → (pc - {fn_l}.entry).toNat % 4 = 0 →\n      \
                     regionOk imgL.fetch (regionDL {fn_l} []) {fn_l}.entry pc = true)\n    \
                     (hscan_calls{k} : {call_ty})\n    \
                     (hscan_nosys{k} : ∀ pc, (regionDL {fn_l} []).mem pc → {no_sys} imgL.fetch pc = true)\n    \
                     (hdyn{k} : DynHyp E imgL fullDom ({init_l})\n      \
                     (regionDL {fn_l} []) {fn_l}.entry)\n    \
                     (hcall{k} : CallHyp E imgL fullDom ({init_l})\n      \
                     (regionDL {fn_l} []) {fn_l}.entry {cs})\n    \
                     (hcallsp{k} : CallSpHyp E imgL fullDom ({init_l}) {cs}){pre_hyp}",
                    no_sys = lean.no_sys_name,
                );
                let cfi_scan_k =
                    isa.cfi_from_scan(&format!("{q}.Elf.zero_out"), &format!("hscan_cfi{k}"));
                let cfi_term_k = format!(
                    "(cfiHyp_of_scan {cfi_scan_k} (atEntry_of_out (s := {init_l}) {q}.Elf.entry_out) hdyn{k})"
                );
                let pre_arg_k = if free_k {
                    format!("(preHyp_of_free {q}.Elf.free_ok)")
                } else {
                    format!("hpre{k}")
                };
                let _ = writeln!(cfis, "      · exact {cfi_term_k}");
                let entry_term_k = isa.entry_from_scan(
                    &cfi_term_k,
                    &format!("hscan_cfi{k}"),
                    &format!("{q}.Elf.zero_out"),
                    &format!("hscan_reg{k}"),
                    &format!("hscan_calls{k}"),
                    &pre_arg_k,
                    &format!("{q}.Elf.entry_mem"),
                    &format!("(entInv_of_out (s := {init_l}) {q}.Elf.entry_out)"),
                    &format!("hcall{k}"),
                    &format!("hcallsp{k}"),
                );
                let _ = writeln!(
                    entries,
                    "      · exact {}",
                    isa.multi_entry_term(&entry_term_k)
                );
            }
        }
        let getr = wins
            .iter()
            .enumerate()
            .rev()
            .map(|(idx, w)| {
                let (f, l) = (hex(w.fo), w.len);
                let t = hex(t0);
                format!(
                    "{}if {f} ≤ {t} + j ∧ {t} + j < {f} + {l} then {}[{t} + j - {f}]?",
                    if idx + 1 == nwins {
                        "    ("
                    } else {
                        "     else "
                    },
                    w.bytes_expr
                )
            })
            .collect::<Vec<_>>()
            .join("\n");
        let rfls = vec!["rfl"; n].join(" | ");
        let himax = wins.iter().map(|w| w.va + w.len).max().unwrap_or(0);
        let list = join(
            &|k, r| {
                let pl_note = match &oop_places[k - 1] {
                    Some(pl) => format!(", placed at `[{}, {})`", hex(pl.start), hex(pl.code_end)),
                    None => String::new(),
                };
                format!(
                    "- region {k}: `[{}, {})`{pl_note}, candidate `{}` (`{}`)",
                    hex(r.lo),
                    hex(r.hi),
                    r.cand,
                    pk(k)
                )
            },
            "\n",
        );
        let (sys_proof, sys_term) = if any_oop {
            let hs = vec!["h"; doms.len()].join(" | ");
            let mut branches = String::new();
            for &(k, is_place) in &dom_owners {
                let q = pk(k);
                if is_place {
                    let _ = writeln!(
                        branches,
                        "    · exact absurd (by rw [{q}.Elf.regionR_eq]; simpa [Shared.Dom.mem] using h) (hinv{k} reach hl).1"
                    );
                } else {
                    let _ = writeln!(
                        branches,
                        "    · exact hscan_nosys{k} _ (({q}.Elf.region_mem _).mpr h)"
                    );
                }
            }
            let sp = format!(
                "{oop_invs}  have noSys_ok : ∀ l, ReachedM E imgL fullDom ({init_l}) l → {live} l → D.mem ({pc_of}) →\n      {no_sys} imgL.fetch ({pc_of}) = true := by\n    intro l reach hl h\n    rw [mem_D] at h\n    rcases h with {hs}\n{branches}",
                init_l = lean.init_l,
                live = isa.live_pred(),
                pc_of = isa.pc_of(),
                no_sys = lean.no_sys_name,
                branches = branches.trim_end(),
            );
            (
                sp,
                format!("{oop_ns}.sysHyp_of_local_reached hloc hsysmiss noSys_ok hfetchD"),
            )
        } else {
            let hs = vec!["h"; doms.len()].join(" | ");
            let mut branches = String::new();
            for (k, _) in ks() {
                let q = pk(k);
                let _ = writeln!(
                    branches,
                    "    · exact hscan_nosys{k} pc (({q}.Elf.region_mem pc).mpr h)"
                );
            }
            let sp = format!(
                "  have noSys_ok : ∀ pc, D.mem pc → {no_sys} imgL.fetch pc = true := by\n    intro pc h\n    rw [mem_D] at h\n    rcases h with {hs}\n{branches}",
                no_sys = lean.no_sys_name,
                branches = branches.trim_end(),
            );
            (sp, "sysHyp_of_local hloc hsysmiss noSys_ok hfetchD".into())
        };
        let multi_elf_imports = if any_oop {
            format!(
                "{}\nimport NoCompiler.Rel.Replacement.Mixed.OutOfPlace",
                lean.multi_elf_imports
            )
        } else {
            lean.multi_elf_imports.to_owned()
        };
        let mut segunf = Vec::new();
        if rs
            .iter()
            .enumerate()
            .any(|(i, r)| r.proof.is_none() && oop_places[i].is_none())
        {
            segunf.push("typedSeg".to_owned());
        }
        if any_oop {
            segunf.push(format!("{oop_ns}.typedSegOutOfPlace"));
            segunf.push("NoCompiler.Rel.ReplaceMixedOutOfPlace.Seg.ofOutOfPlace".to_owned());
        }
        if rs.iter().any(|r| r.proof.is_some()) {
            segunf.push("Seg.ofEq".to_owned());
        }
        let regeqs = ks()
            .flat_map(|(k, _)| {
                let q = pk(k);
                if oop_places[k - 1].is_some() {
                    vec![format!("{q}.Elf.regionL_eq"), format!("{q}.Elf.regionR_eq")]
                } else {
                    vec![format!("{q}.Elf.region_eq")]
                }
            })
            .collect::<Vec<_>>()
            .join(", ");
        let mut regmems: Vec<String> = ks()
            .flat_map(|(k, _)| {
                let q = pk(k);
                if oop_places[k - 1].is_some() {
                    vec![format!("{q}.Elf.regionL_eq"), format!("{q}.Elf.regionR_eq")]
                } else if any_oop {
                    vec![format!("{q}.Elf.region_eq")]
                } else {
                    vec![format!("{q}.Elf.region_mem")]
                }
            })
            .collect();
        if any_oop {
            regmems.extend([
                "List.cons_append".into(),
                "List.nil_append".into(),
                "Shared.Dom.mem".into(),
                "List.any_cons".into(),
                "List.any_nil".into(),
                "Bool.or_false".into(),
                "Bool.or_eq_true".into(),
                "decide_eq_true_eq".into(),
            ]);
        }
        let vars: Vec<(&str, String)> = vec![
            ("P", p.clone()),
            ("P1", p1.clone()),
            ("N", n.to_string()),
            ("NWINS", nwins.to_string()),
            ("MULTI_ELF_IMPORTS", multi_elf_imports),
            ("MULTI_ELF_OPENS", lean.multi_elf_opens.to_owned()),
            ("IMGTYPE", lean.image_type.to_owned()),
            ("PAGERULES", lean.page_rules.to_owned()),
            ("CHOICETYPE", lean.choice_type.to_owned()),
            ("COUPLED", lean.coupled_pred.to_owned()),
            ("FPBINDER", lean.fp_binder.to_owned()),
            ("FPARG", lean.fp_arg.to_owned()),
            ("INITL", lean.init_l.to_owned()),
            ("INITR", lean.init_r.to_owned()),
            ("AGMINIT", lean.agm_init.to_owned()),
            ("AGM_PRED", lean.agm_pred.to_owned()),
            ("NOSYSNAME", lean.no_sys_name.to_owned()),
            (
                "MULTI_HFETCH",
                isa.multi_hfetch_proof(&p1, base, &doms, &prevs),
            ),
            ("ELFNAME", self.elf.clone()),
            ("REGIONLIST", list),
            (
                "IMPORTS",
                join(
                    &|k, r| {
                        let mut s = format!("import {}.Elf", pk(k));
                        if let Some(t) = &r.proof {
                            let m = t.rsplit_once('.').map_or(t.as_str(), |x| x.0);
                            let _ = write!(s, "\nimport {m}");
                        }
                        s
                    },
                    "\n",
                ),
            ),
            ("ELFS", elfs),
            ("SIZES", sizes),
            ("GETR", getr),
            (
                "GETS",
                (1..=nwins)
                    .rev()
                    .map(|m| format!("get{m}"))
                    .collect::<Vec<_>>()
                    .join(", "),
            ),
            ("BINDS", binds),
            (
                "ZDEF",
                wins.iter()
                    .map(|w| {
                        format!(
                            "inRegion {} {} x.toNat = true",
                            hex(w.va),
                            hex(w.va + w.len)
                        )
                    })
                    .collect::<Vec<_>>()
                    .join(" ∨\n    "),
            ),
            ("SEGDEFS", segdefs),
            ("SEGUNF", segunf.join(", ")),
            (
                "GS",
                format!("[{}]", join(&|k, _| format!("seg{k} E T"), ", ")),
            ),
            ("SEGNAMES", join(&|k, _| format!("seg{k}"), ", ")),
            ("REGEQS", regeqs),
            ("REGMEMS", regmems.join(", ")),
            (
                "DDEF",
                format!(
                    "[{}]",
                    doms.iter()
                        .map(|&(a, b)| format!("({}, {})", hex(a), b - a))
                        .collect::<Vec<_>>()
                        .join(", ")
                ),
            ),
            (
                "MEMD",
                doms.iter()
                    .map(|&(a, b)| format!("(pc - {}).toNat < {}", hex(a), b - a))
                    .collect::<Vec<_>>()
                    .join(" ∨\n    "),
            ),
            ("RFLS", rfls),
            (
                "GETLRHYPS",
                wins.iter()
                    .enumerate()
                    .map(|(idx, w)| {
                        let (f, l, t) = (hex(w.fo), w.len, hex(t0));
                        format!(
                            "\n    (h{} : ¬ ({f} ≤ {t} + j ∧ {t} + j < {f} + {l}))",
                            idx + 1
                        )
                    })
                    .collect::<String>(),
            ),
            (
                "IFNEGS",
                (1..=nwins)
                    .rev()
                    .map(|m| format!("if_neg h{m}"))
                    .collect::<Vec<_>>()
                    .join(", "),
            ),
            ("PS", prevs.join(", ")),
            (
                "WIN",
                doms.iter()
                    .map(|&(a, b)| format!("({}, {})", hex(a - base), b - a))
                    .collect::<Vec<_>>()
                    .join(", "),
            ),
            ("PATCHOKS", patchoks),
            ("SAMEBYTES", samebytes),
            ("HIMAX", hex(himax)),
            ("SYSPROOF", sys_proof),
            ("SYSTERM", sys_term),
            ("RHYPS", rhyps.trim_end().to_owned()),
            ("CFIS", cfis.trim_end().to_owned()),
            ("ENTRIES", entries.trim_end().to_owned()),
            ("BASE", hex(base)),
            ("T0", hex(t0)),
            ("TS", hex(tsz)),
            ("FS", fsize.to_string()),
            ("D", d.to_string()),
        ];
        fs::create_dir_all(&dir).map_err(|e| format!("{}: {e}", dir.display()))?;
        for (m, t) in [
            ("Elf", include_str!("l4multi/Elf.lean.in")),
            ("Main", include_str!("l4multi/Main.lean.in")),
        ] {
            fs::write(dir.join(format!("{m}.lean")), fill(t, &vars))
                .map_err(|e| format!("{m}.lean: {e}"))?;
        }
        let report = serde_json::json!({
            "modules": format!("{p}.Main"),
            "dir": dir.display().to_string(),
            "elf": relative(&elf_path, &std::env::current_dir().unwrap_or_default()),
            "keep": keep.display().to_string(),
            "scan_mode": if self.kernel_scans { "kernel" } else { "tool-checked" },
            "regions": ks().map(|(k, r)| serde_json::json!({
                "module": pk(k),
                "start": hex(r.lo),
                "end": hex(r.hi),
                "proof": r.proof.clone().unwrap_or_else(|| "checker".into()),
                "candidate": r.cand,
                "call_sites": sites[k - 1].0,
                "prechecks": sites[k - 1].1,
                "placement": sites[k - 1].3,
            })).collect::<Vec<_>>(),
            "theorem": format!("{p}.Main.l4_contracts"),
            "built": false,
            "verified": false,
        });
        let mut report = report;
        if self.build {
            let module = format!("{p}.Main");
            let mut trusted = crate::l4gen::generated_imports(&dir);
            trusted.extend((1..=n).map(|k| format!("{}.Elf", pk(k))));
            let untrusted: Vec<String> = rs
                .iter()
                .filter_map(|r| r.proof.as_ref())
                .map(|t| t.rsplit_once('.').map_or(t.as_str(), |x| x.0).to_owned())
                .collect();
            let mut artifacts = vec![(
                "original_elf".to_owned(),
                elf_path.clone(),
                sha256_hex(&elf.bytes),
            )];
            for (k, r) in ks() {
                let path = r.cand.rsplit_once(':').map_or(r.cand.as_str(), |x| x.0);
                let path = fs::canonicalize(path).map_err(|e| format!("{path}: {e}"))?;
                let h = fs::read(&path)
                    .map(|b| sha256_hex(&b))
                    .map_err(|e| e.to_string())?;
                artifacts.push((format!("candidate_{k}"), path, h));
            }
            let lean_dir = fs::canonicalize(&self.lean).map_err(|e| e.to_string())?;
            crate::l4gen::ProofBuild {
                lean: &self.lean,
                lean_dir: &lean_dir,
                dir: &dir,
                keep: &keep,
                theorem: format!("{module}.l4_contracts"),
                module,
                trusted,
                untrusted,
                artifacts,
                tag: "multi-region",
            }
            .build_and_audit(&mut report)?;
        }
        Ok(report)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn root() -> PathBuf {
        PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..")
    }

    fn spec(regions: &[&str], name: &str) -> MultiSpec {
        let r = root();
        MultiSpec {
            elf: r.join("examples/l4gen/caller2.elf").display().to_string(),
            regions: regions.iter().map(|s| (*s).to_owned()).collect(),
            name: name.into(),
            lean: r.join("lean"),
            keep: None,
            build: false,
            force: false,
            overwrite: true,
            kernel_scans: false,
            place: vec![],
            hot_patch: false,
        }
    }

    /// Overlapping regions are rejected before any generation (needs `examples/l4gen/build.sh`).
    #[test]
    fn overlapping_regions_rejected() {
        if !root().join("examples/l4gen/caller2.elf").exists() {
            return;
        }
        let e = spec(
            &[
                "0x10009c:0x1000ac:examples/l4gen/inc3_fast.s",
                "mul5:examples/l4gen/mul5_fast.s",
            ],
            "Bad",
        )
        .generate()
        .unwrap_err();
        assert!(e.contains("overlap"), "{e}");
    }

    /// A hand-written region equivalence must be named by its fully qualified theorem.
    #[test]
    fn region_proof_needs_qualified_name() {
        if !root().join("examples/l4gen/caller2.elf").exists() {
            return;
        }
        let e = spec(&["inc3:examples/l4gen/inc3_fast.s@eq"], "Bad")
            .generate()
            .unwrap_err();
        assert!(e.contains("fully qualified"), "{e}");
    }

    /// Overlapping AArch64 regions are rejected before any generation.
    #[test]
    fn overlapping_a64_regions_rejected() {
        let r = root();
        let elf = r.join("examples/l4gen/caller2_a64.elf");
        if !elf.exists() {
            return;
        }
        let e = MultiSpec {
            elf: elf.display().to_string(),
            regions: vec![
                "0x100090:0x1000a0:examples/l4gen/inc3_fast_a64.s".into(),
                "mul5:examples/l4gen/mul5_fast_a64.s".into(),
            ],
            name: "BadA64".into(),
            lean: r.join("lean"),
            keep: None,
            build: false,
            force: false,
            overwrite: true,
            kernel_scans: false,
            place: vec![],
            hot_patch: false,
        }
        .generate()
        .unwrap_err();
        assert!(e.contains("overlap"), "{e}");
    }
}
