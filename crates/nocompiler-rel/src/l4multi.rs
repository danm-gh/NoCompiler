//! The L4 theorem instance for replacing several functions of one static RV64 ELF in place
//! (docs/rel/multi-region.md). No CLI of its own: the entry is `verify ORIG.elf:F1,F2 CANDIDATE`.
//!
//! From `ORIG.elf` and regions `START:END:CAND.s[:FUNCTION]` (or `FUNC:CAND.s[:FUNCTION]`), it
//! 1. runs the single-region generation once per region (for now the `l4` subcommand as a child
//!    process; once it is folded into `verify`, its library entry) (`L4Gen.<NAME>R<k>`, an unchanged single-region
//!    instance over the same original file). Each gives the region's checks, its scans, and its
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
use std::process::Command;

use crate::l4gen::{diagnose, fill, find_symbol, hex, parse_elf, parse_hex, relative};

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
    /// The `nocompiler-rel` executable for the single-region generation (default: this one).
    pub exe: Option<PathBuf>,
}

struct Region {
    lo: u64,
    hi: u64,
    cand: String,
    /// A hand-written region equivalence (`…@Module.theorem`), used in place of the checks.
    proof: Option<String>,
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
                lo: parse_hex(a)?,
                hi: parse_hex(b)?,
                cand: cand.to_owned(),
                proof: None,
            }),
            _ => {
                let (sym, cand) = spec
                    .split_once(':')
                    .ok_or_else(|| format!("{spec}: expected START:END:CAND.s or FUNC:CAND.s"))?;
                let (v, n) = find_symbol(bytes, sym)?;
                eprintln!("multi-region: {sym} = [{}, {})", hex(v), hex(v + n));
                Ok(Region {
                    lo: v,
                    hi: v + n,
                    cand: cand.to_owned(),
                    proof: None,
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
        let mut rs = self
            .regions
            .iter()
            .map(|s| self.region(&elf.bytes, s))
            .collect::<Result<Vec<_>, _>>()?;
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

        // One single-region instance per region.
        let exe = match &self.exe {
            Some(e) => e.clone(),
            None => std::env::current_exe().map_err(|e| e.to_string())?,
        };
        let mut sites = Vec::new();
        for (i, r) in rs.iter().enumerate() {
            let k = i + 1;
            let sub = format!("{}R{k}", self.name);
            eprintln!(
                "l4-multi: region {k}: [{}, {}) with {} (L4Gen.{sub})",
                hex(r.lo),
                hex(r.hi),
                r.cand
            );
            let mut cmd = Command::new(&exe);
            cmd.arg("l4")
                .arg(format!("{}:{}:{}", self.elf, hex(r.lo), hex(r.hi)))
                .arg(&r.cand)
                .args(["--name", &sub])
                .arg("--lean")
                .arg(&self.lean)
                .arg("--keep")
                .arg(keep.join(format!("r{k}")));
            if self.force {
                cmd.arg("--force");
            }
            if self.overwrite {
                cmd.arg("--overwrite");
            }
            let out = cmd.output().map_err(|e| e.to_string())?;
            let stdout = String::from_utf8_lossy(&out.stdout);
            if !out.status.success() {
                return Err(format!(
                    "region {k} ({}): l4 failed:\n{}{stdout}",
                    hex(r.lo),
                    String::from_utf8_lossy(&out.stderr)
                ));
            }
            let report: serde_json::Value =
                serde_json::from_str(stdout.trim()).map_err(|e| format!("region {k}: {e}"))?;
            sites.push((report["call_sites"].clone(), report["prechecks"].clone()));
        }

        // The multi-region modules.
        let p = format!("L4Gen.{}", self.name);
        let pk = |k: usize| format!("{p}R{k}");
        let p1 = pk(1);
        let n = rs.len();
        let fsize = elf.bytes.len() as u64;
        let d = (0..64).find(|d| 8u64 << d >= fsize).unwrap_or(63);
        let (base, t0, tsz) = (ts.vaddr, ts.off, ts.filesz);
        let fo = |r: &Region| ts.off + r.lo - ts.vaddr;
        let len = |r: &Region| r.hi - r.lo;
        let ks = || (1..=n).zip(rs.iter());
        let join = |f: &dyn Fn(usize, &Region) -> String, sep: &str| {
            ks().map(|(k, r)| f(k, r)).collect::<Vec<_>>().join(sep)
        };
        let in_any = |x: u64| rs.iter().any(|r| r.lo <= x && x < r.hi);

        let mut elfs = String::new();
        let mut sizes = String::new();
        let mut binds = String::new();
        let mut segdefs = String::new();
        let mut patchoks = String::new();
        let mut prevs = String::new();
        let mut samebytes = String::new();
        let mut noecalls = String::new();
        let mut rhyps = String::new();
        let mut cfis = String::new();
        let mut entries = String::new();
        for (k, r) in ks() {
            let q = pk(k);
            let (f, l) = (hex(fo(r)), len(r));
            let _ = writeln!(
                elfs,
                "noncomputable def elf{k} : Elf := patchElf elf{} {f} {q}.Elf.candBytes",
                k - 1
            );
            let _ = writeln!(
                sizes,
                "theorem hs{k} : {f} + {q}.Elf.candBytes.length ≤ elf{j}.bytes.size := by\n  \
                 rw [{q}.Elf.candBytes_length, size{j}]; decide\n\
                 theorem size{k} : elf{k}.bytes.size = {fsize} := (patch_size hs{k}).trans size{j}\n\
                 theorem get{k} (i : Nat) : elf{k}.bytes.data[i]? =\n    \
                 if {f} ≤ i ∧ i < {f} + {l} then {q}.Elf.candBytes[i - {f}]? else elf{j}.bytes.data[i]? := by\n  \
                 show (patchBytes elf{j}.bytes _ _).data[i]? = _\n  \
                 rw [patch_get hs{k}, {q}.Elf.candBytes_length]\n",
                j = k - 1
            );
            let _ = writeln!(
                binds,
                "theorem bindR{k} : bindB imgR {q}.R.codeR = true := by\n  rw [bindB_eq, fetchR]; decide +kernel"
            );
            let _ = match &r.proof {
                None => writeln!(
                    segdefs,
                    "/-- Region {k}'s segment certificate (`typedSeg` from its kernel-checked region checks). -/\n\
                     noncomputable def seg{k} (E : SysEnv) (T : Typed.TokEnv) : Seg E imgL imgR Z :=\n  \
                     typedSeg T {q}.RegionOk.region_ok {q}.R.tab_ok {q}.Elf.outs_ok\n    \
                     {q}.Elf.zone_ok {q}.Elf.noFp_ok {q}.Elf.bindL bindR{k}\n    \
                     {q}.Elf.dom_ok {q}.Elf.entry_ok\n"
                ),
                Some(t) => writeln!(
                    segdefs,
                    "/-- Region {k}'s segment certificate from the hand-written region equivalence\n    \
                     `{t}` (`Seg.ofEq`). -/\n\
                     noncomputable def seg{k} (E : SysEnv) (T : Typed.TokEnv) : Seg E imgL imgR Z :=\n  \
                     Seg.ofEq ({t} T) {q}.Elf.bindL bindR{k}\n"
                ),
            };
            let _ = writeln!(
                patchoks,
                "theorem patch_ok{k} : patchOkB elf{} {f} {q}.Elf.candBytes.length {} = true := by\n  \
                 rw [{q}.Elf.candBytes_length]; decide +kernel",
                k - 1,
                hex(r.lo)
            );
            // The fetch that straddles the region's start, unless it lies in a region.
            let prev = r.lo - 2;
            if prev >= base && !in_any(prev) {
                let _ = writeln!(
                    prevs,
                    "  by_cases he{k} : pc = {}\n  · subst he{k}; decide +kernel",
                    hex(prev)
                );
            }
            let _ = writeln!(
                samebytes,
                "  have e{k} : elf{}.byte x = elf{k}.byte x :=\n    \
                 byte_patch patch_ok{k} hs{k} x (by rw [{q}.Elf.candBytes_length]; omega)",
                k - 1
            );
            let _ = writeln!(
                noecalls,
                "  · exact {q}.Hyps.noEcall_ok pc (({q}.Elf.region_mem pc).mpr h)"
            );
            let _ = writeln!(
                rhyps,
                "    (hdyn{k} : DynHyp E imgL fullDom (initM elfL inL chL fp)\n      \
                 (regionDL {q}.R.fnL []) {q}.R.fnL.entry)\n    \
                 (hcall{k} : CallHyp E imgL fullDom (initM elfL inL chL fp)\n      \
                 (regionDL {q}.R.fnL []) {q}.R.fnL.entry {q}.Hyps.callSites)\n    \
                 (hcallsp{k} : CallSpHyp E imgL fullDom (initM elfL inL chL fp) {q}.Hyps.callSites)"
            );
            let _ = writeln!(
                cfis,
                "    · exact cfiHyp_of_scan {q}.Cfi.scan ({q}.Cfi.atEntry0 inL chL fp) hdyn{k}"
            );
            let _ = writeln!(
                entries,
                "    · exact {q}.Hyps.entry E fp T hdyn{k} hcall{k} hcallsp{k}"
            );
        }
        let chain = (2..=n).fold("e1".to_owned(), |a, k| format!("({a}).trans e{k}"));
        let _ = write!(samebytes, "  exact {chain}");
        let getr = rs
            .iter()
            .enumerate()
            .rev()
            .map(|(i, r)| {
                let (f, l) = (hex(fo(r)), len(r));
                let t = hex(t0);
                format!(
                    "{}if {f} ≤ {t} + j ∧ {t} + j < {f} + {l} then {}.Elf.candBytes[{t} + j - {f}]?",
                    if i + 1 == n { "    (" } else { "     else " },
                    pk(i + 1)
                )
            })
            .collect::<Vec<_>>()
            .join("\n");
        let rfls = vec!["rfl"; n].join(" | ");
        let himax = rs.iter().map(|r| r.hi).max().unwrap_or(0);
        let list = join(
            &|k, r| {
                format!(
                    "- region {k}: `[{}, {})`, candidate `{}` (`{}`)",
                    hex(r.lo),
                    hex(r.hi),
                    r.cand,
                    pk(k)
                )
            },
            "\n",
        );
        let vars: Vec<(&str, String)> = vec![
            ("P", p.clone()),
            ("P1", p1.clone()),
            ("N", n.to_string()),
            ("ELFNAME", self.elf.clone()),
            ("REGIONLIST", list),
            (
                "IMPORTS",
                join(
                    &|k, r| {
                        let mut s = format!("import {}.Hyps", pk(k));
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
                (1..=n)
                    .rev()
                    .map(|k| format!("get{k}"))
                    .collect::<Vec<_>>()
                    .join(", "),
            ),
            ("BINDS", binds),
            (
                "ZDEF",
                join(
                    &|_, r| format!("inRegion {} {} x.toNat = true", hex(r.lo), hex(r.hi)),
                    " ∨\n    ",
                ),
            ),
            ("SEGDEFS", segdefs),
            ("SEGUNF", {
                let mut u = Vec::new();
                if rs.iter().any(|r| r.proof.is_none()) {
                    u.push("typedSeg");
                }
                if rs.iter().any(|r| r.proof.is_some()) {
                    u.push("Seg.ofEq");
                }
                u.join(", ")
            }),
            (
                "GS",
                format!("[{}]", join(&|k, _| format!("seg{k} E T"), ", ")),
            ),
            ("SEGNAMES", join(&|k, _| format!("seg{k}"), ", ")),
            (
                "REGEQS",
                join(&|k, _| format!("{}.Elf.region_eq", pk(k)), ", "),
            ),
            (
                "REGMEMS",
                join(&|k, _| format!("{}.Elf.region_mem", pk(k)), ", "),
            ),
            (
                "DDEF",
                format!(
                    "[{}]",
                    join(&|_, r| format!("({}, {})", hex(r.lo), len(r)), ", ")
                ),
            ),
            (
                "MEMD",
                join(
                    &|_, r| format!("(pc - {}).toNat < {}", hex(r.lo), len(r)),
                    " ∨\n    ",
                ),
            ),
            ("RFLS", rfls),
            (
                "GETLRHYPS",
                join(
                    &|k, r| {
                        let (f, l, t) = (hex(fo(r)), len(r), hex(t0));
                        format!("\n    (h{k} : ¬ ({f} ≤ {t} + j ∧ {t} + j < {f} + {l}))")
                    },
                    "",
                ),
            ),
            (
                "IFNEGS",
                (1..=n)
                    .rev()
                    .map(|k| format!("if_neg h{k}"))
                    .collect::<Vec<_>>()
                    .join(", "),
            ),
            ("PREVS", prevs),
            ("PATCHOKS", patchoks),
            ("SAMEBYTES", samebytes),
            ("HIMAX", hex(himax)),
            ("HS", vec!["h"; n].join(" | ")),
            ("NOECALLS", noecalls.trim_end().to_owned()),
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
            "regions": ks().map(|(k, r)| serde_json::json!({
                "module": pk(k),
                "start": hex(r.lo),
                "end": hex(r.hi),
                "proof": r.proof.clone().unwrap_or_else(|| "checker".into()),
                "candidate": r.cand,
                "call_sites": sites[k - 1].0,
                "prechecks": sites[k - 1].1,
            })).collect::<Vec<_>>(),
            "theorem": format!("{p}.Main.l4_contracts"),
        });
        if self.build {
            let target = format!("{p}.Main");
            let nc = Command::new("sh")
                .args(["-c", "command -v nc-lean"])
                .output();
            let mut cmd = if nc.is_ok_and(|o| o.status.success()) {
                let mut c = Command::new("nc-lean");
                c.args(["-t", "5400", "--", "lake", "build", &target]);
                c
            } else {
                let mut c = Command::new("lake");
                c.args(["build", &target]);
                c
            };
            let out = cmd
                .current_dir(&self.lean)
                .output()
                .map_err(|e| e.to_string())?;
            let log = String::from_utf8_lossy(&out.stdout).into_owned()
                + &String::from_utf8_lossy(&out.stderr);
            fs::write(keep.join("build.log"), &log).map_err(|e| e.to_string())?;
            if !out.status.success() {
                for d in diagnose(&dir, &log) {
                    eprintln!("multi-region: {d}");
                }
                return Err(format!(
                    "lake build {target} failed (log: {})",
                    keep.join("build.log").display()
                ));
            }
            eprintln!("multi-region: built {target}");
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
            exe: Some(r.join("target/release/nocompiler-rel")),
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

    /// Regenerates the committed example `L4Gen.Caller2`: `inc3` by the hand-written region
    /// equivalence `L4Gen.Caller2Hand.Inc3.eq`, `mul5` by the checks (runs the region proofs;
    /// build the release CLI first). `cargo test --release -p nocompiler-rel -- --ignored caller2`
    #[test]
    #[ignore]
    fn caller2() {
        std::env::set_current_dir(root()).unwrap();
        let mut s = spec(
            &[
                "inc3:examples/l4gen/inc3_fast.s@L4Gen.Caller2Hand.Inc3.eq",
                "mul5:examples/l4gen/mul5_fast.s",
            ],
            "Caller2",
        );
        s.elf = "examples/l4gen/caller2.elf".into();
        s.lean = "lean".into();
        let report = s.generate().unwrap();
        assert_eq!(report["theorem"], "L4Gen.Caller2.Main.l4_contracts");
    }
}
