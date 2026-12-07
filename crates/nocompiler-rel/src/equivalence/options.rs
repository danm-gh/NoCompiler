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
// Options

#[derive(Default, Debug, Clone)]
pub struct Opts {
    pub left: String,
    pub right: String,
    pub outs: String,
    pub zone: Option<u64>,
    /// `--entry-zone N`: the right function may start with different memory in the `N` bytes below
    /// `sp` (`Cert.entryZone`; typed pairs, `--kernel`: also `total_equiv_left_zone`).
    pub entry_zone: u64,
    pub pre: Vec<String>,
    pub sext: String,
    pub range: Vec<String>,
    pub region: Vec<String>,
    pub keep: Option<String>,
    pub lemmas: Option<String>,
    /// `--goal-secs N`: report each goal of the path checker still undecided after `N` seconds
    /// (as a goal to prove by hand; 0: off). Default 60.
    pub goal_secs: Option<u64>,
    /// `--goal-rounds N`: after a rejection with an open goal, assume the goal and check again,
    /// up to `N` times (collects the goals to prove by hand). Default 0.
    pub goal_rounds: u32,
    pub kernel: bool,
    pub no_dag: bool,
    pub dag: bool,
    pub bv: bool,
    pub cert: Option<String>,
    pub prove: bool,
    /// Explicit inference override ("rust" or "lean"). Empty uses the target default.
    pub infer: String,
    pub paths: bool,
    pub no_sty: bool,
    pub no_cap: bool,
    /// Print both sides (images, labels) instead of running the general checker.
    pub sides: bool,
    /// `--target riscv64|aarch64`: what the sides must be (else taken from the linked ELF).
    pub target: Option<String>,
    pub(crate) replacement: bool,
    pub(crate) require_typed: bool,
}

pub(crate) const USAGE: &str = "usage: nocompiler-rel prove LEFT.s[:fn] RIGHT.s[:fn] [--outs a0,a1] [--zone N] [--entry-zone N] \
[--pre TM] [--sext a0,a1] [--range REG:LO:HI] [--region REG:OFF:LEN] [--lemmas FILE.lem] [--goal-secs N] [--goal-rounds N] [--bv] [--dag] \
[--no-dag] [--infer rust|lean] [--kernel-only] [--require-typed] [--keep DIR] [--cert FILE] [--prove] [--sides] [--target riscv64|aarch64]\n  limits (default: the environment variable, else the default): --mem 8G (REL_MEM), --timeout S (REL_TIMEOUT, 3600),\n  --safe-secs S (REL_SAFE_SECS, 180), --sat-secs S (REL_SAT_SECS, 300), --bv-secs S (REL_BV_SECS, 1200), --lemma-secs S (REL_LEMMA_SECS, 300)";

/// Parse the flags of `prove` (and `verify`).
pub fn parse_args(args: &[String]) -> Result<Opts, String> {
    let mut o = Opts {
        outs: "a0".into(),
        // the proof mode (docs/trust.md "Proof modes"): native unless kernel-only is selected
        kernel: nocompiler_typed::prove::kernel_only(),
        ..Default::default()
    };
    let mut pos = Vec::new();
    let mut i = 0;
    while i < args.len() {
        let a = args[i].as_str();
        let (flag, inline) = match a.split_once('=') {
            Some((f, v)) if f.starts_with("--") => (f, Some(v.to_string())),
            _ => (a, None),
        };
        let mut val = || -> Result<String, String> {
            if let Some(v) = inline.clone() {
                return Ok(v);
            }
            i += 1;
            args.get(i).cloned().ok_or(format!("{flag} needs a value"))
        };
        match flag {
            "--outs" => o.outs = val()?,
            "--zone" => o.zone = Some(val()?.parse().map_err(|e| format!("--zone: {e}"))?),
            "--entry-zone" => {
                o.entry_zone = val()?.parse().map_err(|e| format!("--entry-zone: {e}"))?
            }
            "--pre" => o.pre.push(val()?),
            "--sext" => o.sext = val()?,
            "--range" => o.range.push(val()?),
            "--region" => o.region.push(val()?),
            "--keep" => o.keep = Some(val()?),
            // (`--hand`: the earlier name of the goals' file)
            "--lemmas" | "--hand" => o.lemmas = Some(val()?),
            "--goal-secs" => {
                o.goal_secs = Some(val()?.parse().map_err(|e| format!("--goal-secs: {e}"))?)
            }
            "--goal-rounds" => {
                o.goal_rounds = val()?.parse().map_err(|e| format!("--goal-rounds: {e}"))?
            }
            "--cert" => o.cert = Some(val()?),
            "--infer" => {
                let v = val()?;
                if v != "rust" && v != "lean" {
                    return Err(format!("--infer: rust or lean, not {v}"));
                }
                o.infer = v;
            }
            // `--kernel-only` (the global flag) is taken before parsing; `--kernel` is its old name
            "--kernel" | "--kernel-only" => o.kernel = true,
            "--require-typed" => o.require_typed = true,
            "--no-dag" => o.no_dag = true,
            "--dag" => o.dag = true,
            "--bv" => o.bv = true,
            "--prove" => o.prove = true,
            "--paths" => o.paths = true,
            "--no-sty" => o.no_sty = true,
            "--no-cap" => o.no_cap = true,
            "--sides" => o.sides = true,
            "--target" => {
                let v = val()?;
                let v = match v.as_str() {
                    "aarch64" | "arm64" | "aarch64-unknown-elf" => "aarch64",
                    "riscv64" | "riscv" | "riscv64-unknown-elf" => "riscv64",
                    _ => return Err(format!("--target: riscv64 or aarch64, not {v}")),
                };
                set_setting("REL_TARGET", v.into());
                o.target = Some(v.into());
            }
            f if SETTING_FLAGS.iter().any(|(n, _)| *n == f) => {
                let var = SETTING_FLAGS
                    .iter()
                    .find(|(n, _)| *n == f)
                    .map(|x| x.1)
                    .unwrap_or("");
                set_setting(var, val()?);
            }
            "-h" | "--help" => return Err(USAGE.into()),
            f if f.starts_with("--") => return Err(format!("unknown flag {f}\n{USAGE}")),
            _ => pos.push(a.to_string()),
        }
        i += 1;
    }
    if pos.len() != 2 {
        return Err(USAGE.into());
    }
    o.left = pos[0].clone();
    o.right = pos[1].clone();
    Ok(o)
}

/// A register by ABI name or `xN`.
pub fn reg(name: &str) -> Result<u8, String> {
    let n = name.trim();
    let r = match n {
        "zero" => 0,
        "ra" => 1,
        "sp" => 2,
        "gp" => 3,
        "tp" => 4,
        "t0" => 5,
        "t1" => 6,
        "t2" => 7,
        "s0" | "fp" => 8,
        "s1" => 9,
        _ => {
            let num = |p: &str| n.strip_prefix(p).and_then(|d| d.parse::<u8>().ok());
            if let Some(k) = num("a").filter(|k| *k < 8) {
                10 + k
            } else if let Some(k) = num("s").filter(|k| (2..12).contains(k)) {
                16 + k
            } else if let Some(k) = num("t").filter(|k| (3..7).contains(k)) {
                25 + k
            } else if let Some(k) = num("x").filter(|k| *k < 32) {
                k
            } else {
                return Err(format!("unknown register {n}"));
            }
        }
    };
    Ok(r)
}

pub(crate) fn int0(s: &str) -> Result<i128, String> {
    let s = s.trim();
    let (neg, b) = match s.strip_prefix('-') {
        Some(r) => (true, r),
        None => (false, s),
    };
    let v = if let Some(h) = b.strip_prefix("0x").or(b.strip_prefix("0X")) {
        i128::from_str_radix(h, 16)
    } else {
        b.parse::<i128>()
    }
    .map_err(|e| format!("{s}: {e}"))?;
    Ok(if neg { -v } else { v })
}

/// `REG:OFF:LEN` as a Lean region `(reg, off, len)`.
pub fn region(text: &str) -> Result<String, String> {
    let p: Vec<&str> = text.split(':').collect();
    if p.len() != 3 {
        return Err(format!("{text}: REG:OFF:LEN expected"));
    }
    // no permission given: writable (every pair disjoint, as before the flag)
    Ok(format!(
        "({}, {}, {}, true)",
        reg(p[0])?,
        int0(p[1])?,
        int0(p[2])?
    ))
}
