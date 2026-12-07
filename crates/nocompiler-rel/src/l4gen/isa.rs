//! Per-ISA abstraction for `l4gen` and `l4multi`.
//!
//! Keeps ELF64 parsing, segment/page validation, `prove` invocation, certificate splitting,
//! chunked scan generation, `ProofBuild` auditing, and multi-region orchestration completely
//! ISA-independent; each supported ISA (`rv64`, `a64`) implements [`L4Isa`].

use std::collections::BTreeSet;

use super::{Text, deadstack};

/// ELF `e_machine` for RISC-V (`EM_RISCV`).
pub(crate) const EM_RISCV: u16 = 243;

/// Per-ISA operations for single- and multi-region L4 generation.
pub(crate) trait L4Isa: Sync {
    /// `--target` value passed to `nocompiler-rel prove`.
    fn target_name(&self) -> &'static str;
    /// Comma-separated list of all observed registers when no dead-register map is used.
    fn all_outs(&self) -> &'static str;
    /// Comma-separated list of ABI-kept + result registers when a dead-register map closes.
    fn abi_outs(&self, results: Option<&[u8]>) -> String;
    /// Lean list of observed register numbers for `obsOf [...]`.
    fn obs_list(&self, closed: bool, results: Option<&[u8]>) -> String;
    /// Structured result register numbers from a typed-assembly candidate's `#: fn` signature.
    fn sig_outs(&self, src: &str, fname: &str) -> Option<Vec<u8>>;
    /// Disassemble `[lo, hi)` of `text` into typed assembly with `header` and labels for
    /// in-region branch targets.
    fn disassemble_region(
        &self,
        text: &Text,
        header: &[&str],
        fname: &str,
        lo: u64,
        hi: u64,
    ) -> Result<String, String>;
    /// Validate that every instruction in `[lo, hi)` of a separately linked candidate has no
    /// external control-flow or PC-relative data dependency, returning its 32-bit words.
    fn check_linked_region(&self, image: &Text, lo: u64, hi: u64) -> Result<Vec<u32>, String>;
    /// Call sites in `[a, b)` targeting `entry`.
    fn call_sites(&self, text: &Text, a: u64, b: u64, entry: u64) -> BTreeSet<u64>;
    /// Return addresses corresponding to `sites`.
    fn return_sites(&self, sites: &BTreeSet<u64>) -> Vec<u64> {
        sites.iter().map(|s| s + 4).collect()
    }
    /// Scan the text segment for call sites and precheck failures (CFI static entries,
    /// fall-throughs, call-site alignment, immediate-pair address materialization).
    fn precheck_text(&self, text: &Text, lo: u64, hi: u64) -> (BTreeSet<u64>, Vec<String>);
    /// Forward dead-register map from return sites (if supported and closed).
    fn dead_map(
        &self,
        text: &Text,
        rets: &[u64],
        outs: Option<&[u8]>,
        lo: u64,
        hi: u64,
    ) -> Option<Vec<(u64, Vec<u8>)>>;
    /// Extended dead-register map with jump contracts (diagnostic report).
    fn dead_map_x(
        &self,
        text: &Text,
        elf_bytes: &[u8],
        rets: &[u64],
        outs: Option<&[u8]>,
        lo: u64,
        hi: u64,
    ) -> Option<Vec<String>>;
    /// Dead stack-zone map when `--stack-zone > 0`.
    #[allow(clippy::too_many_arguments)]
    fn stack_map(
        &self,
        text: &Text,
        elf_bytes: &[u8],
        rets: &[u64],
        dead: &[(u64, Vec<u8>)],
        zone: u64,
        lo: u64,
        hi: u64,
    ) -> Result<deadstack::StackMapX, String>;
    /// Extract the left/right typed export namespaces from `Stage1.lean` into `{p}.Left`/`{p}.Right`.
    fn stage1_exports(&self, stage1: &str, p: &str) -> Result<String, String>;
    /// Emit `Region.lean` for a single-region instance.
    #[allow(clippy::too_many_arguments)]
    fn region_module(
        &self,
        p: &str,
        stage1: &str,
        cert: Option<&str>,
        fname: &str,
        orig: &str,
        cand: &str,
        infer: &str,
    ) -> Result<String, String>;
    /// Previous PC whose fetch could straddle `r_lo` (`Some(r_lo - 2)` for variable-width RV64C;
    /// `None` for fixed-width 4-byte AArch64).
    fn straddle_prev(&self, r_lo: u64) -> Option<u64>;
}

/// Select the [`L4Isa`] implementation for an ELF `e_machine` value.
pub(crate) fn isa_for_machine(machine: u16) -> Result<&'static dyn L4Isa, String> {
    match machine {
        EM_RISCV => Ok(&super::rv64::RV64_ISA),
        m => Err(format!(
            "unsupported ELF e_machine {m}: expected RISC-V (243)"
        )),
    }
}
