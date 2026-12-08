//! Per-ISA abstraction for `l4gen` and `l4multi`.
//!
//! Keeps ELF64 parsing, segment/page validation, `prove` invocation, certificate splitting,
//! chunked scan generation, `ProofBuild` auditing, and multi-region orchestration completely
//! ISA-independent; each supported ISA (`rv64`, `a64`) implements [`L4Isa`].

use std::collections::BTreeSet;

use super::{Text, deadstack};

/// ELF `e_machine` for RISC-V (`EM_RISCV`).
pub(crate) const EM_RISCV: u16 = 243;
/// ELF `e_machine` for AArch64 (`EM_AARCH64`).
pub(crate) const EM_AARCH64: u16 = 183;

/// Static Lean template configuration for one ISA, parameterizing the single shared template set
/// under `l4gen/*.lean.in` and `l4multi/*.lean.in`.
pub(crate) struct IsaLean {
    pub(crate) emachine: u16,
    pub(crate) isa_label: &'static str,
    pub(crate) page_rules: &'static str,
    pub(crate) image_type: &'static str,
    pub(crate) choice_type: &'static str,
    pub(crate) coupled_pred: &'static str,
    pub(crate) fp_binder: &'static str,
    pub(crate) fp_imp_binder: &'static str,
    pub(crate) fp_arg: &'static str,
    pub(crate) init_l: &'static str,
    pub(crate) init_r: &'static str,
    pub(crate) agm_init: &'static str,
    pub(crate) region_ok_imports: &'static str,
    pub(crate) region_ok_opens: &'static str,
    pub(crate) elf_imports: &'static str,
    pub(crate) elf_opens: &'static str,
    pub(crate) cfi_imports: &'static str,
    pub(crate) cfi_opens: &'static str,
    pub(crate) hyps_imports: &'static str,
    pub(crate) hyps_opens: &'static str,
    pub(crate) addr_imports: &'static str,
    pub(crate) addr_opens: &'static str,
    pub(crate) main_imports: &'static str,
    pub(crate) main_opens: &'static str,
    pub(crate) multi_elf_imports: &'static str,
    pub(crate) multi_elf_opens: &'static str,
    pub(crate) no_sys_name: &'static str,
    pub(crate) agm_pred: &'static str,
    #[allow(dead_code)]
    pub(crate) seg_of_eq_name: &'static str,
}

/// Dead-register map entries `(pc, dead_regs)`.
pub(crate) type DeadMap = Vec<(u64, Vec<u8>)>;

/// Per-ISA operations for single- and multi-region L4 generation.
pub(crate) trait L4Isa: Sync {
    /// `--target` value passed to `nocompiler-rel prove`.
    fn target_name(&self) -> &'static str;
    /// Static Lean template strings for this ISA.
    fn lean(&self) -> &'static IsaLean;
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
    /// fall-throughs, call-site alignment, address materialization).
    fn precheck_text(&self, text: &Text, lo: u64, hi: u64) -> (BTreeSet<u64>, Vec<String>);
    /// Parse `--dead-regs` or compute default caller-saved dead registers from `outs`.
    fn dead_regs(
        &self,
        spec: Option<&str>,
        outs: Option<&[u8]>,
    ) -> Result<Option<BTreeSet<u8>>, String>;
    /// Forward dead-register map from return sites (if supported and closed).
    fn dead_map(
        &self,
        text: &Text,
        rets: &[u64],
        k0: &BTreeSet<u8>,
        lo: u64,
        hi: u64,
    ) -> Option<DeadMap>;
    /// Extended dead-register map with jump contracts (diagnostic report).
    fn dead_map_x(
        &self,
        text: &Text,
        elf_bytes: &[u8],
        rets: &[u64],
        k0: &BTreeSet<u8>,
        lo: u64,
        hi: u64,
    ) -> Option<(DeadMap, Vec<u64>)>;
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
    /// Emit per-fact `pre_ok_k` and `sig_pre` theorems for `RegionOk.lean`.
    fn sig_pre_thms(&self, cert: &str) -> Result<String, String>;
    /// Body of `RegionOk.lean` (`left_ok`..`region_ok`).
    fn region_ok_body(&self, sig_pre: &str) -> String;
    /// Optional straddling-fetch theorem before `getL_getR` in `Elf.lean`.
    fn elf_fetch_before(&self, base: u64, lo: u64) -> String;
    /// Proof body of `hfetch` in `Elf.lean`.
    fn elf_hfetch_proof(&self, jlo: u64, len: u64) -> String;
    /// Invariant expression in single-region `ElfL4.lean` / `Main.lean`.
    fn elf_invm_expr(&self, p: &str) -> String;
    /// Proof body of `l4` in single-region `ElfL4.lean`.
    fn elf_l4_proof(&self, p: &str, rd_arg: &str) -> String;
    /// Walk theorems and `scan` theorems in `Cfi.lean`.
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
    ) -> String;
    /// Body of `Hyps.lean` (call sites, region scan, entry, noEcall/noSvc, sys).
    #[allow(clippy::too_many_arguments)]
    fn hyps_body(
        &self,
        p: &str,
        base: u64,
        lo: u64,
        len: u64,
        nw: u64,
        nh: u64,
        sites_l: &str,
        entry: u64,
        free: &str,
        pre_param: &str,
        pre_arg: &str,
    ) -> String;
    /// Proof body of `hfetchD` in `l4multi/Elf.lean`.
    fn multi_hfetch_proof(
        &self,
        p1: &str,
        base: u64,
        rs: &[(u64, u64)],
        prevs: &[String],
    ) -> String;
    /// Previous PC whose fetch could straddle `r_lo` (`Some(r_lo - 2)` for variable-width RV64C;
    /// `None` for fixed-width 4-byte AArch64).
    fn straddle_prev(&self, r_lo: u64) -> Option<u64>;
    /// Lean type of the tool-checked CFI scan hypothesis for region `fn_l` and `sites`.
    fn cfi_scan_ty(&self, fn_l: &str, sites: &str) -> String;
    /// Lean type of the tool-checked call-sites scan hypothesis for region `fn_l` and `sites`.
    fn call_scan_ty(&self, fn_l: &str, sites: &str) -> String;
    /// Proof term turning `hscan_cfi` into `∀ pc, cfiOk imgL.fetch (regionDL fnL []) fnL.entry pc = true`.
    fn cfi_from_scan(&self, reg_eq: &str, hscan_cfi: &str) -> String;
    /// Proof term discharging `EntryHypM` from tool-checked scan hypotheses.
    #[allow(clippy::too_many_arguments)]
    fn entry_from_scan(
        &self,
        hcfi_term: &str,
        hscan_cfi: &str,
        zero_out: &str,
        hscan_reg: &str,
        hscan_calls: &str,
        pre_arg: &str,
        entry_mem: &str,
        init_out: &str,
        hcall: &str,
        hcallsp: &str,
    ) -> String;
    /// Adapt `entry_from_scan` for `l4multi`'s `EntryHyps` (`inP fullDom l` vs `live l`).
    fn multi_entry_term(&self, entry_term: &str) -> String {
        entry_term.to_owned()
    }
    /// Instruction byte width and static successor PCs at `pc` (for dead-code reachability).
    fn static_succs(&self, text: &Text, pc: u64) -> Option<(u64, Vec<u64>)>;
    /// Maximum signed byte distance of a single-instruction unconditional jump.
    fn max_jump_range(&self) -> u64;
    /// Encode a single-instruction unconditional jump from `from` to `to` (verified by decode).
    fn encode_jump(&self, from: u64, to: u64) -> Result<Vec<u8>, String>;
    /// Encode `bytes` of NOP padding (for aligning a hot-patch entry jump over a wider prefix).
    fn nop_pad(&self, bytes: u64) -> Result<Vec<u8>, String>;
    /// Extract a position-independent instruction prefix of at least `min_bytes` starting at
    /// `slot_lo` (within `[slot_lo, slot_hi)`), returning `(displaced_len, bytes)`.
    fn displaced_prefix(
        &self,
        text: &Text,
        slot_lo: u64,
        slot_hi: u64,
        min_bytes: u64,
    ) -> Result<(u64, Vec<u8>), String>;
    /// Check that `[place_lo, place_hi)` has no static entries or address materializations from
    /// outside `[place_lo, place_hi)` (ignoring the dead bytes inside `[place_lo, place_hi)`).
    fn precheck_placement(&self, text: &Text, place_lo: u64, place_hi: u64) -> Vec<String>;
    /// Lean namespace holding `bindJumpB` / `typedSegOutOfPlace` for this ISA.
    fn oop_ns(&self) -> &'static str;
    /// Lean type of the tool-checked CFI scan hypothesis over an out-of-place domain `dom`.
    fn oop_cfi_scan_ty(&self, dom: &str, fn_l: &str, sites: &str) -> String;
    /// Lean type of the tool-checked call-sites scan hypothesis over an out-of-place domain `dom`.
    fn oop_call_scan_ty(&self, dom: &str, fn_l: &str, sites: &str) -> String;
    /// Lean binder for non-free precondition over an out-of-place domain `dom`.
    fn oop_pre_param(&self, fn_l: &str, dom: &str, binder: &str) -> String;
    /// Lean proof term for `PreHyp` / `PreHypOOP`.
    fn oop_pre_arg(&self, free: bool, free_ok: &str, binder: &str) -> String;
    /// Lean term proving `EntInvOOP` at `reach`.
    #[allow(clippy::too_many_arguments)]
    fn oop_inv_term(
        &self,
        disj: &str,
        ent_mem: &str,
        hcfi: &str,
        hscan_cfi: &str,
        zero_out: &str,
        hscan_reg: &str,
        hscan_calls: &str,
        entry_out: &str,
        hcall: &str,
        hcallsp: &str,
        reach: &str,
    ) -> String;
    /// Lean term discharging `EntryHyps` for `typedSegOutOfPlace`.
    #[allow(clippy::too_many_arguments)]
    fn oop_entry_term(
        &self,
        disj: &str,
        ent_mem: &str,
        hcfi: &str,
        hscan_cfi: &str,
        zero_out: &str,
        hscan_reg: &str,
        hscan_calls: &str,
        pre_arg: &str,
        entry_out: &str,
        hcall: &str,
        hcallsp: &str,
    ) -> String;
    /// Lean predicate for live state (`live` on RV64, `ReplaceMixedA64.live` on AArch64).
    fn live_pred(&self) -> &'static str;
    /// Lean projection for PC of state variable `l` (`l.integer.pc` vs `l.pc`).
    fn pc_of(&self) -> &'static str;
}

/// Select the [`L4Isa`] implementation for an ELF `e_machine` value.
pub(crate) fn isa_for_machine(machine: u16) -> Result<&'static dyn L4Isa, String> {
    match machine {
        EM_RISCV => Ok(&super::rv64::RV64_ISA),
        EM_AARCH64 => Ok(&super::a64::A64_ISA),
        m => Err(format!(
            "unsupported ELF e_machine {m}: expected RISC-V (243) or AArch64 (183)"
        )),
    }
}
