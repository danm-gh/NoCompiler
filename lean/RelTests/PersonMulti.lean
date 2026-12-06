import RelTests.PersonL4
import NoCompiler.Rel.ReplaceMixedMultiElf

/-!
# person, two regions replaced at once: requant and ConvPerChannel (docs/implementation/multi-region.md)

The candidate file is person-orig patched twice:
- `MultiplyByQuantizedMultiplier` (140 B at 0x8dbf4) by candidate B2, as in `RelTests/PersonL4`;
- `ConvPerChannel` (1,948 B at 0x8d3e8, file offset 0x7c3e8) by candidate bytes `cb`.

The theorem is `refineMM` with two segment certificates:
- requant's is `typedSeg` from its region checks, all kernel-checked (`RequantRegion.region_ok`,
  B2's words bound in the twice-patched image);
- ConvPerChannel's is a parameter `conv : Seg …` with domain `[(0x8d3e8, 1948)]`. No
  ConvPerChannel candidate is certified yet: the pair-dot candidate needs loop alignment that the
  rel checker does not infer (docs/implementation/type-guided.md §8.6), and `regionChecks` requires a
  memory-free candidate. Any certificate for that region plugs in here, whichever check makes it.

Kernel-checked here, for every `cb` of 1,948 bytes:
- B2's words bound in the twice-patched image;
- the two images fetch the same outside both regions;
- the regions disjoint;
- the two processes start equal but for memory in the union of the two patched ranges.
No rule mentions person: the instance uses only the generic lemmas of `Rel/ReplaceMixedMulti` and
`Rel/ReplaceMixedMultiElf`.
-/
set_option maxRecDepth 100000

namespace RelTests.PersonMulti
open NoCompiler NoCompiler.Deployment NoCompiler.Rel NoCompiler.Rel.ReplaceCtxRV64
open NoCompiler.Rel.ReplaceMixed NoCompiler.Rel.ReplaceMixedElf NoCompiler.Rel.ReplaceMixedMulti
open RelTests.PersonL4
open RelTests.Requant.R
open NoCompiler.Rel.Replace.Safe (FaultFreeS TermS)

/-! ## The twice-patched file -/

/-- File offset of ConvPerChannel (address 0x8d3e8 in the text segment). -/
abbrev fo2 : Nat := 0x7c3e8

/-- ConvPerChannel's domain. -/
def convD : Dom := [(0x8d3e8, 1948)]

/-- The candidate: person-orig with requant replaced by B2 and ConvPerChannel by `cb`. -/
noncomputable def elfR2 (cb : List UInt8) : Elf := patchElf elfR fo2 cb

noncomputable def imgR2 (cb : List UInt8) : RV64Mixed.Image :=
  textImage (elfR2 cb).bytes 0x8341c 0x7241c 0x5974c

/-- Byte `j` of the twice-patched text. -/
noncomputable def getR2 (cb : List UInt8) (j : Nat) : Option Byte :=
  if j < 0x5974c ∧ fo2 ≤ 0x7241c + j ∧ 0x7241c + j < fo2 + cb.length then
    (cb[0x7241c + j - fo2]?).map toByte
  else getR j

theorem hs2 {cb : List UInt8} (hcb : cb.length = 1948) : fo2 + cb.length ≤ elfR.bytes.size := by
  rw [hcb, bytesR_size]; decide

theorem imgR2_get {cb : List UInt8} (hcb : cb.length = 1948) :
    (fun j => (imgR2 cb).bytes[j]?) = getR2 cb := by
  funext j
  have hR := congrFun imgR_get j
  simp only [imgR, textImage_get] at hR
  simp only [imgR2, textImage_get, elfR2, patchElf]
  rw [patch_get (hs2 hcb)]
  unfold getR2
  by_cases h1 : j < 0x5974c
  · by_cases h2 : fo2 ≤ 0x7241c + j ∧ 0x7241c + j < fo2 + cb.length
    · rw [if_pos h1, if_pos h2, if_pos ⟨h1, h2⟩]
    · rw [if_pos h1, if_neg h2, if_neg (fun h => h2 h.2), ← hR, if_pos h1]
  · rw [if_neg h1, if_neg (fun h => h1 h.1), ← hR, if_neg h1]

theorem fetchR2 {cb : List UInt8} (hcb : cb.length = 1948) :
    (imgR2 cb).fetch = fetchG (getR2 cb) 0x8341c := by
  rw [fetch_eq_fetchG, imgR2_get hcb]; rfl

theorem getR2_getR {cb : List UInt8} (hcb : cb.length = 1948) {j : Nat}
    (h : ¬ (fo2 ≤ 0x7241c + j ∧ 0x7241c + j < fo2 + 1948)) : getR2 cb j = getR j := by
  unfold getR2
  rw [if_neg]
  rintro ⟨-, h1, h2⟩
  rw [hcb] at h2
  exact h ⟨h1, h2⟩

/-- Outside ConvPerChannel's bytes, the twice-patched image fetches as the once-patched one. -/
theorem fetchR2_R {cb : List UInt8} (hcb : cb.length = 1948) (pc : Word)
    (h : ¬ Shared.Dom.mem convD pc) : (imgR2 cb).fetch pc = imgR.fetch pc := by
  simp only [convD, Shared.Dom.mem, List.any_cons, List.any_nil, Bool.or_false,
    decide_eq_true_eq] at h
  rw [fetchR2 hcb, fetchR]
  by_cases he : pc = 0x8d3e6
  · subst he
    apply fetchG_congr2
    · exact getR2_getR hcb (by decide)
    · exact getR2_getR hcb (by decide)
    · have e0 : getR (((0x8d3e6 : Word) - 0x8341c).toNat) = some 0x1f := by decide +kernel
      have e1 : getR (((0x8d3e6 : Word) - 0x8341c).toNat + 1) = some 0x96 := by decide +kernel
      intro a b ha hb
      rw [e0] at ha; rw [e1] at hb
      cases ha; cases hb
      exact .inr (by decide)
  by_cases ha : aligned pc 2
  · apply fetchG_congr
    intro k hk
    apply getR2_getR hcb
    simp only [aligned] at ha
    intro ⟨h1, h2⟩
    simp only [fo2] at h1 h2
    apply h
    bv_omega
  · simp [fetchG, ha]

/-- B2's words are bound in the twice-patched image (they lie outside ConvPerChannel's bytes). -/
theorem bindR2 {cb : List UInt8} (hcb : cb.length = 1948) : bindB (imgR2 cb) codeR = true := by
  have hb := bindR
  rw [bindB_eq] at hb ⊢
  rw [← hb]
  apply bindF_congr
  intro k hk
  have hsz : codeR.words.size = 35 := by decide +kernel
  have hbase : codeR.base = 0x8dbf4 := by decide +kernel
  apply fetchR2_R hcb
  rw [hsz] at hk
  rw [hbase]
  simp only [convD, Shared.Dom.mem, List.any_cons, List.any_nil, Bool.or_false,
    decide_eq_true_eq]
  bv_omega

/-! ## The two regions -/

/-- The replaced code bytes: ConvPerChannel's and requant's. -/
abbrev Z2 (x : Word) : Prop := inRegion 0x8d3e8 0x8db84 x.toNat = true ∨ Z x

/-- requant's segment certificate in the twice-patched pair (from its kernel-checked region
    checks). -/
noncomputable def rqSeg (E : SysEnv) (T : Typed.TokEnv) {cb : List UInt8} (hcb : cb.length = 1948) :
    Seg E imgL (imgR2 cb) Z2 :=
  typedSeg T RelTests.RequantRegion.region_ok tab_ok outs_ok zone_ok noFp_ok bindL (bindR2 hcb)
    dom_ok entry_ok

theorem conv_mem (pc : Word) : Shared.Dom.mem convD pc ↔ (pc - 0x8d3e8).toNat < 1948 := by
  simp [convD, Shared.Dom.mem]

theorem disjoint {E : SysEnv} {T : Typed.TokEnv} {cb : List UInt8} (hcb : cb.length = 1948)
    (conv : Seg E imgL (imgR2 cb) Z2) (hcD : conv.D = convD) :
    Disjoint E imgL (imgR2 cb) Z2 [rqSeg E T hcb, conv] := by
  have hx : ∀ pc, (regionDL fnL []).mem pc → ¬ Shared.Dom.mem convD pc := by
    intro pc h1 h2
    rw [region_mem] at h1; rw [conv_mem] at h2
    bv_omega
  intro g hg h hh
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg hh
  rcases hg with rfl | rfl <;> rcases hh with rfl | rfl
  · exact .inl rfl
  · exact .inr fun pc h1 h2 => hx pc h1 (hcD ▸ h2)
  · exact .inr fun pc h1 h2 => hx pc h2 (hcD ▸ h1)
  · exact .inl rfl

theorem unionD_eq {E : SysEnv} {T : Typed.TokEnv} {cb : List UInt8} (hcb : cb.length = 1948)
    (conv : Seg E imgL (imgR2 cb) Z2) (hcD : conv.D = convD) :
    unionD [rqSeg E T hcb, conv] = regionDL fnL [] ++ convD := by
  simp [unionD, rqSeg, hcD]

/-- **The two images fetch the same outside both regions.** -/
theorem hfetch2 {E : SysEnv} {T : Typed.TokEnv} {cb : List UInt8} (hcb : cb.length = 1948)
    (conv : Seg E imgL (imgR2 cb) Z2) (hcD : conv.D = convD) (pc : Word)
    (h : ¬ (unionD [rqSeg E T hcb, conv]).mem pc) : imgL.fetch pc = (imgR2 cb).fetch pc := by
  rw [unionD_eq hcb conv hcD] at h
  simp only [Shared.Dom.mem, List.any_append, Bool.or_eq_true, not_or] at h
  rw [hfetch pc h.1, fetchR2_R hcb pc h.2]

/-! ## The processes -/

theorem patch_ok2 {cb : List UInt8} (hcb : cb.length = 1948) :
    patchOkB elfR fo2 cb.length 0x8d3e8 = true := by
  rw [hcb]; decide +kernel

theorem same_bytes2 {cb : List UInt8} (hcb : cb.length = 1948) (x : Word) (hx : ¬ Z2 x) :
    elfL.byte x = (elfR2 cb).byte x := by
  simp only [Z2, not_or] at hx
  refine (same_bytes x hx.2).trans (byte_patch (patch_ok2 hcb) (hs2 hcb) x ?_)
  rw [hcb]
  intro h; apply hx.1
  simp only [inRegion, decide_eq_true_eq]; omega

theorem bytesR2_size {cb : List UInt8} (hcb : cb.length = 1948) :
    (elfR2 cb).bytes.size = 1000336 := by
  show (patchBytes elfR.bytes fo2 cb).size = _
  rw [patch_size (hs2 hcb), bytesR_size]

theorem seg_textR2 (cb : List UInt8) (x : Word) (h1 : 0x8341c ≤ x.toNat)
    (h2 : x.toNat < 0x8341c + 0x5974c) : (elfR2 cb).segmentAt x = some textSeg := by
  have h := seg_text x h1 h2
  unfold Elf.segmentAt at h ⊢
  rw [show elfL.segments = segs from rfl, page_eq] at h
  rw [show (elfR2 cb).segments = segs from rfl, show (elfR2 cb).page = linux4K from rfl]
  exact h

theorem entry_eq2 (cb : List UInt8) : elfL.entry = (elfR2 cb).entry := by
  unfold elfR2 patchElf
  exact entry_eq

theorem byteR2 {cb : List UInt8} (hcb : cb.length = 1948) (i : Nat) (hi : i < 0x5974c) :
    (elfR2 cb).byte (0x8341c + BitVec.ofNat 64 i) = (imgR2 cb).bytes[i]? :=
  textImage_byte (elf := elfR2 cb) (base := 0x8341c) (off := 0x7241c) (n := 0x5974c) (s := textSeg)
    (fun x h1 h2 => seg_textR2 cb x h1 h2) rfl (by decide)
    (by rw [show (elfR2 cb).page = linux4K from rfl]; decide)
    (by rw [show (elfR2 cb).page = linux4K from rfl]; decide)
    (by decide) (by rw [bytesR2_size hcb]; decide) hi

theorem imgR2_size {cb : List UInt8} (hcb : cb.length = 1948) : (imgR2 cb).bytes.size = 0x5974c :=
  textImage_size _ _ _ _ (by rw [bytesR2_size hcb]; decide)

/-! ## The theorems -/

/-- **person with requant and ConvPerChannel replaced at once.** For coupled Linux handoffs of
    person-orig and the candidate (requant replaced by B2, ConvPerChannel by `cb`) with the same
    auxiliary vector, the same floating-point registers and system calls answered by a fixed
    environment `E`: both code images are loaded, and every run of the original from its initial
    state is matched by the candidate's from its own, the results equal but for memory in the two
    replaced ranges. Given: a segment certificate `conv` for ConvPerChannel. Hypotheses on the
    original's run (docs/implementation/replacement-notes.md §14, docs/implementation/multi-region.md): H-safe, H-term, H-cfi and H-entry for each
    region, H-miss outside both regions, H-sys. -/
theorem person_multi (E : SysEnv) {inL inR : Linux.Input} {chL chR : LinuxRV64.Choice}
    (h : Linux.Coupled inL inR chL chR) (aux : chL.auxiliary = chR.auxiliary)
    (fp : NoCompiler.Reg → Word) (T : Typed.TokEnv) (cb : List UInt8) (hcb : cb.length = 1948)
    (conv : Seg E imgL (imgR2 cb) Z2) (hcD : conv.D = convD)
    (hsafe : FaultFreeS (stepM E imgL) (inP fullDom) (initM elfL inL chL fp))
    (hterm : TermS (stepM E imgL) (inP fullDom) (initM elfL inL chL fp))
    (hcfiR : CfiHyp E imgL fullDom (initM elfL inL chL fp) (regionDL fnL []) fnL.entry)
    (hcfiC : CfiHyp E imgL fullDom (initM elfL inL chL fp) convD conv.e)
    (hentryR : EntryHypM E imgL fullDom (initM elfL inL chL fp) fnL T)
    (hentryC : ∀ l, ReachedM E imgL fullDom (initM elfL inL chL fp) l → inP fullDom l →
      l.integer.pc = conv.e → conv.Pre l)
    (hmiss : MissHypM E imgL fullDom (initM elfL inL chL fp) (regionDL fnL [] ++ convD) Z2)
    (hsys : SysHypM E imgL (imgR2 cb) fullDom (initM elfL inL chL fp) Z2) :
    Loaded imgL (initM elfL inL chL fp) ∧ Loaded (imgR2 cb) (initM (elfR2 cb) inR chR fp) ∧
    Core.TotalRefine (stepM E imgL) (stepM E (imgR2 cb)) (inP fullDom) (inP fullDom)
      (InvMM E imgL (imgR2 cb) fullDom (initM elfL inL chL fp) Z2 [rqSeg E T hcb, conv])
      (initM elfL inL chL fp) (initM (elfR2 cb) inR chR fp) := by
  refine ⟨loaded_of (img := imgL) fun i hi => byteL i (imgL_size ▸ hi),
    loaded_of (img := imgR2 cb) fun i hi => byteR2 hcb i (imgR2_size hcb ▸ hi), ?_⟩
  refine refineMM (disjoint hcb conv hcD) (hfetch2 hcb conv hcD) (fun _ _ _ _ => fullDom_mem _)
    (agm_initial (elfL := elfL) (elfR := elfR2 cb) h aux (entry_eq2 cb) (same_bytes2 hcb) fp) hsafe hterm ?_ ?_
    (by rw [unionD_eq hcb conv hcD]; exact hmiss) hsys
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · exact hcfiR
    · rw [hcD]; exact hcfiC
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · exact hentryR
    · exact hentryC

/-- **person, two regions, prefixes** (no termination): the hypotheses of `person_multi` without
    H-term, and ConvPerChannel's original run existing (`conv.Total`; requant's is from its typed
    check). -/
theorem person_multi_prefix (E : SysEnv) {inL inR : Linux.Input} {chL chR : LinuxRV64.Choice}
    (h : Linux.Coupled inL inR chL chR) (aux : chL.auxiliary = chR.auxiliary)
    (fp : NoCompiler.Reg → Word) (T : Typed.TokEnv) (cb : List UInt8) (hcb : cb.length = 1948)
    (conv : Seg E imgL (imgR2 cb) Z2) (hcD : conv.D = convD) (htotC : conv.Total)
    (hsafe : FaultFreeS (stepM E imgL) (inP fullDom) (initM elfL inL chL fp))
    (hcfiR : CfiHyp E imgL fullDom (initM elfL inL chL fp) (regionDL fnL []) fnL.entry)
    (hcfiC : CfiHyp E imgL fullDom (initM elfL inL chL fp) convD conv.e)
    (hentryR : EntryHypM E imgL fullDom (initM elfL inL chL fp) fnL T)
    (hentryC : ∀ l, ReachedM E imgL fullDom (initM elfL inL chL fp) l → inP fullDom l →
      l.integer.pc = conv.e → conv.Pre l)
    (hmiss : MissHypM E imgL fullDom (initM elfL inL chL fp) (regionDL fnL [] ++ convD) Z2)
    (hsys : SysHypM E imgL (imgR2 cb) fullDom (initM elfL inL chL fp) Z2)
    {x : RV64Mixed.State}
    (hx : Core.Steps (stepM E (imgR2 cb)) (inP fullDom) (initM (elfR2 cb) inR chR fp) x) :
    ∃ l r, ReachedM E imgL fullDom (initM elfL inL chL fp) l ∧
      Core.Steps (stepM E (imgR2 cb)) (inP fullDom) x r ∧ AgM Z2 l r := by
  refine prefixMM (gs := [rqSeg E T hcb, conv]) (disjoint hcb conv hcD) (hfetch2 hcb conv hcD)
    (fun _ _ _ _ => fullDom_mem _) (agm_initial (elfL := elfL) (elfR := elfR2 cb) h aux (entry_eq2 cb) (same_bytes2 hcb) fp) hsafe ?_ ?_ ?_
    (by rw [unionD_eq hcb conv hcD]; exact hmiss) hsys hx
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · exact typedSeg_total _ _ _ _ _ _ _ _ _ _
    · exact htotC
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · exact hcfiR
    · rw [hcD]; exact hcfiC
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · exact hentryR
    · exact hentryC

#print axioms person_multi
#print axioms person_multi_prefix

/-! Negatives -/

/-- requant's and ConvPerChannel's domains are disjoint, but a ConvPerChannel domain reaching
    into requant would not be (the disjointness is a real condition). -/
example : ¬ ∀ pc : Word, (regionDL fnL []).mem pc → ¬ Shared.Dom.mem [(0x8d3e8, 2100)] pc := by
  intro h
  apply h 0x8dbf4
  · rw [region_mem]; decide
  · simp [Shared.Dom.mem]

/-- The fetch straddling ConvPerChannel's start is undecodable in the original (a 48-bit-or-longer
    encoding prefix), so it reads no byte of the replaced range. -/
example : fetchG getL 0x8341c 0x8d3e6 = none := by decide +kernel

end RelTests.PersonMulti
