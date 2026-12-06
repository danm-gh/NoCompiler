import RelTests.Armv7emCall
import RelTests.Armv7emLoop
import NoCompiler.Armv7em.Rel.Main
import NoCompiler.Armv7em.Rel.TypedView
import NoCompiler.Armv7em.Sound.Main

/-!
Relational equivalence of real linked Cortex-M4 and Cortex-M7 Thumb-2 ELFs
(`fixtures/armv7em`, clang/lld 15) through the shared relational checker `Rel.Gen`
(`Armv7em.Rel.check` + `Armv7em.Rel.check_sound`), combined with unary typed safety/termination
(`Armv7em.Fn.check` + `Fn.check_sound`) via `Armv7em.Rel.equiv_of_meets` / `equiv_of_exec`.

No fixture-specific instruction replay and no manual functional reference proof appear anywhere
in this file.

Certified real ELF function pairs (Cortex-M4 vs Cortex-M7):
1. `init_pair` (0x8000016, 26 bytes on both):
   - M4: `movw r0,#0; movt r0,#0x2000; movw r1,#8; ldrd r2,r0,[r0]; movt r1,#0x2000;
          strd r2,r0,[r1]; bx lr`
   - M7: `movw r0,#0; movw r1,#8; movt r0,#0x2000; movt r1,#0x2000;
          ldr r2,[r0]; str r2,[r1]; ldr r0,[r0,#4]; str r0,[r1,#4]; bx lr`
   The checker automatically discharges the non-aliasing store-to-load bypass between
   `buf_dst = 0x20000008` and `buf_src + 4 = 0x20000004` and proves equal `r0..r2`, all
   AAPCS32 callee-saved registers, all memory bytes, `pc`, `halted`, and `itState = 0#8`.
   Total equivalence is proved under `loans = ⟨[⟨src, 8⟩], [⟨dst, 8⟩]⟩` and any `P` with
   `loans.le P`.
2. `sum_words` (M4 0x800004c 24B with loop-head `nop` vs M7 0x800004c 22B without `nop`):
   mixed-width `cbz`, `nop`, pre-indexed `ldr r3, [r2, #4]!`, `subs`, `bne`, and a loop cut.
3. `fill_words` (M4 0x8000064 18B vs M7 0x8000062 18B):
   `cmp r1, #0; it eq; bxeq lr` (conditional return inside an IT block), pre-indexed
   `str r2, [r0, #4]!`, `subs`, `bne`, and a loop cut.

Rejected incorrect variants (proved `= false` by `decide +kernel`):
- Overlapping destination (`movw r1, #4` on M7: `dst = 0x20000004` aliases `src + 4`).
- Wrong stored word (`str r2, [r1, #4]` instead of `str r0, [r1, #4]` on M7).
- Clobbered AAPCS32 callee-saved register (`ldr r4, [r0]` on M7).
- Conditional return / IT fallthrough leaving the code domain (`it eq` before `bx lr` on M7).
-/
namespace RelTests.Armv7emEquiv
open NoCompiler NoCompiler.Armv7em NoCompiler.Armv7em.Rel RelTests.Armv7emCall
open NoCompiler.Typed (Sig IExpr Constr)

/-! ## 1. `init_pair` (Cortex-M4 vs Cortex-M7 linked ELFs) -/

def dom : Dom32 := [(0x8000016#32, 0x1a)]

/-- Relational certificate for `init_pair`: compares `r0, r1, r2` (plus `r3, r12, lr`), all
    AAPCS32 callee-saved registers (`r4..r11, sp`), and every memory byte (`zone = 0`). -/
def initPairCert : NoCompiler.Rel.Cert where
  outs := [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩,
           ⟨3, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩]
  zone := 0

/-- Shared `Rel.Gen` certificate check on the actual linked Cortex-M4 and Cortex-M7 ELF bytes. -/
theorem initPair_rel_ok :
    Armv7em.Rel.check Profile.base
      CortexM4Kernels.image dom 0x8000016#32
      CortexM7Kernels.image dom 0x8000016#32
      initPairCert = true := by
  decide +kernel

/-- Partial equivalence lifted directly from `Armv7em.Rel.check_sound`. -/
theorem initPair_partialEquiv :
    Armv7em.Rel.PartialEquiv Profile.base
      CortexM4Kernels.image dom 0x8000016#32
      CortexM7Kernels.image dom 0x8000016#32
      (Armv7em.Rel.Pre Profile.base initPairCert) (obsOf initPairCert) :=
  Armv7em.Rel.check_sound initPair_rel_ok

/-! ### Unary typed safety & termination for `init_pair` via `Armv7em.Fn.check` -/

private def regVarInit : List (Reg4 × Typed.Var) :=
  [(14, 0), (4, 1), (5, 2), (6, 3), (7, 4), (8, 5), (9, 6), (10, 7), (11, 8), (13, 9)]

private def keptInit : List (Reg4 × IExpr) := regVarInit.map fun (r, v) => (r, .var v)

private def constBorrow (addr : Int) (n : Int) (m : Typed.Mode) : Typed.Borrow :=
  ⟨⟨.tt, .bytes ⟨.lit addr, .lit n, m, false, []⟩⟩, []⟩

/-- Exact non-aliasing permission contract: read 8 bytes at `src = 0x20000000`, write 8 bytes
    at `dst = 0x20000008`, 0 bytes of stack. -/
def sigInitPair : Sig :=
  { params := [], inRegs := [], borrow := [constBorrow 0x20000000 8 .ro, constBorrow 0x20000008 8 .rw] }

def fnInitPairM4 : Fn where
  sig := sigInitPair
  entry := 0x8000016#32
  offsets := [0, 4, 8, 12, 16, 20, 24, 26]
  regVar := regVarInit
  fresh := 10
  types :=
    [(0, { regs := keptInit }),
     (1, { regs := keptInit ++ [(0, .lit 0)] }),
     (2, { regs := keptInit ++ [(0, .lit 0x20000000)] }),
     (3, { regs := keptInit ++ [(0, .lit 0x20000000), (1, .lit 8)] }),
     (4, { regs := keptInit ++ [(1, .lit 8)] }),
     (5, { regs := keptInit ++ [(1, .lit 0x20000008)] }),
     (6, { regs := keptInit })]

def fnInitPairM7 : Fn where
  sig := sigInitPair
  entry := 0x8000016#32
  offsets := [0, 4, 8, 12, 16, 18, 20, 22, 24, 26]
  regVar := regVarInit
  fresh := 10
  types :=
    [(0, { regs := keptInit }),
     (1, { regs := keptInit ++ [(0, .lit 0)] }),
     (2, { regs := keptInit ++ [(0, .lit 0), (1, .lit 8)] }),
     (3, { regs := keptInit ++ [(0, .lit 0x20000000), (1, .lit 8)] }),
     (4, { regs := keptInit ++ [(0, .lit 0x20000000), (1, .lit 0x20000008)] }),
     (5, { regs := keptInit ++ [(0, .lit 0x20000000), (1, .lit 0x20000008)] }),
     (6, { regs := keptInit ++ [(0, .lit 0x20000000), (1, .lit 0x20000008)] }),
     (7, { regs := keptInit ++ [(1, .lit 0x20000008)] }),
     (8, { regs := keptInit })]

theorem initPair_m4_ok : fnInitPairM4.check Profile.base CortexM4Kernels.image = true := by
  decide +kernel

theorem initPair_m7_ok : fnInitPairM7.check Profile.base CortexM7Kernels.image = true := by
  decide +kernel

theorem initPair_m4_meets (T : TokEnv32) :
    Meets Profile.base CortexM4Kernels.image dom 0x8000016#32 T sigInitPair :=
  Fn.check_sound fnInitPairM4 CortexM4Kernels.image T initPair_m4_ok

theorem initPair_m7_meets (T : TokEnv32) :
    Meets Profile.base CortexM7Kernels.image dom 0x8000016#32 T sigInitPair :=
  Fn.check_sound fnInitPairM7 CortexM7Kernels.image T initPair_m7_ok

private def emptyTokEnv : TokEnv32 := fun _ =>
  { inv := fun _ _ => True, local_ := fun _ _ _ _ h => h }

private def emptyFp : TokFp32 := fun _ => []

private theorem specPerm_le_loans (s : Armv7em.State) :
    ((Sig32.spec sigInitPair emptyTokEnv).perm (fun _ => 0, emptyFp) s).le loans := by
  have readEq : Shared.SigW.readRegions sigInitPair (fun _ => 0) emptyFp = loans.rd := rfl
  have writeEq : Shared.SigW.writeRegions sigInitPair (fun _ => 0) emptyFp = loans.wr := rfl
  constructor
  · intro x hx
    rcases hx with ⟨r, hr, hmem⟩
    change r ∈ Shared.SigW.readRegions sigInitPair (fun _ => 0) emptyFp ++
      (Shared.SigW.writeRegions sigInitPair (fun _ => 0) emptyFp ++ [Armv7em.Spec.stackRegion s 0]) at hr
    rw [readEq, writeEq, ← List.append_assoc, List.mem_append] at hr
    rcases hr with hr | hr
    · exact ⟨r, hr, hmem⟩
    · simp only [List.mem_singleton] at hr
      subst r
      simp [Armv7em.Spec.stackRegion, Shared.Region.mem] at hmem
  · intro x hx
    rcases hx with ⟨r, hr, hmem⟩
    change r ∈ Shared.SigW.writeRegions sigInitPair (fun _ => 0) emptyFp ++
      [Armv7em.Spec.stackRegion s 0] at hr
    rw [writeEq, List.mem_append] at hr
    rcases hr with hr | hr
    · exact ⟨r, hr, hmem⟩
    · simp only [List.mem_singleton] at hr
      subst r
      simp [Armv7em.Spec.stackRegion, Shared.Region.mem] at hmem

private theorem initPair_protected (c : Armv7em.Code) (hc : c.base = 0x8000000#32)
    (hlen : c.halfwords.size < 0x1000000) (s : Armv7em.State) :
    Protected c ((Sig32.spec sigInitPair emptyTokEnv).perm (fun _ => 0, emptyFp) s) := by
  intro a hwr ha
  have hle := (specPerm_le_loans s).2 a hwr
  rcases hle with ⟨r, hr, hmem⟩
  simp only [loans, List.mem_singleton] at hr; subst hr
  simp only [Armv7em.Code.mem, hc] at ha
  simp only [Shared.Region.mem, dst] at hmem
  have haLt := a.isLt
  simp [BitVec.toNat_sub] at ha hmem
  omega

/-- **Total equivalence of `init_pair` (Cortex-M4 vs Cortex-M7 linked ELFs)** under any parent
    permission `P` covering `loans = ⟨[⟨src, 8⟩], [⟨dst, 8⟩]⟩`.
    Both runs terminate safely under `P` and agree on `pc`, `halted = false`, `itState = 0#8`,
    `r0..r3`, `r12`, `lr`, all AAPCS32 callee-saved registers (`r4..r11, sp`), and every memory
    byte (`zone = 0`). -/
theorem initPair_equiv {P : Perm32} (le : loans.le P) (s : Armv7em.State)
    (he : Entry dom 0x8000016#32 s) :
    (∃ sL sR, Core.Run (Step Profile.base CortexM4Kernels.image P) (InD dom) s sL ∧
      Core.Run (Step Profile.base CortexM7Kernels.image P) (InD dom) s sR) ∧
    (∀ sL sR, Core.Run (Step Profile.base CortexM4Kernels.image P) (InD dom) s sL →
      Core.Run (Step Profile.base CortexM7Kernels.image P) (InD dom) s sR →
      (obsOf initPairCert).Eq s sL sR) := by
  have hpre : (Sig32.spec sigInitPair emptyTokEnv).pre (fun _ => 0, emptyFp) s := by
    change Sig32.Pre sigInitPair emptyTokEnv (fun _ => 0) emptyFp s
    refine ⟨?_, ?_, ?_, ?_, ?_, Nat.zero_le _⟩
    · simp [sigInitPair, Sig32.RegsHave]
    · simp [sigInitPair, Constr.holds, Constr.eval]
    · intro c hc
      change c ∈ [(constBorrow 0x20000000 8 .ro).cap,
        (constBorrow 0x20000008 8 .rw).cap] at hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      all_goals simp [constBorrow, capValid32, Constr.holds, Constr.eval, IExpr.eval, IExpr.lit]
    · intro i j hi hj ne excl x hxi hxj
      change i < 2 at hi
      change j < 2 at hj
      have iCases : i = 0 ∨ i = 1 := by omega
      have jCases : j = 0 ∨ j = 1 := by omega
      rcases iCases with rfl | rfl <;> rcases jCases with rfl | rfl
      · exact ne rfl
      · contradiction
      · change ∃ r : Region32, r ∈ [⟨dst, 8⟩] ∧ r.mem x at hxi
        change ∃ r : Region32, r ∈ [⟨src, 8⟩] ∧ r.mem x at hxj
        simp only [List.mem_singleton, exists_eq_left] at hxi hxj
        unfold Shared.Region.mem at hxi hxj
        change (x - 0x20000008#32).toNat < 8 at hxi
        change (x - 0x20000000#32).toNat < 8 at hxj
        bv_omega
      · exact ne rfl
    · simp [Armv7em.Spec.stackRegion, Shared.Region.mem, sigInitPair]
  have hprotL := initPair_protected CortexM4Kernels.image rfl (by decide) s
  have hprotR := initPair_protected CortexM7Kernels.image rfl (by decide) s
  have hpeL : ((Sig32.spec sigInitPair emptyTokEnv).perm (fun _ => 0, emptyFp) s).le P :=
    ⟨fun x hx => le.1 x ((specPerm_le_loans s).1 x hx),
     fun x hx => le.2 x ((specPerm_le_loans s).2 x hx)⟩
  have xL : Exec Profile.base CortexM4Kernels.image P dom
      ((Sig32.spec sigInitPair emptyTokEnv).Done (fun _ => 0, emptyFp) s) s :=
    Core.Reach.lift (initPair_m4_meets emptyTokEnv (fun _ => 0, emptyFp) s he hpre hprotL)
      (fun _ hd => hd) (fun _ _ step => Step.mono hpeL step)
      (fun _ _ _ ⟨_, step⟩ other => Step.restrict step other)
  have xR : Exec Profile.base CortexM7Kernels.image P dom
      ((Sig32.spec sigInitPair emptyTokEnv).Done (fun _ => 0, emptyFp) s) s :=
    Core.Reach.lift (initPair_m7_meets emptyTokEnv (fun _ => 0, emptyFp) s he hpre hprotR)
      (fun _ hd => hd) (fun _ _ step => Step.mono hpeL step)
      (fun _ _ _ ⟨_, step⟩ other => Step.restrict step other)
  have hsetPc : s.setPc 0x8000016#32 = s := by
    cases s with | mk regs pc fN fZ fC fV fQ it mem halted =>
      simp only [Armv7em.State.setPc]; congr; exact he.pc.symm
  have hrelPre : Armv7em.Rel.Pre Profile.base initPairCert s := by
    simp [Armv7em.Rel.Pre, Rel.Gen.Pre, initPairCert, Rel.Path.Holds, Rel.factsPath]
  have htot := Armv7em.Rel.equiv_of_exec initPair_partialEquiv s xL
    (by simpa [hsetPc] using xR) he.pc
    ⟨he.live, he.itClear, he.lrThumb, he.lrNotExc, he.retOutside, he.retOutside, Nat.zero_le _⟩
    hrelPre
  have hPtop : P.le Perm32.top := ⟨fun x _ => Perm32.top_readable x, fun x _ => Perm32.top_writable x⟩
  have runTop {c : Armv7em.Code} {u v : Armv7em.State}
      (run : Core.Run (Step Profile.base c P) (InD dom) u v) :
      Run Profile.base c dom u v := by
    induction run with
    | done hd => exact .done hd
    | step hd hs _ ih => exact .step hd (Step.mono hPtop hs) ih
  refine ⟨?_, ?_⟩
  · obtain ⟨sL, hrunL, _⟩ := Core.Exec.run_exists (fun _ _ step => step) xL
    obtain ⟨sR, hrunR, _⟩ := Core.Exec.run_exists (fun _ _ step => step) xR
    exact ⟨sL, sR, hrunL, hrunR⟩
  · intro sL sR hL hR
    have hLtop : Run Profile.base CortexM4Kernels.image dom s sL :=
      runTop hL
    have hRtop : Run Profile.base CortexM7Kernels.image dom (s.setPc 0x8000016#32) sR := by
      rw [hsetPc]; exact runTop hR
    exact htot.2.2.2 sL sR hLtop hRtop

/-! ## 2. Real ELF loop kernels (`sum_words` and `fill_words`, M4 vs M7) -/

private def keptCutRegs : List (NoCompiler.Reg × NoCompiler.Rel.Tm) :=
  Armv7em.Rel.keepRegs.map (fun r => (r, .var r.val)) ++ [(⟨14, by decide⟩, .var 14)]

/-- `sum_words`: M4 (0x800004c, 24B with loop-head alignment `nop`) vs M7 (0x800004c, 22B). -/
def sumDomM4 : Dom32 := [(0x800004c#32, 24)]
def sumDomM7 : Dom32 := [(0x800004c#32, 22)]

def sumWordsCert : NoCompiler.Rel.Cert where
  outs := [⟨0, by decide⟩]
  zone := 0
  cuts := [{
    pcL := 0x8000054#64
    pcR := 0x8000052#64
    vars := [32, 33, 34]
    regsL := [(⟨0, by decide⟩, .var 32), (⟨1, by decide⟩, .var 33), (⟨2, by decide⟩, .var 34)] ++ keptCutRegs
    regsR := [(⟨0, by decide⟩, .var 32), (⟨1, by decide⟩, .var 33), (⟨2, by decide⟩, .var 34)] ++ keptCutRegs
  }]

theorem sumWords_rel_ok :
    Armv7em.Rel.check Profile.base
      CortexM4Kernels.image sumDomM4 0x800004c#32
      CortexM7Kernels.image sumDomM7 0x800004c#32
      sumWordsCert = true := by
  decide +kernel

theorem sumWords_partialEquiv :
    Armv7em.Rel.PartialEquiv Profile.base
      CortexM4Kernels.image sumDomM4 0x800004c#32
      CortexM7Kernels.image sumDomM7 0x800004c#32
      (Armv7em.Rel.Pre Profile.base sumWordsCert) (obsOf sumWordsCert) :=
  Armv7em.Rel.check_sound sumWords_rel_ok

/-- Type-guided certificate for `sum_words`: carries unary cut facts checked against `sumM4` /
    `sumM7` via `Armv7em.Rel.uniOkWith`, then discharged into total equivalence by
    `Armv7em.Rel.equiv_of_sigU` with no `Rel.Gen.UniFromG` hypothesis. -/
def sumWordsCertU : NoCompiler.Rel.Cert where
  outs := [⟨0, by decide⟩]
  zone := 0
  cuts := [{
    pcL := 0x8000054#64
    pcR := 0x8000052#64
    vars := [32, 33, 34]
    regsL := [(⟨0, by decide⟩, .var 32), (⟨1, by decide⟩, .var 33), (⟨2, by decide⟩, .var 34)] ++ keptCutRegs
    regsR := [(⟨0, by decide⟩, .var 32), (⟨1, by decide⟩, .var 33), (⟨2, by decide⟩, .var 34)] ++ keptCutRegs
    uniL := [.br .beq (.rop .and (.hv false 2) (.lit 3)) (.lit 0)]
    uniR := [.br .beq (.rop .and (.hv true 2) (.lit 3)) (.lit 0)]
  }]

theorem sumWordsU_uni_ok :
    Armv7em.Rel.uniOkWith RelTests.Armv7emLoop.sumM4 RelTests.Armv7emLoop.sumM7 sumWordsCertU = true := by
  decide +kernel

theorem sumWordsU_rel_ok :
    Armv7em.Rel.checkU Profile.base
      CortexM4Kernels.image sumDomM4 0x800004c#32
      CortexM7Kernels.image sumDomM7 0x800004c#32
      sumWordsCertU = true := by
  decide +kernel

/-- End-to-end type-guided total equivalence of `sum_words` (M4 vs M7), discharging the cut's
    unary facts from the two checked leaf functions via `Armv7em.Rel.equiv_of_sigU`. -/
theorem sumWordsU_equiv (TL TR : TokEnv32) (s : Armv7em.State) (a b : Typed.Val × TokFp32)
    (heL : Entry sumDomM4 0x800004c#32 s)
    (hpL : (Sig32.spec RelTests.Armv7emLoop.sumM4.sig TL).pre a s)
    (hkL : Protected CortexM4Kernels.image ((Sig32.spec RelTests.Armv7emLoop.sumM4.sig TL).perm a s))
    (heR : Entry sumDomM7 0x800004c#32 (s.setPc 0x800004c#32))
    (hpR : (Sig32.spec RelTests.Armv7emLoop.sumM7.sig TR).pre b (s.setPc 0x800004c#32))
    (hkR : Protected CortexM7Kernels.image ((Sig32.spec RelTests.Armv7emLoop.sumM7.sig TR).perm b (s.setPc 0x800004c#32))) :
    (∃ sL sR, Armv7em.Rel.Run Profile.base CortexM4Kernels.image sumDomM4 s sL ∧
      Armv7em.Rel.Run Profile.base CortexM7Kernels.image sumDomM7 (s.setPc 0x800004c#32) sR) ∧
    (∀ sL, Armv7em.Rel.Run Profile.base CortexM4Kernels.image sumDomM4 s sL →
      (Sig32.spec RelTests.Armv7emLoop.sumM4.sig TL).Done a s sL) ∧
    (∀ sR, Armv7em.Rel.Run Profile.base CortexM7Kernels.image sumDomM7 (s.setPc 0x800004c#32) sR →
      (Sig32.spec RelTests.Armv7emLoop.sumM7.sig TR).Done b (s.setPc 0x800004c#32) sR) ∧
    (∀ sL sR, Armv7em.Rel.Run Profile.base CortexM4Kernels.image sumDomM4 s sL →
      Armv7em.Rel.Run Profile.base CortexM7Kernels.image sumDomM7 (s.setPc 0x800004c#32) sR →
      (obsOf sumWordsCertU).Eq s sL sR) :=
  Armv7em.Rel.equiv_of_sigU
    RelTests.Armv7emLoop.sum_m4 RelTests.Armv7emLoop.sum_m7 rfl rfl
    (Armv7em.Rel.checkU_sound sumWordsU_rel_ok) sumWordsU_uni_ok
    s a b heL hpL hkL heR hpR hkR (Nat.zero_le _)
    (by simp [Armv7em.Rel.Pre, NoCompiler.Rel.Gen.Pre, sumWordsCertU])

/-- Negative check: an unentailed unary fact at the loop cut (`r0 = 0`) is rejected by `uniOkWith`. -/
theorem reject_sumWordsU_bad_uni :
    Armv7em.Rel.uniOkWith RelTests.Armv7emLoop.sumM4 RelTests.Armv7emLoop.sumM7
      { sumWordsCertU with cuts := sumWordsCertU.cuts.map fun c =>
          { c with uniL := [.br .beq (.hv false 0) (.lit 0)] } } = false := by
  decide +kernel

/-- `fill_words`: M4 (0x8000064, 18B) vs M7 (0x8000062, 18B), exercising `cmp; it eq; bxeq lr`
    (conditional return inside an IT block) and pre-indexed `str r2, [r0, #4]!`. -/
def fillDomM4 : Dom32 := [(0x8000064#32, 18)]
def fillDomM7 : Dom32 := [(0x8000062#32, 18)]

def fillWordsCert : NoCompiler.Rel.Cert where
  outs := []
  zone := 0
  cuts := [{
    pcL := 0x800006c#64
    pcR := 0x800006a#64
    vars := [32, 33]
    regsL := [(⟨0, by decide⟩, .var 32), (⟨1, by decide⟩, .var 33), (⟨2, by decide⟩, .var 2)] ++ keptCutRegs
    regsR := [(⟨0, by decide⟩, .var 32), (⟨1, by decide⟩, .var 33), (⟨2, by decide⟩, .var 2)] ++ keptCutRegs
  }]

theorem fillWords_rel_ok :
    Armv7em.Rel.check Profile.base
      CortexM4Kernels.image fillDomM4 0x8000064#32
      CortexM7Kernels.image fillDomM7 0x8000062#32
      fillWordsCert = true := by
  decide +kernel

theorem fillWords_partialEquiv :
    Armv7em.Rel.PartialEquiv Profile.base
      CortexM4Kernels.image fillDomM4 0x8000064#32
      CortexM7Kernels.image fillDomM7 0x8000062#32
      (Armv7em.Rel.Pre Profile.base fillWordsCert) (obsOf fillWordsCert) :=
  Armv7em.Rel.check_sound fillWords_rel_ok

/-! ## 3. Rejected incorrect variants (negative tests) -/

private def patchHw (c : Armv7em.Code) (idx : Nat) (hw : Halfword) : Armv7em.Code :=
  { c with halfwords := c.halfwords.set! idx hw }

/-- Incorrect variant 1 (aliasing bug): M7 writes to `0x20000004` (`movw r1, #4` instead of `#8`),
    overlapping `buf_src + 4`. The interleaved second load reads the overwritten word, breaking
    equivalence with M4's `ldrd`/`strd`. Rejected by `Armv7em.Rel.check`. -/
def m7AliasingDst : Armv7em.Code := patchHw CortexM7Kernels.image 14 0x0104#16

theorem reject_aliasing_dst :
    Armv7em.Rel.check Profile.base
      CortexM4Kernels.image dom 0x8000016#32
      m7AliasingDst dom 0x8000016#32
      initPairCert = false := by
  decide +kernel

/-- Incorrect variant 2 (wrong stored word): M7 stores `r2` twice (`str r2, [r1, #4]` = `0x604a`
    instead of `str r0, [r1, #4]` = `0x6048`). Rejected by `Armv7em.Rel.check`. -/
def m7WrongStore : Armv7em.Code := patchHw CortexM7Kernels.image 22 0x604a#16

theorem reject_wrong_store :
    Armv7em.Rel.check Profile.base
      CortexM4Kernels.image dom 0x8000016#32
      m7WrongStore dom 0x8000016#32
      initPairCert = false := by
  decide +kernel

/-- Incorrect variant 3 (AAPCS32 callee-saved clobber): M7 loads into `r4` (`0x6804`) instead of
    `r2` (`0x6802`), clobbering a callee-saved register. Rejected by `Armv7em.Rel.check`. -/
def m7ClobberR4 : Armv7em.Code := patchHw CortexM7Kernels.image 19 0x6804#16

theorem reject_clobber_r4 :
    Armv7em.Rel.check Profile.base
      CortexM4Kernels.image dom 0x8000016#32
      m7ClobberR4 dom 0x8000016#32
      initPairCert = false := by
  decide +kernel

/-- Incorrect variant 4 (broken IT block / conditional return): replaces M7's final `str`
    before `bx lr` with `it eq` (`0xbf08`), turning `bx lr` into conditional `bxeq lr` whose
    false path falls out of `dom` without returning. Rejected by `Armv7em.Rel.check`. -/
def m7BadIT : Armv7em.Code := patchHw CortexM7Kernels.image 22 0xbf08#16

theorem reject_bad_it :
    Armv7em.Rel.check Profile.base
      CortexM4Kernels.image dom 0x8000016#32
      m7BadIT dom 0x8000016#32
      initPairCert = false := by
  decide +kernel

/-! ## 4. Axiom audit -/

#print axioms initPair_partialEquiv
#print axioms initPair_equiv
#print axioms sumWords_partialEquiv
#print axioms sumWordsU_equiv
#print axioms fillWords_partialEquiv

end RelTests.Armv7emEquiv
