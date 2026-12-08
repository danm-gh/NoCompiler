import RelTests.ReplaceTwo
import RelTests.ReplaceRV64Facts
import NoCompiler.Rel.Replacement.RV64.Untyped

/-!
Whole-program replacement with **untyped shared code** (M4 (c), the shape of person: a static
binary whose code outside the replaced region has no typed certificate):
`examples/rel/replace_two_{l,r}.s`, `main`'s typed certificate unused. The shared code (`main`) is
compared row by row; its `ret` is a dynamic jump with a declared target (`CtxCertU.jt`: the
caller's address `0x10000`, outside both programs). The region `f`, called from two sites, by
its typed and rel certificates. What `main`'s typed certificate gave before is now the
hypotheses of `wholeRefineU` on the original's reachable states: termination (H-total), `f`'s
precondition and `sp` alignment at its entry (H-entry), the `ret` landing on `0x10000` (H-jt).
Every check is a `decide +kernel` Bool check.
-/
namespace RelTests.ReplaceUntypedCtx
open NoCompiler NoCompiler.Rel NoCompiler.Rel.ReplaceCtxRV64 NoCompiler.Rel.ReplaceUntypedRV64
open RelTests.ReplaceTwo

abbrev cL : Code := F.codeL
abbrev cR : Code := F.codeR

def eF : Word := 0x1113c

/-- The caller's return address (outside both programs). -/
def back : Word := 0x10000

/-- `main`'s seven pcs; at `f`'s entry `ra` is 0x1112c or 0x11130; `main`'s `ret` (0x11138)
    goes back to `back`. -/
def C : CtxCertU where
  pcs := (List.range 7).map fun k => 0x11120 + BitVec.ofNat 64 (4 * k)
  agr := fun _ _ => true
  ra := fun _ => none
  ras := fun q => if q == eF then [0x1112c, 0x11130] else []
  entry := fun q => q == eF
  domL := [(0x11120, 28), (0x1113c, 8)]
  domR := [(0x11120, 28), (0x1113c, 8)]
  jt := fun q => if q == 0x11138 then [back] else []

def rs : List (Typed.Fn × Typed.Fn × Cert) := [(F.fnL, F.fnR, F.cert)]

theorem ctx_ok : ctxOkU C cL cR = true := by decide +kernel

theorem main_ok : mainOkU C cL cR rs [] [] 0x11120 = true := by decide +kernel

theorem tables : ∀ x ∈ rs, TableOk x.2.2.table := by
  intro x hx
  simp only [rs, List.mem_cons, List.not_mem_nil, or_false] at hx
  subst hx
  exact F.tab_ok

theorem entries : ∀ q, C.entry q = true → (∃ x ∈ rs, x.1.entry = q) ∨ q ∈ C.dyns := by
  intro q hq
  simp only [C, beq_iff_eq] at hq
  subst hq
  exact .inl ⟨_, List.mem_cons_self, rfl⟩

theorem det_R : Core.Det (stepOf cR) (inDom C.domR) :=
  RelTests.ReplaceRV64Facts.det_of (RelTests.ReplaceRV64Facts.noEcallB_sound (by decide +kernel))

/-- **Whole-program total refinement with untyped shared code**, under the hypotheses on the
    original's reachable states. -/
theorem replace_untyped (T : Typed.TokEnv) {s0 : State} (hs0 : s0.pc = 0x11120)
    (htot : Core.Exec (stepOf cL) (inDom C.domL) (fun _ => True) s0)
    (hentry : EntryHyp stepOf C cL rs T s0) (hjt : JtHyp stepOf C cL s0) :
    Core.TotalRefine (stepOf cL) (stepOf cR) (inDom C.domL) (inDom C.domR)
      (InvU C (ReachedK stepOf C cL s0)) s0 s0 :=
  wholeRefineUM machOf ctx_ok main_ok tables entries det_R T hs0 htot hentry hjt (dynHyp_nil rfl)

#print axioms replace_untyped

/-- The replaced code bytes (`f`'s 8 bytes), where the two in-place memories differ. -/
def codeZ (x : Word) : Prop := (⟨0x1113c, 8⟩ : Shared.Region 64).mem x

theorem no_fp : noFpB rs = true := by decide +kernel

/-- **In-place replacement with untyped shared code**: the two initial states differ in the
    replaced code bytes; the results agree outside them. The candidate's `f` reads no memory
    (`noFpB`, H-fp discharged); `main` makes no system call (H-sys discharged); H-miss remains a
    hypothesis (`main`'s `ld` from its frame). -/
theorem replace_inplace (T : Typed.TokEnv) {s0 r0 : State} (hs0 : s0.pc = 0x11120)
    (ag0 : ReplaceCongrRV64.AgZ codeZ s0 r0)
    (htot : Core.Exec (stepOf cL) (inDom C.domL) (fun _ => True) s0)
    (hentry : EntryHyp stepOf C cL rs T s0) (hjt : JtHyp stepOf C cL s0)
    (hmiss : MissHyp stepOf C cL codeZ s0) :
    Core.TotalRefine (stepOf cL) (stepOf cR) (inDom C.domL) (inDom C.domR)
      (InvZ C codeZ (ReachedK stepOf C cL s0)) s0 r0 :=
  wholeRefineZM machOf ctx_ok main_ok tables entries det_R T hs0 ag0 htot hentry hjt hmiss
    (fpHyp_of_noFp no_fp) (sysHyp_of_noEcall (by decide +kernel)) (dynHyp_nil rfl)

#print axioms replace_inplace

/-! `main`'s `ret` as a declared dynamic jump (`dyns`): not covered, a table entry, no target set;
where it lands is H-dyn. -/

/-- `main`'s first six pcs covered; its `ret` (0x11138) a dynamic jump. -/
def CD : CtxCertU where
  pcs := (List.range 6).map fun k => 0x11120 + BitVec.ofNat 64 (4 * k)
  agr := fun _ _ => true
  ra := fun _ => none
  ras := fun q => if q == eF then [0x1112c, 0x11130] else []
  entry := fun q => q == eF || q == 0x11138
  domL := [(0x11120, 28), (0x1113c, 8)]
  domR := [(0x11120, 28), (0x1113c, 8)]
  dyns := [0x11138]

theorem ctx_okD : ctxOkU CD cL cR = true := by decide +kernel

theorem main_okD : mainOkU CD cL cR rs [] [] 0x11120 = true := by decide +kernel

theorem entriesD : ∀ q, CD.entry q = true → (∃ x ∈ rs, x.1.entry = q) ∨ q ∈ CD.dyns := by
  intro q hq
  simp only [CD, Bool.or_eq_true, beq_iff_eq] at hq
  rcases hq with h | h <;> subst h
  · exact .inl ⟨_, List.mem_cons_self, rfl⟩
  · exact .inr List.mem_cons_self

theorem det_RD : Core.Det (stepOf cR) (inDom CD.domR) :=
  RelTests.ReplaceRV64Facts.det_of (RelTests.ReplaceRV64Facts.noEcallB_sound (by decide +kernel))

/-- **Whole-program total refinement with a dynamic jump taken one step at a time**: no target
    set declared; H-dyn says where it lands. -/
theorem replace_dyn (T : Typed.TokEnv) {s0 : State} (hs0 : s0.pc = 0x11120)
    (htot : Core.Exec (stepOf cL) (inDom CD.domL) (fun _ => True) s0)
    (hentry : EntryHyp stepOf CD cL rs T s0) (hdyn : DynHyp stepOf CD cL s0) :
    Core.TotalRefine (stepOf cL) (stepOf cR) (inDom CD.domL) (inDom CD.domR)
      (InvU CD (ReachedK stepOf CD cL s0)) s0 s0 :=
  wholeRefineUM machOf ctx_okD main_okD tables entriesD det_RD T hs0 htot hentry
    (fun _ _ _ _ _ _ h _ => absurd rfl h) hdyn

#print axioms replace_dyn

/-! Negatives -/

/-- A declared dynamic jump that is not a `jalr` (`addi sp, sp, 16` at 0x11134). -/
def CD1 : CtxCertU :=
  { CD with pcs := (List.range 5).map (fun k => 0x11120 + BitVec.ofNat 64 (4 * k)),
            dyns := [0x11134, 0x11138] }

example : mainOkU CD1 cL cR rs [] [] 0x11120 = false := by
  decide +kernel

/-- The dynamic jump also covered: a covered pc may not be a table entry. -/
def CD2 : CtxCertU := { CD with pcs := (List.range 7).map (fun k => 0x11120 + BitVec.ofNat 64 (4 * k)) }

example : mainOkU CD2 cL cR rs [] [] 0x11120 = false := by
  decide +kernel


/-- No target declared for `main`'s `ret`: a dynamic jump of the shared code is rejected. -/
example : ctxOkU { C with jt := fun _ => [] } cL cR = false := by
  decide +kernel

/-- A declared target inside the region (`f`'s `ret`, not a valid point): rejected. -/
example : ctxOkU { C with jt := fun q => if q == 0x11138 then [0x11140] else [] } cL cR = false := by
  decide +kernel

/-- One return address only at `f`'s entry: the second call site does not establish it. -/
example : ctxOkU { C with ras := fun q => if q == eF then [0x1112c] else [] } cL cR = false := by
  decide +kernel

/-- The start pc inside the region: not a valid point. -/
example : mainOkU C cL cR rs [] [] 0x11140 = false := by
  decide +kernel

/-! ## A call through `auipc ra` + `jalr ra` (the shape of person's calls to requant)

`main` with its two `jal ra, f` replaced by one call pair `auipc ra, 0; jalr ra, 20(ra)` (same
length, so `f` stays at `0x1113c` and its certificates are `ReplaceTwo`'s). The `jalr` is a dynamic
jump of the shared code; its target set `[0x1113c]` is discharged statically (`jtKnownB`): the row
knows `ra = 0x11128` (written by the `auipc`), so the target is computed. `main`'s `ret` is a
`dyns` jump (H-dyn). -/

/-- `auipc ra, 0` at 0x11128; `jalr ra, 20(ra)` at 0x1112c. -/
def cLk : Code := ⟨0x11120#64, #[0xff010113#32, 0x00113423#32, 0x00000097#32, 0x014080e7#32,
  0x00813083#32, 0x01010113#32, 0x00008067#32, 0x00151513#32, 0x00008067#32]⟩
def cRk : Code := ⟨0x11120#64, #[0xff010113#32, 0x00113423#32, 0x00000097#32, 0x014080e7#32,
  0x00813083#32, 0x01010113#32, 0x00008067#32, 0x00a50533#32, 0x00008067#32]⟩

/-- `ra` known at the `jalr`; its target `f`'s entry; one return address at `f`'s entry. -/
def CK : CtxCertU where
  pcs := (List.range 6).map fun k => 0x11120 + BitVec.ofNat 64 (4 * k)
  agr := fun _ _ => true
  ra := fun q => if q == 0x1112c then some 0x11128 else none
  ras := fun q => if q == eF then [0x11130] else []
  entry := fun q => q == eF || q == 0x11138
  domL := [(0x11120, 28), (0x1113c, 8)]
  domR := [(0x11120, 28), (0x1113c, 8)]
  jt := fun q => if q == 0x1112c then [eF] else []
  dyns := [0x11138]

theorem ctx_okK : ctxOkU CK cLk cRk = true := by decide +kernel

theorem main_okK : mainOkU CK cLk cRk rs [] [] 0x11120 = true := by decide +kernel

theorem jt_known : jtKnownB CK cLk = true := by decide +kernel

theorem entriesK : ∀ q, CK.entry q = true → (∃ x ∈ rs, x.1.entry = q) ∨ q ∈ CK.dyns := by
  intro q hq
  simp only [CK, Bool.or_eq_true, beq_iff_eq] at hq
  rcases hq with h | h <;> subst h
  · exact .inl ⟨_, List.mem_cons_self, rfl⟩
  · exact .inr List.mem_cons_self

theorem det_RK : Core.Det (stepOf cRk) (inDom CK.domR) :=
  RelTests.ReplaceRV64Facts.det_of (RelTests.ReplaceRV64Facts.noEcallB_sound (by decide +kernel))

/-- **Whole-program total refinement with a call through a register, H-jt discharged**: the
    remaining hypotheses are H-total, H-entry and H-dyn (`main`'s `ret`). -/
theorem replace_known_call (T : Typed.TokEnv) {s0 : State} (hs0 : s0.pc = 0x11120)
    (htot : Core.Exec (stepOf cLk) (inDom CK.domL) (fun _ => True) s0)
    (hentry : EntryHyp stepOf CK cLk rs T s0) (hdyn : DynHyp stepOf CK cLk s0) :
    Core.TotalRefine (stepOf cLk) (stepOf cRk) (inDom CK.domL) (inDom CK.domR)
      (InvU CK (ReachedK stepOf CK cLk s0)) s0 s0 :=
  wholeRefineUM machOf ctx_okK main_okK tables entriesK det_RK T hs0 htot hentry
    (jtHyp_of_known machOf jt_known) hdyn

#print axioms replace_known_call

/-- A wrong known value of `ra` at the `jalr`: the `auipc` row does not establish it. -/
example : ctxOkU { CK with ra := fun q => if q == 0x1112c then some 0x11124 else none } cLk cRk =
    false := by
  decide +kernel

/-- A target set that is not the computed target: `jtKnownB` rejects it (and so does the row). -/
example : jtKnownB { CK with jt := fun q => if q == 0x1112c then [eF, 0x11120] else [] } cLk =
    false := by
  decide +kernel

/-- No known `ra` at the `jalr`: the target cannot be computed. -/
example : jtKnownB { CK with ra := fun _ => none } cLk = false := by
  decide +kernel

/-! ## H-miss discharged: a load with a known base (PC-relative, after `auipc`)

`main`: `addi sp, sp, -16; sd ra, 8(sp); jal ra, f; auipc a5, 0; ld a4, 4(a5); addi sp, sp, 16;
ret` (same length, `f` at `0x1113c` with `ReplaceTwo`'s certificates). The row at the `ld` knows
`a5 = 0x1112c` (`CtxCert.kvx`, shown by the `auipc` row), so the load reads `[0x11130, 0x11138)`,
outside the replaced bytes `[0x1113c, 0x11144)`: H-miss by `missHyp_of_all`. -/

def cLm : Code := ⟨0x11120#64, #[0xff010113#32, 0x00113423#32, 0x014000ef#32, 0x00000797#32,
  0x0047b703#32, 0x01010113#32, 0x00008067#32, 0x00151513#32, 0x00008067#32]⟩
def cRm : Code := ⟨0x11120#64, #[0xff010113#32, 0x00113423#32, 0x014000ef#32, 0x00000797#32,
  0x0047b703#32, 0x01010113#32, 0x00008067#32, 0x00a50533#32, 0x00008067#32]⟩

/-- The replaced code bytes `[0x1113c, 0x11144)`. -/
def zbF (x : Word) : Bool := decide (0x1113c ≤ x.toNat ∧ x.toNat < 0x11144)

def CM : CtxCertU where
  pcs := (List.range 6).map fun k => 0x11120 + BitVec.ofNat 64 (4 * k)
  agr := fun _ _ => true
  ra := fun q => if q == eF then some 0x1112c else none
  kvx := fun q => if q == 0x11130 then [(15, 0x1112c)] else []
  entry := fun q => q == eF || q == 0x11138
  domL := [(0x11120, 28), (0x1113c, 8)]
  domR := [(0x11120, 28), (0x1113c, 8)]
  dyns := [0x11138]

theorem ctx_okM : ctxOkU CM cLm cRm = true := by decide +kernel

theorem main_okM : mainOkU CM cLm cRm rs [] [] 0x11120 = true := by decide +kernel

theorem miss_okM : CM.pcs.all (loadMissB zbF CM cLm) = true := by decide +kernel

theorem entriesM : ∀ q, CM.entry q = true → (∃ x ∈ rs, x.1.entry = q) ∨ q ∈ CM.dyns := by
  intro q hq
  simp only [CM, Bool.or_eq_true, beq_iff_eq] at hq
  rcases hq with h | h <;> subst h
  · exact .inl ⟨_, List.mem_cons_self, rfl⟩
  · exact .inr List.mem_cons_self

theorem det_RM : Core.Det (stepOf cRm) (inDom CM.domR) :=
  RelTests.ReplaceRV64Facts.det_of (RelTests.ReplaceRV64Facts.noEcallB_sound (by decide +kernel))

/-- **In-place replacement with H-miss, H-jt, H-fp and H-sys discharged**: the remaining
    hypotheses are H-total, H-entry and H-dyn (`main`'s `ret`). -/
theorem replace_known_load (T : Typed.TokEnv) {s0 r0 : State} (hs0 : s0.pc = 0x11120)
    (ag0 : ReplaceCongrRV64.AgZ (fun x => zbF x = true) s0 r0)
    (htot : Core.Exec (stepOf cLm) (inDom CM.domL) (fun _ => True) s0)
    (hentry : EntryHyp stepOf CM cLm rs T s0) (hdyn : DynHyp stepOf CM cLm s0) :
    Core.TotalRefine (stepOf cLm) (stepOf cRm) (inDom CM.domL) (inDom CM.domR)
      (InvZ CM (fun x => zbF x = true) (ReachedK stepOf CM cLm s0)) s0 r0 :=
  wholeRefineZM machOf ctx_okM main_okM tables entriesM det_RM T hs0 ag0 htot hentry
    (fun _ _ _ _ _ _ h _ => absurd rfl h) (missHyp_of_all miss_okM) (fpHyp_of_noFp no_fp)
    (sysHyp_of_noEcall (by decide +kernel)) hdyn

#print axioms replace_known_load

/-- `ld a4, 12(a5)`: reads `[0x11138, 0x11140)`, which meets the replaced bytes. -/
def cLm12 : Code := ⟨0x11120#64, #[0xff010113#32, 0x00113423#32, 0x014000ef#32, 0x00000797#32,
  0x00c7b703#32, 0x01010113#32, 0x00008067#32, 0x00151513#32, 0x00008067#32]⟩

example : CM.pcs.all (loadMissB zbF CM cLm12) = false := by decide +kernel

/-- No known base at the load: not discharged. -/
def CM0 : CtxCertU := { CM with kvx := fun _ => [] }

example : CM0.pcs.all (loadMissB zbF CM0 cLm) = false := by decide +kernel

/-- A wrong known base: the `auipc` row does not establish it. -/
def CMw : CtxCertU := { CM with kvx := fun q => if q == 0x11130 then [(15, 0x11128)] else [] }

example : ctxOkU CMw cLm cRm = false := by decide +kernel

/-- A known value at `f`'s return site (a landing point, where nothing may be claimed). -/
def CMr : CtxCertU := { CM with kvx := fun q => if q == 0x1112c then [(15, 0)] else [] }

example : mainOkU CMr cLm cRm rs [] [] 0x11120 = false := by decide +kernel

end RelTests.ReplaceUntypedCtx
