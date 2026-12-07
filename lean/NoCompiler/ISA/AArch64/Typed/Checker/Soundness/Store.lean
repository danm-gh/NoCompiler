import NoCompiler.ISA.AArch64.Typed.Checker.Soundness.Val

/-!
Lemma 2 for stores: the bytes lie in a held writable capability, the permission allows writing
them, and the invariant still holds after the write. Upstream's `write8` changes no permission
and only clears `lazyFree`, so every byte readable or writable before still is (`MemMono`);
with no capability whose validity reads the memory (`fieldless`), they all stay valid.
-/
namespace NoCompiler.A64
open NoCompiler.Typed Arm64

theorem memMono_write8 (m : Memory) (b : Word) (v : BitVec 8) : MemMono m (m.write8 b v) := by
  refine ⟨fun a => ?_, fun a ha => ?_⟩
  · unfold Memory.perm Memory.write8
    by_cases hab : a = b
    · subst hab
      simp only [↓reduceIte, Memory.rawPerm]
      cases hc : m.cells a with
      | none => rfl
      | some p =>
        obtain ⟨po, x⟩ := p
        cases po <;> simp [Perm.rwx]
    · simp [hab]
  · unfold Memory.isLazyFree Memory.write8 at *
    by_cases hab : a = b
    · subst hab
      simp only [↓reduceIte, Memory.rawPerm] at ha
      cases hc : m.cells a with
      | none => simp [hc] at ha
      | some p =>
        obtain ⟨po, x⟩ := p
        cases po <;> simp [hc] at ha
    · simpa [hab] using ha

theorem memMono_writeSized (m : Memory) (sz : MemWidth) (a v : Word) :
    MemMono m (m.writeSized sz a v) := by
  cases sz <;> simp only [Memory.writeSized, Memory.write16, Memory.write32, Memory.write64]
  · exact memMono_write8 _ _ _
  all_goals
    repeat (first
      | exact memMono_write8 _ _ _
      | refine MemMono.trans ?_ (memMono_write8 _ _ _))
    try exact MemMono.refl _

theorem MemMono.canRead1 {m m' : Memory} (h : MemMono m m') {a : Word}
    (hr : m.canRead a 1 = true) : m'.canRead a 1 = true := by
  simp only [Memory.canRead, Memory.allPerm, Memory.allNoLazyFree, Bool.and_true,
    Bool.and_eq_true, Bool.not_eq_true'] at hr ⊢
  refine ⟨by rw [h.1 a]; exact hr.1, ?_⟩
  cases hl : m'.isLazyFree a
  · rfl
  · have := h.2 a hl; rw [this] at hr; exact absurd hr.2 (by simp)

theorem MemMono.canWrite1 {m m' : Memory} (h : MemMono m m') {a : Word}
    (hw : m.canWrite a 1 = true) : m'.canWrite a 1 = true := by
  simp only [Memory.canWrite, Memory.allPerm, Bool.and_true] at hw ⊢
  rw [h.1 a]; exact hw

/-- A capability that reads no memory is valid in any memory it is valid in one. -/
theorem valid_of_fieldless {T : TokEnv} {ι : Val} {F : TokFp} {m m' : Word → Byte} {c : Cap}
    (hc : match c.kind with | .bytes b => b.fields.isEmpty = true | .token _ => False)
    (h : c.valid T ι F m) : c.valid T ι F m' := by
  obtain ⟨g, kind⟩ := c
  cases kind with
  | token t => exact hc.elim
  | bytes b =>
    simp only at hc
    have hb : b.fields = [] := List.isEmpty_iff.1 hc
    unfold Cap.valid at *
    intro hg
    obtain ⟨h1, h2, h3, -, h5⟩ := h hg
    exact ⟨h1, h2, h3, by simp [hb], h5⟩

theorem MemOk.store {f : Fn} {E : Env} {m m' : Memory} (h : MemOk f E m) (hf : f.fieldless = true)
    (hm : MemMono m m') (hfr : ∀ x, ¬ E.P0.writable x → m'.read8 x = m.read8 x) : MemOk f E m' := by
  refine ⟨fun a ha => hm.canRead1 (h.rd a ha), fun a ha => hm.canWrite1 (h.wr a ha),
    fun c hc => valid_of_fieldless ?_ (h.caps c hc), h.mono.trans hm,
    fun x hx => (hfr x hx).trans (h.frame x hx)⟩
  unfold Fn.fieldless at hf
  have := List.all_eq_true.1 hf c hc
  split at this
  · rename_i b hk; rw [hk]; exact this
  · cases this

/-- An accepted store address into a held writable capability is the access's number, with
    room for the `n` bytes below `2^64`. -/
theorem capForW_bounds {f : Fn} {E : Env} {P : Perm} {S : Ty} {s : Arm64.State} {ι : Val}
    (C : RuleCtx f E P s ι) (h : Holds f E S s ι) {e : IExpr} {n : Nat} {w : Word}
    (hn : 0 < n) (hw : HasInt ι w e) (hc : f.capForW S e n = true) :
    (w.toNat : Int) = e.eval ι ∧ (w.toNat : Int) + n ≤ 2 ^ 64 := by
  unfold Fn.capForW at hc
  obtain ⟨c, hcm, hc⟩ := List.any_eq_true.1 hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨-, hc⟩ := hc
  split at hc
  · rename_i b hk
    obtain ⟨⟨hg, hlo⟩, hhi⟩ := Generic.Typed.byteAccessCheck_spec.mp hc
    have hg' := h.ent C.sigOk C.caps hg
    have hlo' := h.ent C.sigOk C.caps hlo
    have hhi' := h.ent C.sigOk C.caps hhi
    obtain ⟨Fo, ho⟩ := h.own
    have hb : 0 ≤ b.base.eval ι ∧ 0 ≤ b.len.eval ι ∧ b.base.eval ι + b.len.eval ι ≤ 2 ^ 64 := by
      rcases List.mem_append.1 hcm with hcm | hcm
      · have hv := h.caps C.sigOk C.caps c hcm
        simp only [Cap.valid, hk] at hv
        obtain ⟨h0, hl0, hend, -⟩ := hv hg'
        exact ⟨h0, hl0, hend⟩
      · have hv := ho.valid c hcm
        simp only [Cap.valid, hk] at hv
        obtain ⟨h0, hl0, hend, -⟩ := hv hg'
        exact ⟨h0, hl0, hend⟩
    obtain ⟨h0, hl0, hend⟩ := hb
    simp only [Constr.holds, Constr.eval, decide_eq_true_eq, IExpr.eval_add, IExpr.eval_lit] at hlo' hhi'
    have he : (w.toNat : Int) = e.eval ι := hw.toNat_eq (by omega) (by omega)
    exact ⟨he, by omega⟩
  · cases hc

/-- 3c (M6): a store the static capabilities' fields keep (`Fn.storeKeeps`) keeps the memory
    invariant; the fields are the shared rule's (`Generic.Typed.fieldsStoreOk_valid`). -/
theorem MemOk.storeKeeps {f : Fn} {E : Env} {S : Ty} {s : Arm64.State} {ι : Val}
    (hs : f.sigOk = true) (hE : E.CapsOk f) (h : Holds f E S s ι)
    {sz : MemWidth} {a v : Word} {e : IExpr} {val : Option IExpr}
    (hk : f.storeKeeps S e sz.bytes val = true)
    (ha : (a.toNat : Int) = e.eval ι) (hAn : (a.toNat : Int) + sz.bytes ≤ 2 ^ 64)
    (hV : ∀ x, val = some x → HasInt ι v x)
    (hfr : ∀ x, ¬ E.P0.writable x → (s.mem.writeSized sz a v).read8 x = s.mem.read8 x) :
    MemOk f E (s.mem.writeSized sz a v) := by
  have hm := memMono_writeSized s.mem sz a v
  refine ⟨fun x hx => hm.canRead1 (h.mem.rd x hx), fun x hx => hm.canWrite1 (h.mem.wr x hx),
    fun c hc => ?_, h.mem.mono.trans hm, fun x hx => (hfr x hx).trans (h.mem.frame x hx)⟩
  have hcv : ∀ y ∈ capVars c.cap, ι y = E.ι0 y := fun y hy =>
    h.prot y (param_protected (capVars_params hs c hc y hy))
  have hv := h.caps hs hE c hc
  have hk' := List.all_eq_true.1 hk c hc
  split at hk'
  · rename_i b hkind
    have hnew : Shared.CapW.valid 8 E.T ι E.F
        (Shared.writeLE (A64.mem s) a v.toNat sz.bytes) c.cap :=
      Generic.Typed.fieldsStoreOk_valid (w := 64) (k := 8) (by decide) (by decide)
        (fun p hp => h.ent hs hE hp) hkind ha hAn hV hk' hv
    have hview : (fun x => (s.mem.writeSized sz a v).read8 x) =
        Shared.writeLE (A64.mem s) a v.toNat sz.bytes :=
      Rel.view_writeSized s.mem sz a v
    rw [← hview] at hnew
    exact ((cap_congr hcv).2 _).1 hnew
  · cases hk'

/-- A store's bytes are writable: the others read as before. -/
theorem frame_writeSized {P : Perm} (m : Memory) (sz : MemWidth) (ea v : Word)
    (hw : ∀ j < sz.bytes, P.writable (ea + BitVec.ofNat 64 j)) :
    ∀ x, ¬ P.writable x → (m.writeSized sz ea v).read8 x = m.read8 x := by
  intro x hx
  exact read8_writeSized _ _ _ _ _ (fun j hj e => hx (e ▸ hw j hj))

/-! ### The capability a store uses -/

theorem capForW_sound {f : Fn} {E : Env} {P : Perm} {S : Ty} {s : Arm64.State} {ι : Val}
    (C : RuleCtx f E P s ι) (h : Holds f E S s ι) {e : IExpr} {n : Nat} {w : Word}
    (hn : 0 < n) (hw : HasInt ι w e) (hc : f.capForW S e n = true) :
    P.canWrite w n ∧ s.mem.canWrite w n = true ∧
      ∀ i < n, ¬ (Spec.stackRegion E.s0 f.sig.stack).mem (w + BitVec.ofNat 64 i) := by
  unfold Fn.capForW at hc
  obtain ⟨c, hcm, hc⟩ := List.any_eq_true.1 hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨hex, hc⟩ := hc
  split at hc
  · rename_i b hk
    obtain ⟨⟨hg, hlo⟩, hhi⟩ := Generic.Typed.byteAccessCheck_spec.mp hc
    obtain ⟨-, hbyte, hst, -⟩ := held_range C h hcm hk hn hw hg hlo hhi
    exact ⟨hbyte hex, canWrite_of_bytes _ n w (fun i hi => C.mappedW _ (hbyte hex i hi)), hst⟩
  · cases hc

/-- Where the bytes of a store the rule accepts lie: in a held static exclusive capability, or in
    an own byte range. -/
theorem capForW_caps {f : Fn} {E : Env} {P : Perm} {S : Ty} {s : Arm64.State} {ι : Val}
    (C : RuleCtx f E P s ι) (h : Holds f E S s ι) {e : IExpr} {n : Nat} {w : Word}
    (hn : 0 < n) (hw : HasInt ι w e) (hc : f.capForW S e n = true) :
    ∀ i < n, (∃ d ∈ f.caps, d.cap.exclusive = true ∧ d.cap.fp E.ι0 E.F (w + BitVec.ofNat 64 i)) ∨
      (∃ d ∈ S.own, (∃ b, d.cap.kind = .bytes b) ∧ d.cap.fp ι E.F (w + BitVec.ofNat 64 i)) := by
  unfold Fn.capForW at hc
  obtain ⟨c, hcm, hc⟩ := List.any_eq_true.1 hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨hex, hc⟩ := hc
  split at hc
  · rename_i b hk
    obtain ⟨⟨hg, hlo⟩, hhi⟩ := Generic.Typed.byteAccessCheck_spec.mp hc
    obtain ⟨-, -, -, hloc⟩ := held_range C h hcm hk hn hw hg hlo hhi
    intro i hi
    rcases hloc i hi with ⟨hcm, hx⟩ | ⟨hcm, hx⟩
    · exact .inl ⟨c, hcm, hex, hx⟩
    · exact .inr ⟨c, hcm, ⟨b, hk⟩, hx⟩
  · cases hc

/-- A store whose bytes lie in static exclusive capabilities, own byte ranges or the stack keeps
    the own capabilities (the tokens among them are apart from all three). -/
theorem Holds.ownStore {f : Fn} {E : Env} {S : Ty} {s : Arm64.State} {ι : Val}
    (h : Holds f E S s ι) {m' : Memory} {w : Word} {n : Nat}
    (hin : ∀ i < n, ((∃ d ∈ f.caps, d.cap.exclusive = true ∧ d.cap.fp E.ι0 E.F (w + BitVec.ofNat 64 i)) ∨
      (∃ d ∈ S.own, (∃ b, d.cap.kind = .bytes b) ∧ d.cap.fp ι E.F (w + BitVec.ofNat 64 i))) ∨
      (Spec.stackRegion E.s0 f.sig.stack).mem (w + BitVec.ofNat 64 i))
    (hk : ∀ x, (∀ j < n, x ≠ w + BitVec.ofNat 64 j) → m'.read8 x = s.mem.read8 x) :
    ∃ F, OwnOk f E S.own m' ι F := by
  obtain ⟨F, ho⟩ := h.own
  refine ⟨F, ho.store fun x ⟨c, hc, ⟨t, ht⟩, hx⟩ => hk x fun j hj e => ?_⟩
  subst e
  rcases hin j hj with (⟨d, hd, hex, hy⟩ | ⟨d, hd, ⟨b, hb⟩, hy⟩) | hst
  · exact ho.apart c hc d hd (.inr hex) _ hx hy
  · have hne : c.id ≠ d.id := fun e => by
      have := nodup_map_inj ho.ids.1 hc hd e
      subst this; rw [ht] at hb; cases hb
    have hy' : d.cap.fp ι F (w + BitVec.ofNat 64 j) := by
      obtain ⟨r, hr, hm⟩ := hy
      exact ⟨r, by simpa [Cap.regions, hb] using hr, hm⟩
    exact ho.sep c hc d hd hne (ho.excl c hc) _ hx hy'
  · exact ho.stack c hc _ hx hst

/-! ### The step -/

theorem exec_str_eq {sz : MemWidth} {rt : Arm64.Reg} {addr : AddrMode} {s : Arm64.State}
    (hb : checkAddrSPAligned s addr = true)
    (hw : s.mem.canWrite (evalAddrMode s addr).1 sz.bytes = true) :
    exec (.str sz rt addr) s =
      (wbState (s.setMem (s.mem.writeSized sz (evalAddrMode s addr).1 (s.readReg64 rt)))
        (evalAddrMode s addr).2).advancePC := by
  simp only [A64.exec, execInstWithSvc, execStr, hb, hw, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  cases h : (evalAddrMode s addr).2 <;> simp [h, wbState]

theorem evalAddrMode_setMem (s : Arm64.State) (m : Memory) (addr : AddrMode) :
    evalAddrMode (s.setMem m) addr = evalAddrMode s addr := by
  cases addr <;> rfl

theorem wbTy_slots (S : Ty) (base : Arm64.Reg) (wb : Option IExpr) (sl sl4 : List (Int × IExpr)) :
    { Fn.wbTy S base wb with slots := sl, slots4 := sl4 } =
      Fn.wbTy { S with slots := sl, slots4 := sl4 } base wb := by
  cases wb with
  | none => rfl
  | some e =>
    simp only [Fn.wbTy]
    cases base with
    | xzr => rfl
    | sp => rfl
    | gpr i =>
      simp only [A64.write]
      cases gpr? (.gpr i) <;> rfl

/-- The memory changed and the slots replaced, each slot holding in the new memory. -/
theorem Holds.setMemSlots {f : Fn} {E : Env} {S : Ty} {s : Arm64.State} {ι : Val}
    (h : Holds f E S s ι) {m : Memory} (hm : MemOk f E m) {sl sl4 : List (Int × IExpr)}
    (hsl : ∀ p ∈ sl, -(f.sig.stack : Int) ≤ p.1 ∧ p.1 + 8 ≤ 0 ∧
      HasInt ι (m.read64 (reg E.s0 Reg.sp + BitVec.ofInt 64 p.1)) p.2)
    (hsl4 : ∀ p ∈ sl4, -(f.sig.stack : Int) ≤ p.1 ∧ p.1 + 4 ≤ 0 ∧
      ((m.read32 (reg E.s0 Reg.sp + BitVec.ofInt 64 p.1)).toNat : Int) % 2 ^ 32 =
        p.2.eval ι % 2 ^ 32) (hown : ∃ F, OwnOk f E S.own m ι F) :
    Holds f E { S with slots := sl, slots4 := sl4 } (s.setMem m) ι :=
  ⟨fun p hp => h.regs p hp, h.facts, h.flags.of_pstate rfl, h.prot, hm, h.vregs, hsl, hsl4, h.run, hown⟩

/-- The `i`-th byte of a 4-byte slot is in the stack, below 2^64. -/
theorem slot4_byte {f : Fn} {E : Env} {P : Perm} {s : Arm64.State} {ι : Val}
    (C : RuleCtx f E P s ι) {c : Int} (h1 : -(f.sig.stack : Int) ≤ c) (h2 : c + 4 ≤ 0) :
    (reg E.s0 Reg.sp + BitVec.ofInt 64 c).toNat + 4 ≤ (reg E.s0 Reg.sp).toNat ∧
      ((reg E.s0 Reg.sp + BitVec.ofInt 64 c).toNat : Int) = (reg E.s0 Reg.sp).toNat + c ∧
      ∀ i < 4, (Spec.stackRegion E.s0 f.sig.stack).mem (reg E.s0 Reg.sp + BitVec.ofInt 64 c +
        BitVec.ofNat 64 i) := by
  have hb := C.spBound
  have hsp := (reg E.s0 Reg.sp).isLt
  have ht : ((reg E.s0 Reg.sp + BitVec.ofInt 64 c).toNat : Int) = (reg E.s0 Reg.sp).toNat + c := by
    rw [BitVec.toNat_add, BitVec.toNat_ofInt]; omega
  refine ⟨by omega, ht, fun i hi => ?_⟩
  simp only [Shared.Region.mem, Spec.stackRegion]
  rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have hst : f.sig.stack < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega), Nat.mod_eq_of_lt hst]
  omega

/-- The `i`-th byte of a slot is in the stack, below 2^64. -/
theorem slot_byte {f : Fn} {E : Env} {P : Perm} {s : Arm64.State} {ι : Val}
    (C : RuleCtx f E P s ι) {c : Int} (h1 : -(f.sig.stack : Int) ≤ c) (h2 : c + 8 ≤ 0) :
    (reg E.s0 Reg.sp + BitVec.ofInt 64 c).toNat + 8 ≤ (reg E.s0 Reg.sp).toNat ∧
      ((reg E.s0 Reg.sp + BitVec.ofInt 64 c).toNat : Int) = (reg E.s0 Reg.sp).toNat + c ∧
      ∀ i < 8, (Spec.stackRegion E.s0 f.sig.stack).mem (reg E.s0 Reg.sp + BitVec.ofInt 64 c +
        BitVec.ofNat 64 i) := by
  have hb := C.spBound
  have hsp := (reg E.s0 Reg.sp).isLt
  have ht : ((reg E.s0 Reg.sp + BitVec.ofInt 64 c).toNat : Int) = (reg E.s0 Reg.sp).toNat + c := by
    rw [BitVec.toNat_add, BitVec.toNat_ofInt]; omega
  refine ⟨by omega, ht, fun i hi => ?_⟩
  simp only [Shared.Region.mem, Spec.stackRegion]
  rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have hst : f.sig.stack < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega), Nat.mod_eq_of_lt hst]
  omega

theorem strSuccs_sound {f : Fn} {E : Env} {P : Perm} {S : Ty} {s : Arm64.State} {ι : Val} {k : Nat}
    (C : RuleCtx f E P s ι) (h : Holds f E S s ι) (hpc : s.pc = f.pcOf k) {sz : MemWidth}
    {rt : Arm64.Reg} {addr : AddrMode} {outs : List (Nat × Ty)}
    (hs : f.strSuccs k S (.str sz rt addr) = some (some outs)) :
    InstrOk P (.str sz rt addr) s ∧ (exec (.str sz rt addr) s).status = .Running ∧
      Lands f E (exec (.str sz rt addr) s) ι outs := by
  simp only [Fn.strSuccs, Option.some.injEq] at hs
  cases ha : ldrAddr S (f.freshAt S) addr <;> simp only [ha] at hs
  · cases hs
  rename_i t
  obtain ⟨base, e, wb, ds⟩ := t
  simp only at hs
  split at hs
  rotate_left
  · cases hs
  rename_i hc
  simp only [Option.some.injEq] at hs
  subst hs
  simp only [Bool.and_eq_true, Bool.or_eq_true] at hc
  obtain ⟨⟨⟨⟨hcap, hf⟩, hok⟩, -⟩, hcheck⟩ := hc
  have h0 := C.fresh h (idxVal s addr)
  have C0 := C.congr (setVal_low (S := S) ι (idxVal s addr))
  have hy : setVal ι (f.freshAt S) (idxVal s addr) (f.freshAt S) = idxVal s addr := by simp [setVal]
  obtain ⟨hds, hq, hbase, hea, -⟩ := ldrAddr_sound h0 hy ha
  have h1 := h0.addFacts hds
  have hn : 0 < sz.bytes := by cases sz <;> decide
  have hacc : P.canWrite (ea s addr) sz.bytes ∧ s.mem.canWrite (ea s addr) sz.bytes = true := by
    rcases hcap with hcap | hcap
    · obtain ⟨a, b, -⟩ := capForW_sound C0 h1 hn hea hcap; exact ⟨a, b⟩
    · obtain ⟨-, -, a, b⟩ := stack_access C0 h1 hn hea hcap; exact ⟨a, b⟩
  obtain ⟨hP, hM⟩ := hacc
  have hsp := spOk_aligned C0.sigOk C0.caps h1 hq hbase hok
  have hc' : Lower.checkAccess (.str sz rt addr) s.pc true (Lower.accessSize sz) addr = true := by
    rw [hpc]
    exact hcheck
  obtain ⟨hallow, hrun⟩ := Lower.checkAccess_sound h.run P hc' hsp hM
    (Nat.mod_one _) hP
  refine ⟨hallow, hrun, ?_⟩
  rw [exec_str_eq hsp hM]
  have hpc' : (wbState (s.setMem (s.mem.writeSized sz (evalAddrMode s addr).1 (s.readReg64 rt)))
      (evalAddrMode s addr).2).advancePC.pc = s.pc + 4#64 := by
    simp only [State.advancePC]; rw [wbState_pc]; rfl
  refine lands_next hpc hpc' ?_ (setVal_low (S := S) ι (idxVal s addr))
  apply Holds.advancePC
  have hmono := memMono_writeSized s.mem sz (evalAddrMode s addr).1 (s.readReg64 rt)
  have hbnd : ((ea s addr).toNat : Int) = e.eval (setVal ι (f.freshAt S) (idxVal s addr)) ∧
      ((ea s addr).toNat : Int) + sz.bytes ≤ 2 ^ 64 := by
    rcases hcap with hcap | hcap
    · exact capForW_bounds C0 h1 hn hea hcap
    · obtain ⟨-, h2, h3, -⟩ := stackFor_sound C0 h1 hea hcap
      have := (reg E.s0 Reg.sp).isLt
      exact ⟨h3, by omega⟩
  have hmem := MemOk.storeKeeps C0.sigOk C0.caps h1 hf hbnd.1 hbnd.2
    (fun x hx => readTy_sound h1 hx)
    (frame_writeSized _ _ _ _ (fun j hj => C.hP0 _ (hP j hj)))
  -- the bytes written and the slots
  have hwb0 := ldrAddr_wb h1.dropFacts ha
  -- the slots after the store, then the write-back
  have key : ∀ sl sl4, (∀ p ∈ sl, -(f.sig.stack : Int) ≤ p.1 ∧ p.1 + 8 ≤ 0 ∧
      HasInt (setVal ι (f.freshAt S) (idxVal s addr)) ((s.mem.writeSized sz (evalAddrMode s addr).1 (s.readReg64 rt)).read64
        (reg E.s0 Reg.sp + BitVec.ofInt 64 p.1)) p.2) →
      (∀ p ∈ sl4, -(f.sig.stack : Int) ≤ p.1 ∧ p.1 + 4 ≤ 0 ∧
        (((s.mem.writeSized sz (evalAddrMode s addr).1 (s.readReg64 rt)).read32
          (reg E.s0 Reg.sp + BitVec.ofInt 64 p.1)).toNat : Int) % 2 ^ 32 =
          p.2.eval (setVal ι (f.freshAt S) (idxVal s addr)) % 2 ^ 32) →
      Holds f E (Fn.wbTy { S.addFacts ds with slots := sl, slots4 := sl4 } base wb)
        (wbState (s.setMem (s.mem.writeSized sz (evalAddrMode s addr).1 (s.readReg64 rt)))
          (evalAddrMode s addr).2) (setVal ι (f.freshAt S) (idxVal s addr)) := by
    intro sl sl4 hsl hsl4
    have hown := h1.ownStore (m' := s.mem.writeSized sz (evalAddrMode s addr).1 (s.readReg64 rt))
      (w := ea s addr) (n := sz.bytes) (fun i hi => by
        rcases hcap with hcap | hcap
        · exact .inl (capForW_caps C0 h1 hn hea hcap i hi)
        · exact .inr ((stackFor_sound C0 h1 hea hcap).2.2.2 i hi))
      (fun x hx => read8_writeSized _ _ _ _ _ hx)
    have h2 := h1.setMemSlots hmem hsl hsl4 hown
    exact h2.wb hq hwb0
  have keep4 : ∀ p ∈ (S.addFacts ds).slots4,
      (∀ i < 4, ∀ j < sz.bytes, reg E.s0 Reg.sp + BitVec.ofInt 64 p.1 + BitVec.ofNat 64 i ≠
        (evalAddrMode s addr).1 + BitVec.ofNat 64 j) →
      -(f.sig.stack : Int) ≤ p.1 ∧ p.1 + 4 ≤ 0 ∧
      (((s.mem.writeSized sz (evalAddrMode s addr).1 (s.readReg64 rt)).read32
          (reg E.s0 Reg.sp + BitVec.ofInt 64 p.1)).toNat : Int) % 2 ^ 32 =
        p.2.eval (setVal ι (f.freshAt S) (idxVal s addr)) % 2 ^ 32 := by
    intro p hp hne
    obtain ⟨a1, a2, a3⟩ := h1.slots4 p hp
    refine ⟨a1, a2, ?_⟩
    rw [read32_congr (fun i hi => read8_writeSized _ _ _ _ _ (fun j hj => hne i hi j hj))]
    exact a3
  -- the slots that the store misses
  have keep : ∀ p ∈ (S.addFacts ds).slots,
      (∀ i < 8, ∀ j < sz.bytes, reg E.s0 Reg.sp + BitVec.ofInt 64 p.1 + BitVec.ofNat 64 i ≠
        (evalAddrMode s addr).1 + BitVec.ofNat 64 j) →
      -(f.sig.stack : Int) ≤ p.1 ∧ p.1 + 8 ≤ 0 ∧
      HasInt (setVal ι (f.freshAt S) (idxVal s addr)) ((s.mem.writeSized sz (evalAddrMode s addr).1 (s.readReg64 rt)).read64
        (reg E.s0 Reg.sp + BitVec.ofInt 64 p.1)) p.2 := by
    intro p hp hne
    obtain ⟨a1, a2, a3⟩ := h1.slots p hp
    refine ⟨a1, a2, ?_⟩
    rw [read64_congr (fun i hi => read8_writeSized _ _ _ _ _ (fun j hj => hne i hi j hj))]
    exact a3
  split
  · -- the stack
    rename_i hst
    rw [← wbTy_slots]
    rw [wbTy_slots]
    apply key
    rotate_left
    · -- the 4-byte slots
      unfold Fn.slots4After Generic.Typed.Slots.after Generic.Typed.Slots.keep
      cases hoff : f.offOf e with
      | none => simp
      | some c =>
        obtain ⟨x, hx, hev⟩ := offOf_sound hoff (setVal ι (f.freshAt S) (idxVal s addr))
        obtain ⟨hlo, hhi, hwe, -⟩ := stackFor_sound C0 h1 hea hst
        have haddr := slot_addr C0 hx (w := ea s addr) (c := c) (by rw [hwe, hev])
        have hspx := C0.spv x hx
        have hea2 : ((ea s addr).toNat : Int) = (reg E.s0 Reg.sp).toNat + c := by rw [hwe, hev, hspx]
        have hc1 : -(f.sig.stack : Int) ≤ c := by omega
        have hc2 : c + sz.bytes ≤ 0 := by omega
        have hkept : ∀ p ∈ (S.addFacts ds).slots4.filter
            (fun p => decide (p.1 + 4 ≤ c) || decide (c + sz.bytes ≤ p.1)),
            -(f.sig.stack : Int) ≤ p.1 ∧ p.1 + 4 ≤ 0 ∧
            (((s.mem.writeSized sz (evalAddrMode s addr).1 (s.readReg64 rt)).read32
              (reg E.s0 Reg.sp + BitVec.ofInt 64 p.1)).toNat : Int) % 2 ^ 32 =
              p.2.eval (setVal ι (f.freshAt S) (idxVal s addr)) % 2 ^ 32 := by
          intro p hp
          simp only [List.mem_filter, Bool.or_eq_true, decide_eq_true_eq] at hp
          obtain ⟨hp, hd⟩ := hp
          obtain ⟨a1, a2, -⟩ := h1.slots4 p hp
          refine keep4 p hp (fun i hi j hj => ?_)
          obtain ⟨b1, b2, -⟩ := slot4_byte C0 a1 a2
          have hea' : (evalAddrMode s addr).1 = ea s addr := rfl
          rw [hea']
          exact ne_of_apart hi hj (by omega) (by omega) (by omega)
        simp only
        cases hv : readTy S rt with
        | none => exact hkept
        | some v =>
          simp only
          split
          · rename_i h4
            intro p hp
            simp only [List.mem_cons] at hp
            rcases hp with rfl | hp
            · refine ⟨hc1, by omega, ?_⟩
              have hsz : sz = .W32 := by revert h4; cases sz <;> decide
              subst hsz
              rw [← haddr]
              show (((s.mem.write32 (ea s addr) ((s.readReg64 rt).truncate 32)).read32
                (ea s addr)).toNat : Int) % 2 ^ 32 = _
              rw [read32_write32]
              have := readTy_sound h0 hv
              unfold HasInt at this
              simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]
              omega
            · exact hkept p hp
          · exact hkept
    unfold Fn.slotsAfter Generic.Typed.Slots.after Generic.Typed.Slots.keep
    cases hoff : f.offOf e with
    | none => simp
    | some c =>
      obtain ⟨x, hx, hev⟩ := offOf_sound hoff (setVal ι (f.freshAt S) (idxVal s addr))
      obtain ⟨hlo, hhi, hwe, -⟩ := stackFor_sound C0 h1 hea hst
      have haddr := slot_addr C0 hx (w := ea s addr) (c := c) (by rw [hwe, hev])
      have hspx := C0.spv x hx
      have hc1 : -(f.sig.stack : Int) ≤ c := by
        have : ((ea s addr).toNat : Int) = (reg E.s0 Reg.sp).toNat + c := by rw [hwe, hev, hspx]
        omega
      have hc2 : c + sz.bytes ≤ 0 := by
        have : ((ea s addr).toNat : Int) = (reg E.s0 Reg.sp).toNat + c := by rw [hwe, hev, hspx]
        omega
      have hkept : ∀ p ∈ (S.addFacts ds).slots.filter
          (fun p => decide (p.1 + 8 ≤ c) || decide (c + sz.bytes ≤ p.1)),
          -(f.sig.stack : Int) ≤ p.1 ∧ p.1 + 8 ≤ 0 ∧
          HasInt (setVal ι (f.freshAt S) (idxVal s addr)) ((s.mem.writeSized sz (evalAddrMode s addr).1 (s.readReg64 rt)).read64
            (reg E.s0 Reg.sp + BitVec.ofInt 64 p.1)) p.2 := by
        intro p hp
        simp only [List.mem_filter, Bool.or_eq_true, decide_eq_true_eq] at hp
        obtain ⟨hp, hd⟩ := hp
        obtain ⟨a1, a2, -⟩ := h1.slots p hp
        refine keep p hp (fun i hi j hj => ?_)
        obtain ⟨b1, b2, -⟩ := slot_byte C0 a1 a2
        have hea' : (evalAddrMode s addr).1 = ea s addr := rfl
        rw [hea']
        refine ne_of_apart hi hj (by omega) (by omega) ?_
        have : ((ea s addr).toNat : Int) = (reg E.s0 Reg.sp).toNat + c := by rw [hwe, hev, hspx]
        omega
      simp only
      cases hv : readTy S rt with
      | none => exact hkept
      | some v =>
        simp only
        split
        · rename_i h8
          intro p hp
          simp only [List.mem_cons] at hp
          rcases hp with rfl | hp
          · refine ⟨hc1, by omega, ?_⟩
            have hsz : sz = .X64 := by revert h8; cases sz <;> decide
            subst hsz
            rw [← haddr]
            show HasInt (setVal ι (f.freshAt S) (idxVal s addr)) ((s.mem.write64 (ea s addr) ((s.readReg64 rt).truncate 64)).read64 (ea s addr)) v
            rw [read64_write64]
            simpa using readTy_sound h0 hv
          · exact hkept p hp
        · exact hkept
  · -- a capability: the stack is untouched
    rename_i hst
    rcases hcap with hcap | hcap
    · obtain ⟨-, -, hout⟩ := capForW_sound C0 h1 hn hea hcap
      rw [show Fn.wbTy (S.addFacts ds) base wb = Fn.wbTy { S.addFacts ds with
        slots := (S.addFacts ds).slots, slots4 := (S.addFacts ds).slots4 } base wb from rfl]
      apply key
      · intro p hp
        refine keep p hp (fun i hi j hj e => ?_)
        obtain ⟨a1, a2, -⟩ := h1.slots p hp
        obtain ⟨-, -, b3⟩ := slot_byte C0 a1 a2
        exact hout j hj (e ▸ b3 i hi)
      · intro p hp
        refine keep4 p hp (fun i hi j hj e => ?_)
        obtain ⟨a1, a2, -⟩ := h1.slots4 p hp
        obtain ⟨-, -, b3⟩ := slot4_byte C0 a1 a2
        exact hout j hj (e ▸ b3 i hi)
    · exact absurd hcap hst

end NoCompiler.A64
