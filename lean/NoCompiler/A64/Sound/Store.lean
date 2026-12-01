import NoCompiler.A64.Sound.Val

/-!
Lemma 2 for stores: the bytes lie in a held writable capability, the permission allows writing
them, and the invariant still holds after the write. Upstream's `write8` changes no permission
and only clears `lazyFree`, so every byte readable or writable before still is (`MemMono`);
with no capability whose validity reads the memory (`fieldless`), they all stay valid.
-/
namespace NoCompiler.A64
open NoCompiler.Typed Arm64

/-- `m'` keeps `m`'s permissions and adds no `lazyFree`. -/
def MemMono (m m' : Memory) : Prop :=
  (∀ a, m'.perm a = m.perm a) ∧ (∀ a, m'.isLazyFree a = true → m.isLazyFree a = true)

theorem MemMono.refl (m : Memory) : MemMono m m := ⟨fun _ => rfl, fun _ h => h⟩

theorem MemMono.trans {m m' m'' : Memory} (h : MemMono m m') (h' : MemMono m' m'') :
    MemMono m m'' :=
  ⟨fun a => (h'.1 a).trans (h.1 a), fun a ha => h.2 a (h'.2 a ha)⟩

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

theorem MemOk.mono {f : Fn} {E : Env} {m m' : Memory} (h : MemOk f E m) (hf : f.fieldless = true)
    (hm : MemMono m m') : MemOk f E m' := by
  refine ⟨fun a ha => hm.canRead1 (h.rd a ha), fun a ha => hm.canWrite1 (h.wr a ha),
    fun c hc => valid_of_fieldless ?_ (h.caps c hc)⟩
  unfold Fn.fieldless at hf
  have := List.all_eq_true.1 hf c hc
  split at this
  · rename_i b hk; rw [hk]; exact this
  · cases this

theorem Holds.setMem {f : Fn} {E : Env} {S : Ty} {s : Arm64.State} {ι : Val}
    (h : Holds f E S s ι) {m : Memory} (hm : MemOk f E m) : Holds f E S (s.setMem m) ι :=
  ⟨fun p hp => h.regs p hp, h.facts,
    h.flags.of_pstate rfl, h.prot, hm, h.vregs, h.sp, h.run⟩

/-! ### The capability a store uses -/

theorem canWrite_of_bytes (m : Memory) : ∀ (n : Nat) (a : Word),
    (∀ i < n, m.canWrite (a + BitVec.ofNat 64 i) 1 = true) → m.canWrite a n = true
  | 0, _, _ => rfl
  | n + 1, a, h => by
    have h0 := h 0 (by omega)
    simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero, Memory.canWrite, Memory.allPerm,
      Bool.and_true, Bool.and_eq_true] at h0
    have ih := canWrite_of_bytes m n (a + 1#64) (fun i hi => by
      have := h (i + 1) (by omega)
      rwa [show a + BitVec.ofNat 64 (i + 1) = a + 1#64 + BitVec.ofNat 64 i by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega] at this)
    simp only [Memory.canWrite, Memory.allPerm, Bool.and_eq_true] at ih ⊢
    exact ⟨h0, ih⟩

theorem capForW_sound {f : Fn} {E : Env} {P : Perm} {S : Ty} {s : Arm64.State} {ι : Val}
    (C : RuleCtx f E P s ι) (h : Holds f E S s ι) {e : IExpr} {n : Nat} {w : Word}
    (hn : 0 < n) (hw : HasInt ι w e) (hc : f.capForW S e n = true) :
    P.canWrite w n ∧ s.mem.canWrite w n = true := by
  unfold Fn.capForW at hc
  obtain ⟨c, hcm, hc⟩ := List.any_eq_true.1 hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨hex, hc⟩ := hc
  split at hc
  · rename_i b hk
    simp only [Bool.and_eq_true] at hc
    obtain ⟨⟨hg, hlo⟩, hhi⟩ := hc
    have hg' := h.ent C.sigOk C.caps hg
    have hlo' := h.ent C.sigOk C.caps hlo
    have hhi' := h.ent C.sigOk C.caps hhi
    have hv := h.caps C.sigOk C.caps c hcm
    simp only [Cap.valid, hk] at hv
    obtain ⟨h0, hl0, hend, -⟩ := hv hg'
    simp only [Constr.holds, Constr.eval, decide_eq_true_eq, IExpr.eval_add, IExpr.eval_lit] at hlo' hhi'
    have he : (w.toNat : Int) = e.eval ι := hw.toNat_eq (by omega) (by omega)
    have hbyte : ∀ i < n, P.writable (w + BitVec.ofNat 64 i) := by
      intro i hi
      apply C.permW c hcm hex
      refine ⟨b.region ι, by simp [Cap.regions, hk, show c.cap.guard.eval ι = true from hg'], ?_⟩
      simp only [Region.mem, BytesCap.region]
      have hb : (BitVec.ofInt 64 (b.base.eval ι)).toNat = (b.base.eval ι).toNat := by
        rw [BitVec.toNat_ofInt]; omega
      rw [BitVec.toNat_sub, BitVec.toNat_add, hb, BitVec.toNat_ofNat]
      omega
    exact ⟨hbyte, canWrite_of_bytes _ n w (fun i hi => C.mappedW _ (hbyte i hi))⟩
  · cases hc

/-! ### The step -/

theorem exec_str_eq {sz : MemWidth} {rt : Arm64.Reg} {addr : AddrMode} {s : Arm64.State}
    (hb : checkAddrSPAligned s addr = true)
    (hw : s.mem.canWrite (evalAddrMode s addr).1 sz.bytes = true) :
    exec (.str sz rt addr) s =
      (match (evalAddrMode s addr).2 with
        | some (b, nb) => (s.setMem (s.mem.writeSized sz (evalAddrMode s addr).1 (s.readReg64 rt))).writeReg64 b nb
        | none => s.setMem (s.mem.writeSized sz (evalAddrMode s addr).1 (s.readReg64 rt))).advancePC := by
  simp only [A64.exec, execInstWithSvc, execStr, hb, hw, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  split
  · next heq => rw [heq]
  · next heq => rw [heq]

theorem evalAddrMode_setMem (s : Arm64.State) (m : Memory) (addr : AddrMode) :
    evalAddrMode (s.setMem m) addr = evalAddrMode s addr := by
  cases addr <;> rfl

theorem writeReg64_pc (s : Arm64.State) (r : Arm64.Reg) (v : Word) :
    (s.writeReg64 r v).pc = s.pc := by cases r <;> rfl

theorem str_sound {f : Fn} {E : Env} {P : Perm} {S : Ty} {s : Arm64.State} {ι : Val} {k : Nat}
    (C : RuleCtx f E P s ι) (h : Holds f E S s ι) (hpc : s.pc = f.pcOf k) {sz : MemWidth}
    {rt : Arm64.Reg} {addr : AddrMode} {base : Arm64.Reg} {e : IExpr} {wb : Option IExpr}
    {ds : List Constr}
    (ha : ldrAddr S (f.freshAt S) addr = some (base, e, wb, ds))
    (hc : f.capForW (S.addFacts ds) e sz.bytes = true) (hf : f.fieldless = true) :
    InstrOk P (.str sz rt addr) s ∧ (exec (.str sz rt addr) s).status = .Running ∧
      Lands f E (exec (.str sz rt addr) s) ι [(k + 1, Fn.wbTy (S.addFacts ds) base wb)] := by
  have h0 := C.fresh h (idxVal s addr)
  have C0 := C.congr (setVal_low (S := S) ι (idxVal s addr))
  have hy : setVal ι (f.freshAt S) (idxVal s addr) (f.freshAt S) = idxVal s addr := by simp [setVal]
  obtain ⟨hds, hq, hbase, hea, -⟩ := ldrAddr_sound h0 hy ha
  have h1 := h0.addFacts hds
  have hn : 0 < sz.bytes := by cases sz <;> decide
  obtain ⟨hP, hM⟩ := capForW_sound C0 h1 hn hea hc
  have hsp : checkAddrSPAligned s addr = true := by
    unfold checkAddrSPAligned checkRegSPAligned; rw [hbase]
    cases base with
    | gpr _ => rfl
    | sp => simp [gpr?] at hq
    | xzr => simp [gpr?] at hq
  rw [exec_str_eq hsp hM]
  have hmem := h1.mem.mono hf (memMono_writeSized s.mem sz (evalAddrMode s addr).1 (s.readReg64 rt))
  have h2 := h1.setMem hmem
  have hwb := ldrAddr_wb h2.dropFacts ha
  refine ⟨hP, ?_, ?_⟩
  · cases hev : (evalAddrMode s addr).2 with
    | none => exact h.run
    | some p =>
      obtain ⟨b, nb⟩ := p
      simp only [State.advancePC]
      rw [writeReg64_status]; exact h.run
  · refine lands_next hpc ?_ ?_ (setVal_low (S := S) ι (idxVal s addr))
    · cases hev : (evalAddrMode s addr).2 with
      | none => rfl
      | some p =>
        obtain ⟨b, nb⟩ := p
        simp only [State.advancePC]
        rw [writeReg64_pc]; rfl
    · apply Holds.advancePC
      cases wb with
      | none =>
        revert hwb
        cases hev : (evalAddrMode s addr).2 with
        | none => intro _; simpa [Fn.wbTy] using h2
        | some _ => intro hwb; simp only [evalAddrMode_setMem] at hwb; rw [hev] at hwb; exact hwb.elim
      | some e' =>
        revert hwb
        cases hev : (evalAddrMode s addr).2 with
        | none => intro hwb; simp only [evalAddrMode_setMem] at hwb; rw [hev] at hwb; exact hwb.elim
        | some p =>
          obtain ⟨b', nb⟩ := p
          intro hwb
          simp only [evalAddrMode_setMem] at hwb; rw [hev] at hwb
          obtain ⟨rfl, hnb⟩ := hwb
          obtain ⟨q, hq'⟩ := Option.isSome_iff_exists.1 hq
          have hw1 : write (S.addFacts ds) b' e' = some ((S.addFacts ds).setReg q e') := by
            cases b' with
            | gpr i => simp only [A64.write, hq', Option.map_some]
            | sp => simp [gpr?] at hq'
            | xzr => simp [gpr?] at hq'
          simp only [Fn.wbTy, hw1, Option.getD_some]
          exact h2.write hw1 (by simpa [reg] using hnb)

end NoCompiler.A64
