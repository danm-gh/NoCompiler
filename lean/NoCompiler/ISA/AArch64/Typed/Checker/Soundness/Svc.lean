import NoCompiler.ISA.AArch64.Typed.Checker.Soundness.CallOwn

/-
System calls (`svc #0`): the rule `Fn.svcOk` is sound for any
system-call contract the machine uses; the machine's is `sysEnv` (Env.lean). The call is one of
the contract's (x8 known), its buffer lies in a held capability, and where it returns the type
after it holds (x0 the result, the buffer's bytes anything).
-/
namespace NoCompiler.A64
open NoCompiler.Typed Arm64

theorem held_rangeE {f : Fn} {E : Env} {P : Perm} {S : Ty} {s : Arm64.State} {ι : Val}
    (C : RuleCtx f E P s ι) (h : Holds f E S s ι) {c : HCap} (hcm : c ∈ f.caps ++ S.own)
    {b : BytesCap} (hk : c.cap.kind = .bytes b) {e : IExpr} {n : Nat} {w : Word} (hn : 0 < n)
    (hw : HasInt ι w e)
    (hg : f.ent S c.cap.guard = true) (hlo : f.ent S (.le b.base e) = true)
    {ne : IExpr} (hne : ne.eval ι = n) (hhi : f.ent S (.le (e.add ne) (b.base.add b.len)) = true) :
    (∀ i < n, P.readable (w + BitVec.ofNat 64 i)) ∧
    (c.cap.exclusive = true → ∀ i < n, P.writable (w + BitVec.ofNat 64 i)) ∧
    (∀ i < n, ¬ (Spec.stackRegion E.s0 f.sig.stack).mem (w + BitVec.ofNat 64 i)) ∧
    (∀ i < n, (c ∈ f.caps ∧ c.cap.fp E.ι0 E.F (w + BitVec.ofNat 64 i)) ∨
      (c ∈ S.own ∧ c.cap.fp ι E.F (w + BitVec.ofNat 64 i))) := by
  have hg' := h.ent C.sigOk C.caps hg
  have hlo' := h.ent C.sigOk C.caps hlo
  have hhi' := h.ent C.sigOk C.caps hhi
  obtain ⟨Fo, ho⟩ := h.own
  -- the range's bounds, from its validity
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
  simp only [Constr.holds, Constr.eval, decide_eq_true_eq, IExpr.eval_add, IExpr.eval_lit, hne] at hlo' hhi'
  have he : (w.toNat : Int) = e.eval ι := hw.toNat_eq (by omega) (by omega)
  have hfp : ∀ (G : TokFp), ∀ i < n, c.cap.fp ι G (w + BitVec.ofNat 64 i) := by
    intro G i hi
    refine ⟨b.region ι, by simp [Cap.regions, hk, show c.cap.guard.eval ι = true from hg'], ?_⟩
    simp only [Shared.Region.mem, BytesCap.region]
    have hb : (BitVec.ofInt 64 (b.base.eval ι)).toNat = (b.base.eval ι).toNat := by
      rw [BitVec.toNat_ofInt]; omega
    rw [BitVec.toNat_sub, BitVec.toNat_add, hb, BitVec.toNat_ofNat]
    omega
  rcases List.mem_append.1 hcm with hcm | hcm
  · refine ⟨fun i hi => C.perm c hcm _ (hfp _ i hi), fun hex i hi => C.permW c hcm hex _ (hfp _ i hi),
      fun i hi => C.capsStack c hcm _ (hfp _ i hi), fun i hi => .inl ⟨hcm, ?_⟩⟩
    exact ((cap_congr (T := E.T) (fun y hy =>
      h.prot y (param_protected (capVars_params C.sigOk c hcm y hy)))).1 _).1 (hfp _ i hi)
  · exact ⟨fun i hi => (C.hP _).1 (ho.perm c hcm _ (hfp _ i hi)).1,
      fun hex i hi => (C.hP _).2 ((ho.perm c hcm _ (hfp _ i hi)).2 hex),
      fun i hi => ho.stack c hcm _ (hfp _ i hi), fun i hi => .inr ⟨hcm, hfp _ i hi⟩⟩


theorem MemOk.congr8 {f : Fn} {E : Env} {m m' : Memory} (h : MemOk f E m) (hm : MemMono m m')
    (h8 : ∀ a, m'.read8 a = m.read8 a) : MemOk f E m' := by
  have he : (fun a => m'.read8 a) = (fun a => m.read8 a) := funext h8
  refine ⟨fun a ha => hm.canRead1 (h.rd a ha), fun a ha => hm.canWrite1 (h.wr a ha),
    fun c hc => ?_, h.mono.trans hm, fun x hx => (h8 x).trans (h.frame x hx)⟩
  rw [he]; exact h.caps c hc

/-- The call the contract has for the number in x8. -/
theorem svc_call {f : Fn} {E : Env} {S : Ty} {s : Arm64.State} {ι : Val}
    (h : Holds f E S s ι) {K : SysContract} {e : IExpr} (he : S.reg 8 = some e)
    (ht : e.terms.isEmpty = true) {c : SysCall}
    (hc : K.calls.find? (fun c => c.num == BitVec.ofInt 64 e.const) = some c) :
    c ∈ K.calls ∧ xr s 8 = c.num := by
  refine ⟨List.mem_of_find?_eq_some hc, ?_⟩
  have hn := List.find?_some hc
  simp only [beq_iff_eq] at hn
  rw [hn]
  have hv : HasInt ι (reg s 8) e := h.regs _ (lookup_mem he)
  have hev : e.eval ι = e.const := by
    have : e.terms = [] := by simpa using ht
    simp [IExpr.eval, this]
  have hv' : HasInt ι (BitVec.ofInt 64 e.const) e := by
    unfold HasInt; rw [hev, BitVec.toNat_ofInt]; omega
  exact hv.word_eq hv'

/-- Under a contract with distinct numbers, a handler's result is the one call's. -/
theorem svc_allowed {K : SysContract} {s s' : Arm64.State} {c : SysCall} (hc : c ∈ K.calls)
    (hn : xr s 8 = c.num) (hst : K.step s s') : c.Allowed s s' := by
  obtain ⟨c', hc', hn', hal⟩ := K.sound s s' hst
  have : c' = c := nodup_map_inj K.nodup hc' hc (hn'.symm.trans hn)
  subst this; exact hal

theorem xr_reg {s : Arm64.State} {i : Nat} (hi : i < 31) : xr s i = reg s (Fn.xReg i) := by
  unfold xr reg Fn.xReg
  simp [Nat.mod_eq_of_lt (show i < 32 by omega), hi]

/-- A byte of the buffer: `i` bytes after its start, `i` below its length. -/
theorem inBuf_iff {c : SysCall} {s : Arm64.State} {p n : Nat} {w : Bool}
    (hb : c.buf = some (p, n, w)) (x : Word) :
    c.inBuf s x ↔ ∃ i < (xr s n).toNat, x = xr s p + BitVec.ofNat 64 i := by
  unfold SysCall.inBuf SysCall.len
  rw [hb]
  simp only
  constructor
  · intro hx
    refine ⟨_, hx, ?_⟩
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    bv_omega
  · rintro ⟨i, hi, rfl⟩
    have : i < 2 ^ 64 := by have := (xr s n).isLt; omega
    rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    have := (xr s p).isLt
    omega

/-- The buffer the rule accepts: inside the permission (writable if the call writes it),
    outside the stack, and, if written, in static exclusive capabilities or own byte ranges. -/
theorem svc_buf {f : Fn} {E : Env} {P : Perm} {S : Ty} {s : Arm64.State} {ι : Val}
    (C : RuleCtx f E P s ι) (h : Holds f E S s ι) {c : SysCall} {p n : Nat} {w : Bool}
    (hb : c.buf = some (p, n, w)) (hp : p < 31) (hn : n < 31) {eb el : IExpr}
    (heb : S.reg (Fn.xReg p) = some eb) (hel : S.reg (Fn.xReg n) = some el)
    (hl : f.ent S (.and (.le (.lit 0) el) (.lt el (.lit (2 ^ 64)))) = true)
    (hcap : f.capForN S eb el w = true) :
    el.eval ι = (c.len s : Int) ∧ c.Ok P s ∧
      (∀ x, c.inBuf s x → ¬ (Spec.stackRegion E.s0 f.sig.stack).mem x) ∧
      (c.writes = true → ∀ x, c.inBuf s x →
        (∃ d ∈ f.caps, d.cap.exclusive = true ∧ d.cap.fp E.ι0 E.F x) ∨
        (∃ d ∈ S.own, (∃ b, d.cap.kind = .bytes b) ∧ d.cap.fp ι E.F x)) := by
  have hvb : HasInt ι (xr s p) eb := by rw [xr_reg hp]; exact h.regs _ (lookup_mem heb)
  have hvl : HasInt ι (xr s n) el := by rw [xr_reg hn]; exact h.regs _ (lookup_mem hel)
  have hl' := h.ent C.sigOk C.caps hl
  simp only [Constr.holds, Constr.lt, Constr.eval, Bool.and_eq_true, decide_eq_true_eq, IExpr.eval_lit,
    IExpr.eval_add] at hl'
  have hlen : el.eval ι = ((xr s n).toNat : Int) := (hvl.toNat_eq hl'.1 (by omega)).symm
  have hlenc : (c.len s : Int) = ((xr s n).toNat : Int) := by
    unfold SysCall.len; rw [hb]
  have hw : c.writes = w := by unfold SysCall.writes; rw [hb]
  refine ⟨by rw [hlen, hlenc], ?_⟩
  -- the capability
  unfold Fn.capForN at hcap
  obtain ⟨d, hdm, hd⟩ := List.any_eq_true.1 hcap
  simp only [Bool.and_eq_true] at hd
  obtain ⟨hex, hd⟩ := hd
  split at hd
  · rename_i bc hk
    obtain ⟨⟨hg, hlo⟩, hhi⟩ := Generic.Typed.byteAccessCheck_spec.mp hd
    by_cases hz : (xr s n).toNat = 0
    · have hno : ∀ x, ¬ c.inBuf s x := fun x hx => by
        obtain ⟨i, hi, -⟩ := (inBuf_iff hb x).1 hx
        omega
      exact ⟨fun x hx => (hno x hx).elim, fun x hx => (hno x hx).elim,
        fun _ x hx => (hno x hx).elim⟩
    · have hn0 : 0 < (xr s n).toNat := Nat.pos_of_ne_zero hz
      obtain ⟨hrd, hwr, hst, hloc⟩ := held_rangeE C h hdm hk hn0 hvb hg hlo hlen hhi
      refine ⟨fun x hx => ?_, fun x hx => ?_, fun hw' x hx => ?_⟩
      · obtain ⟨i, hi, rfl⟩ := (inBuf_iff hb x).1 hx
        split
        · rename_i hw1
          rw [hw] at hw1
          subst hw1
          exact hwr (by simpa using hex) i hi
        · exact hrd i hi
      · obtain ⟨i, hi, rfl⟩ := (inBuf_iff hb x).1 hx
        exact hst i hi
      · obtain ⟨i, hi, rfl⟩ := (inBuf_iff hb x).1 hx
        rw [hw] at hw'
        subst hw'
        have hex' : d.cap.exclusive = true := by simpa using hex
        rcases hloc i hi with ⟨hcm, hx'⟩ | ⟨hcm, hx'⟩
        · exact .inl ⟨d, hcm, hex', hx'⟩
        · exact .inr ⟨d, hcm, ⟨bc, hk⟩, hx'⟩
  · cases hd

theorem reg_svc_ne {s s' : Arm64.State} {w : Word} (hr : s'.regs = s.regs.write 0#5 w)
    (hsp : s'.sp = s.sp) : ∀ r : Reg, r ≠ 0 → reg s' r = reg s r := by
  intro r hr0
  unfold reg
  split
  · rename_i hlt
    rw [hr]
    simp only [RegFile.read, RegFile.write]
    have : BitVec.ofNat 5 r.val ≠ 0#5 := by
      intro e
      have h1 := congrArg BitVec.toNat e
      simp only [BitVec.toNat_ofNat, BitVec.toNat_zero] at h1
      apply hr0
      ext; simp only [Fin.val_zero]; omega
    rw [if_neg this]
  · exact hsp

/-- Where a returning call comes back, the type after it holds: x0 a fresh variable with the
    call's result constraint, everything else as before (the memory as the hypotheses say). -/
theorem svc_ret {f : Fn} {E : Env} {P : Perm} {S : Ty} {s s' : Arm64.State} {ι : Val}
    (C : RuleCtx f E P s ι) (h : Holds f E S s ι) {sc : SysCall} (hx : sc.exits = false)
    (hal : sc.Allowed s s') {el : IExpr} (hel : el.eval ι = (sc.len s : Int))
    (helv : el.maxVar ≤ S.maxVar) (hvars : sc.res.vars.all (· < 2) = true)
    (hmem : MemOk f E s'.mem)
    (hkeep : ∀ y, (Spec.stackRegion E.s0 f.sig.stack).mem y → s'.mem.read8 y = s.mem.read8 y)
    (hown : ∃ F, OwnOk f E S.own s'.mem ι F) :
    s'.pc = s.pc + 4#64 ∧ ∃ ι', Holds f E (f.svcAfter S sc el) s' ι' ∧ ∀ v < f.fresh, ι' v = ι v := by
  unfold SysCall.Allowed at hal
  rw [hx] at hal
  simp only [Bool.false_eq_true, ↓reduceIte] at hal
  obtain ⟨hrun', hpc', hsp', hv', hps', ⟨r, hreg, hres⟩, -, -, -⟩ := hal
  refine ⟨hpc', setVal ι (f.freshAt S) r, ?_, setVal_low ι r⟩
  have hxS : S.maxVar < f.freshAt S := by unfold Fn.freshAt; omega
  have h1 := C.fresh h r
  have hlow : ∀ y, y ≤ S.maxVar → setVal ι (f.freshAt S) r y = ι y := fun y hy => by
    have : y ≠ f.freshAt S := by omega
    simp [setVal, this]
  -- the slots: their bytes are in the stack, which the call does not write
  have hsl : ∀ p ∈ S.slots, -(f.sig.stack : Int) ≤ p.1 ∧ p.1 + 8 ≤ 0 ∧
      HasInt (setVal ι (f.freshAt S) r) (s'.mem.read64 (reg E.s0 Reg.sp + BitVec.ofInt 64 p.1)) p.2 := by
    intro p hp
    obtain ⟨a1, a2, -, a3⟩ := h1.slots p hp
    replace a3 := slotVal8.mp a3
    obtain ⟨-, -, b3⟩ := slot_byte C a1 a2
    refine ⟨a1, a2, ?_⟩
    rw [read64_congr (fun i hi => hkeep _ (b3 i hi))]
    exact a3
  have hsl4 : ∀ p ∈ S.slots4, -(f.sig.stack : Int) ≤ p.1 ∧ p.1 + 4 ≤ 0 ∧
      ((s'.mem.read32 (reg E.s0 Reg.sp + BitVec.ofInt 64 p.1)).toNat : Int) % 2 ^ 32 =
        p.2.eval (setVal ι (f.freshAt S) r) % 2 ^ 32 := by
    intro p hp
    obtain ⟨a1, a2, -, a3⟩ := h1.slots4 p hp
    replace a3 := slotVal4.mp a3
    obtain ⟨-, -, b3⟩ := slot4_byte C a1 a2
    refine ⟨a1, a2, ?_⟩
    rw [read32_congr (fun i hi => hkeep _ (b3 i hi))]
    exact a3
  have hown' : ∃ F, OwnOk f E S.own s'.mem (setVal ι (f.freshAt S) r) F := by
    obtain ⟨F, ho⟩ := hown
    exact ⟨F, ho.congr fun c hc y hy => (hlow y (Nat.le_trans (capVars_le hy) (Ty.le_maxVar_own hc))).symm⟩
  have hmid : Holds f E S (s.setMem s'.mem) (setVal ι (f.freshAt S) r) :=
    h1.setMemSlots hmem hsl hsl4 hown'
  have hv0 : HasInt (setVal ι (f.freshAt S) r) (reg s' 0) (.var (f.freshAt S)) := by
    have : reg s' 0 = BitVec.ofInt 64 r := by
      unfold reg; simp [hreg, RegFile.read, RegFile.write]
    rw [this]
    unfold HasInt
    simp only [BitVec.toNat_ofInt, IExpr.eval_var, setVal, ↓reduceIte]
    omega
  have h3 := hmid.setReg (q := 0) (s' := s') hv0
    (fun q hq => by rw [reg_svc_ne hreg hsp' q hq]; rfl) (hmid.flags.of_pstate hps') rfl hv' hrun'
  refine h3.addFacts fun p hp => ?_
  simp only [List.mem_singleton] at hp
  subst hp
  unfold Constr.holds
  rw [Constr.eval_subst]
  rw [Constr.eval_congr (ι' := fun v => if v = 0 then r else (sc.len s : Int)) _ (fun y hy => ?_)]
  · exact hres
  have hy2 : y < 2 := by simpa using List.all_eq_true.1 hvars y hy
  simp only [IExpr.upd, List.lookup]
  by_cases h0 : y = 0
  · subst h0; simp [setVal]
  · have h1' : y = 1 := by
      have h2 : (y : Nat) < 2 := hy2
      have h3 : (y : Nat) ≠ 0 := h0
      exact Nat.le_antisymm (Nat.le_of_lt_succ h2) (Nat.pos_of_ne_zero h3)
    subst h1'
    simp only [show ((1 : Nat) == 0) = false from rfl, show ((1 : Nat) == 1) = true from rfl,
      Nat.one_ne_zero, ↓reduceIte]
    rw [← hel]
    exact IExpr.eval_congr_max (fun z hz => hlow z (by omega))

/-- **`svc #0`**: where the rule accepts it, the machine can step, and every step either ends
    the process (the memory as `MemOk` says) or returns to `k + 1` in a type the edge was
    checked from. -/
theorem svc_sound {f : Fn} {c : Code} {E : Env} {P : Perm} {S : Ty} {s : Arm64.State} {ι : Val}
    {k : Nat} (C : RuleCtx f E P s ι) (h : Holds f E S s ι) (hpc : s.pc = f.pcOf k)
    (hi : instrAt c s.pc = some (.system false 0#16)) (hok : f.svcOk sysEnv k S = true) :
    (∃ s', Step c P s s') ∧ ∀ s', Step c P s s' →
      (f.Ended s' ∧ MemOk f E s'.mem) ∨
      ∃ S' ι', f.edge (some k) S' (k + 1) = true ∧ s'.pc = f.pcOf (k + 1) ∧ Holds f E S' s' ι' ∧
        ∀ v < f.fresh, ι' v = ι v := by
  have hs := C.sigOk
  have hE := C.caps
  unfold Fn.svcOk at hok
  cases he8 : S.reg 8 with
  | none => rw [he8] at hok; cases hok
  | some e =>
  rw [he8] at hok
  simp only [Bool.and_eq_true] at hok
  obtain ⟨ht, hok⟩ := hok
  cases hfc : sysEnv.calls.find? (fun c => c.num == BitVec.ofInt 64 e.const) with
  | none => rw [hfc] at hok; cases hok
  | some sc =>
  rw [hfc] at hok
  simp only at hok
  rw [Bool.and_eq_true] at hok
  obtain ⟨hpol, hok⟩ := hok
  have hmay : sc.exits = true → f.sig.exits.Allows := fun hx => by
    rw [hx] at hpol
    simp only [Bool.not_true, Bool.false_or, beq_iff_eq] at hpol
    rw [hpol]; trivial
  obtain ⟨hcm, hn8⟩ := svc_call h he8 ht hfc
  obtain ⟨hhandoff, hauthorize⟩ :=
    Lower.checkHandoff_sound h.run P (Lower.checkHandoff_svc s.pc)
  have hrunning : s.status = .Running := by
    by_cases hr : s.status = .Running
    · exact hr
    · simp [Lower.handoff, Lower.isSvc, Lower.svc, hr] at hhandoff
  -- every step is the call's
  have hsteps : ∀ s', Step c P s s' → sysEnv.step s s' := by
    intro s' hs'
    cases hs' with
    | exec _ hi' hok' _ =>
      rw [hi] at hi'; cases hi'
      unfold InstrOk at hok'; rw [access_svc] at hok'; exact hok'.elim
    | ext _ hx _ _ => rw [instrAt_none_of_extAt hx] at hi; cases hi
    | svc _ _ _ hst => exact hst
  have hal : ∀ s', Step c P s s' → sc.Allowed s s' := fun s' hs' =>
    svc_allowed hcm hn8 (hsteps s' hs')
  have hex : ∀ (hOk : sysEnv.Ok P s), ∃ s', Step c P s s' := fun hOk => by
    have hSys : sysEnv.Ok P s := by
      have ho := hauthorize hOk
      simpa [Lower.instrOkWithSvc, Lower.isSvc, Lower.svc] using ho
    obtain ⟨s', hst⟩ := sysEnv.total s hrunning ⟨sc, hcm, hn8⟩
    exact ⟨s', .svc hrunning hi hSys hst⟩
  have hnob : sc.buf = none → sc.Ok P s := fun hb x hx => by
    unfold SysCall.inBuf at hx; rw [hb] at hx; exact hx.elim
  have hexit : ∀ s', sc.Allowed s s' → sc.exits = true → f.Ended s' ∧ MemOk f E s'.mem := by
    intro s' hal' hxe
    unfold SysCall.Allowed at hal'
    rw [if_pos hxe] at hal'
    subst hal'
    exact ⟨⟨hmay hxe, _, rfl⟩, h.mem⟩
  rw [Bool.or_eq_true] at hok
  rcases hok with hok1 | hok
  · -- a call that ends the process
    have hb : sc.buf = none := by
      cases hb : sc.buf with
      | none => rfl
      | some _ => rw [hb] at hok1; simp at hok1
    have hxe : sc.exits = true := by
      cases hxe : sc.exits with
      | true => rfl
      | false => rw [hxe] at hok1; simp at hok1
    exact ⟨hex ⟨sc, hcm, hn8, hnob hb⟩, fun s' hs' => .inl (hexit s' (hal s' hs') hxe)⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨hk1, hvars⟩, hok⟩ := hok
  have key : sc.Ok P s ∧ ∃ el : IExpr, el.eval ι = (sc.len s : Int) ∧ el.maxVar ≤ S.maxVar ∧
      f.edge (some k) (f.svcAfter S sc el) (k + 1) = true ∧
      ∀ s', sc.Allowed s s' → sc.exits = false → MemOk f E s'.mem ∧
        (∀ y, (Spec.stackRegion E.s0 f.sig.stack).mem y → s'.mem.read8 y = s.mem.read8 y) ∧
        ∃ F, OwnOk f E S.own s'.mem ι F := by
    -- what a returning call leaves of the memory
    have hmemOf : ∀ s', sc.Allowed s s' → sc.exits = false →
        (∀ x, ¬ (sc.writes = true ∧ sc.inBuf s x) → s'.mem.read8 x = s.mem.read8 x) ∧
        MemMono s.mem s'.mem := by
      intro s' hal' hxe
      unfold SysCall.Allowed at hal'
      rw [hxe] at hal'
      simp only [Bool.false_eq_true, ↓reduceIte] at hal'
      obtain ⟨-, -, -, -, -, -, hm8, hperm, hlazy⟩ := hal'
      exact ⟨hm8, hperm, hlazy⟩
    cases hb : sc.buf with
    | none =>
      rw [hb] at hok
      have hw : sc.writes = false := by unfold SysCall.writes; rw [hb]
      refine ⟨hnob hb, .lit 0, by simp [SysCall.len, hb], by simp [IExpr.lit, IExpr.maxVar], hok,
        fun s' hal' hxe => ?_⟩
      obtain ⟨hm8, hmono⟩ := hmemOf s' hal' hxe
      have h8 : ∀ a, s'.mem.read8 a = s.mem.read8 a := fun a => hm8 a (fun ⟨hw', _⟩ => by
        rw [hw] at hw'; cases hw')
      refine ⟨h.mem.congr8 hmono h8, fun y _ => h8 y, ?_⟩
      obtain ⟨F, ho⟩ := h.own
      exact ⟨F, ho.store fun y _ => h8 y⟩
    | some t =>
      obtain ⟨p, n, w⟩ := t
      rw [hb] at hok
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      obtain ⟨⟨hp, hn⟩, hok⟩ := hok
      cases heb : S.reg (Fn.xReg p) with
      | none => rw [heb] at hok; cases hok
      | some eb =>
      cases hel : S.reg (Fn.xReg n) with
      | none => rw [heb, hel] at hok; cases hok
      | some el =>
      rw [heb, hel] at hok
      simp only [Bool.and_eq_true] at hok
      obtain ⟨⟨⟨hl, hfl⟩, hcap⟩, hedge⟩ := hok
      obtain ⟨hlen, hOk, hnst, hloc⟩ := svc_buf C h hb hp hn heb hel hl hcap
      have hwe : sc.writes = w := by unfold SysCall.writes; rw [hb]
      refine ⟨hOk, el, hlen, Ty.le_maxVar_reg (lookup_mem hel), hedge, fun s' hal' hxe => ?_⟩
      obtain ⟨hm8, hmono⟩ := hmemOf s' hal' hxe
      have hst : ∀ y, (Spec.stackRegion E.s0 f.sig.stack).mem y → s'.mem.read8 y = s.mem.read8 y :=
        fun y hy => hm8 y (fun ⟨_, hb'⟩ => hnst y hb' hy)
      by_cases hw : sc.writes = true
      · have hf : f.fieldless = true := by
          rw [hwe] at hw; subst hw; simpa using hfl
        refine ⟨h.mem.store hf hmono (fun y hy => hm8 y (fun ⟨_, hb'⟩ => hy (C.hP0 y (by
          have := hOk y hb'; rw [if_pos hw] at this; exact this)))), hst, ?_⟩
        exact h.ownStore (w := xr s p) (n := (xr s n).toNat)
          (fun i hi => .inl (hloc hw _ ((inBuf_iff hb _).2 ⟨i, hi, rfl⟩)))
          (fun y hy => hm8 y (fun ⟨_, hb'⟩ => by
            obtain ⟨i, hi, e⟩ := (inBuf_iff hb y).1 hb'
            exact hy i hi e))
      · have h8 : ∀ a, s'.mem.read8 a = s.mem.read8 a := fun a => hm8 a (fun ⟨hw', _⟩ => hw hw')
        refine ⟨h.mem.congr8 hmono h8, hst, ?_⟩
        obtain ⟨F, ho⟩ := h.own
        exact ⟨F, ho.store fun y _ => h8 y⟩
  obtain ⟨hOk, el, hel, helv, hedge, hmemf⟩ := key
  refine ⟨hex ⟨sc, hcm, hn8, hOk⟩, fun s' hs' => ?_⟩
  have hal' := hal s' hs'
  cases hxe : sc.exits
  · obtain ⟨hm, hk, hown⟩ := hmemf s' hal' hxe
    obtain ⟨hpc', ι', hH, hlow⟩ := svc_ret C h hxe hal' hel helv hvars hm hk hown
    exact .inr ⟨_, ι', hedge, by rw [hpc', hpc, pcOf_succ], hH, hlow⟩
  · exact .inl (hexit s' hal' hxe)

end NoCompiler.A64
