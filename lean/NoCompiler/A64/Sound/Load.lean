import NoCompiler.A64.Sound.Stack

/-
Lemma 2 for 64-bit loads (offset, pre- and post-index): the address lies in a held capability,
the base register's write-back has its type, and the loaded word is a fresh variable.
-/
namespace NoCompiler.A64
open NoCompiler.Typed Arm64

theorem hasInt_toInt (ι : Val) (w : Word) : HasInt ι w (.lit w.toInt) := by
  unfold HasInt; rw [IExpr.eval_lit, BitVec.toInt_eq_toNat_cond]; split <;> omega

/-- What `ldrAddr` says: the base is x0 to x30, and the address and the written-back base have
    the types it gives. -/
def AddrOk (s : Arm64.State) (ι : Val) (addr : AddrMode) (base : Arm64.Reg) (e : IExpr)
    (wb : Option IExpr) : Prop :=
  (src? base).isSome ∧ addr.baseReg = base ∧ HasInt ι (ea s addr) e ∧
  match wb, (evalAddrMode s addr).2 with
  | none, none => True
  | some e', some (b', nb) => b' = base ∧ HasInt ι nb e'
  | _, _ => False

/-- The value an extended 32-bit index stands for (the variable `ldrAddr` introduces): its low
    word, zero-extended (`uxtw`) or sign-extended (`sxtw`); 0 for the other addresses. -/
def idxVal (s : Arm64.State) : AddrMode → Int
  | .RegOffset _ ix .UXTW _ => ((s.readReg64 ix).setWidth 32).toNat
  | .RegOffset _ ix .SXTW _ => ((s.readReg64 ix).setWidth 32).toInt
  | _ => 0

theorem ldrAddr_sound {f : Fn} {E : Env} {S : Ty} {s : Arm64.State} {ι : Val}
    (h : Holds f E S s ι) {y : Var} {addr : AddrMode} {base : Arm64.Reg} {e : IExpr}
    {wb : Option IExpr} {ds : List Constr} (hy : ι y = idxVal s addr)
    (ha : ldrAddr S y addr = some (base, e, wb, ds)) :
    (∀ d ∈ ds, d.holds ι) ∧ AddrOk s ι addr base e wb := by
  have hreg : ∀ {b : Arm64.Reg} {e0 : IExpr}, (src? b).bind S.reg = some e0 →
      (src? b).isSome ∧ HasInt ι (s.readReg64 b) e0 := by
    intro b e0 hb
    cases hq : src? b with
    | none => rw [hq] at hb; cases hb
    | some q =>
      rw [hq, Option.bind_some] at hb
      exact ⟨rfl, by rw [readReg64_src? hq]; exact h.regs _ (lookup_mem hb)⟩
  cases addr with
  | Offset b off | UnscaledOffset b off =>
    simp only [ldrAddr] at ha
    obtain ⟨e0, he0, he⟩ := Option.map_eq_some_iff.1 ha
    cases he
    obtain ⟨hq, hv⟩ := hreg he0
    exact ⟨by simp, hq, rfl, hasInt_add hv (hasInt_toInt ι off), by simp [evalAddrMode]⟩
  | PreIndex b off =>
    simp only [ldrAddr] at ha
    obtain ⟨e0, he0, he⟩ := Option.map_eq_some_iff.1 ha
    cases he
    obtain ⟨hq, hv⟩ := hreg he0
    have := hasInt_add hv (hasInt_toInt ι off)
    exact ⟨by simp, hq, rfl, this, by simp [evalAddrMode]; exact this⟩
  | PostIndex b off =>
    simp only [ldrAddr] at ha
    obtain ⟨e0, he0, he⟩ := Option.map_eq_some_iff.1 ha
    cases he
    obtain ⟨hq, hv⟩ := hreg he0
    exact ⟨by simp, hq, rfl, hv, by simp [evalAddrMode]; exact hasInt_add hv (hasInt_toInt ι off)⟩
  | RegOffset b ix ext amt =>
    simp only [ldrAddr] at ha
    cases hb : (src? b).bind S.reg <;> cases hi : readTy S ix <;> simp only [hb, hi] at ha
    all_goals try cases ha
    rename_i e0 i0
    obtain ⟨hq, hv⟩ := hreg hb
    have hiv := readTy_sound h hi
    split at ha
    · rename_i hamt
      split at ha
      · rename_i hc
        cases ha
        have hx : extendVal .W64 (s.readReg64 ix) ext amt = s.readReg64 ix <<< amt := by
          rcases hc with rfl | rfl <;> simp [extendVal]
        exact ⟨by simp, hq, rfl, by
          simp only [ea, evalAddrMode, hx]; exact hasInt_add hv (hasInt_shl hiv amt), by simp [evalAddrMode]⟩
      · split at ha
        · rename_i _ hu
          subst hu
          cases ha
          simp only [idxVal] at hy
          unfold HasInt at hiv
          have hlt := ((s.readReg64 ix).setWidth 32).isLt
          have hn : ((s.readReg64 ix).setWidth 32).toNat = (s.readReg64 ix).toNat % 2 ^ 32 := by simp
          refine ⟨fun d hd => ?_, hq, rfl, ?_, by simp [evalAddrMode]⟩
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl | rfl <;>
              simp only [Constr.holds, Constr.eval, Constr.lt, IExpr.eval_sub, IExpr.eval_add,
                IExpr.eval_lit, IExpr.eval_var, hy, hn, decide_eq_true_eq] <;> omega
          · have hz : HasInt ι (((s.readReg64 ix).setWidth 32).setWidth 64) (.var y) := by
              unfold HasInt; rw [IExpr.eval_var, hy]; simp
            have := hasInt_add hv (hasInt_shl hz amt)
            simpa [ea, evalAddrMode, extendVal] using this
        · split at ha
          · rename_i _ _ hu
            subst hu
            cases ha
            simp only [idxVal] at hy
            unfold HasInt at hiv
            have h1 := ((s.readReg64 ix).setWidth 32).toInt_lt
            have h2 := ((s.readReg64 ix).setWidth 32).le_toInt
            have hn : ((s.readReg64 ix).setWidth 32).toNat = (s.readReg64 ix).toNat % 2 ^ 32 := by simp
            have hc : (((s.readReg64 ix).setWidth 32).toInt - ((s.readReg64 ix).setWidth 32).toNat)
                % 2 ^ 32 = 0 := by
              rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
            try simp only [Nat.reduceSub, Nat.reducePow] at h1 h2
            refine ⟨fun d hd => ?_, hq, rfl, ?_, by simp [evalAddrMode]⟩
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
              rcases hd with rfl | rfl | rfl <;>
                simp only [Constr.holds, Constr.eval, Constr.lt, IExpr.eval_sub, IExpr.eval_add,
                  IExpr.eval_lit, IExpr.eval_var, hy, decide_eq_true_eq] <;> omega
            · have hz : HasInt ι (((s.readReg64 ix).setWidth 32).signExtend 64) (.var y) :=
                (hasInt_signExtend (by omega) ι _).of_eq (by simp [hy])
              have := hasInt_add hv (hasInt_shl hz amt)
              simpa [ea, evalAddrMode, extendVal] using this
          · cases ha
    · cases ha

theorem exec_ldr_gen (w : RegWidth) (sz : MemWidth) (signed : Bool) (rt : Arm64.Reg)
    (addr : AddrMode) (s : Arm64.State) :
    exec (.ldr w sz signed rt addr) s = execLdr w sz signed rt addr s := by
  simp [A64.exec, execInstWithSvc]

/-- The 64-bit value a load of `sz` at width `w` leaves in its register. -/
def loadVal (w : RegWidth) (v : Word) : Word :=
  match w with
  | .W32 => (v.truncate 32).zeroExtend 64
  | .W64 => v

/-- The state after an access's base write-back. -/
def wbState (s : Arm64.State) : Option (Arm64.Reg × Word) → Arm64.State
  | some (b, nb) => s.writeReg64 b nb
  | none => s

theorem wbState_mem (s : Arm64.State) (ev : Option (Arm64.Reg × Word)) :
    (wbState s ev).mem = s.mem := by
  cases ev with
  | none => rfl
  | some p => obtain ⟨b, nb⟩ := p; cases b <;> rfl

theorem wbState_status (s : Arm64.State) (ev : Option (Arm64.Reg × Word)) :
    (wbState s ev).status = s.status := by
  cases ev with
  | none => rfl
  | some p => obtain ⟨b, nb⟩ := p; cases b <;> rfl

theorem wbState_pc (s : Arm64.State) (ev : Option (Arm64.Reg × Word)) :
    (wbState s ev).pc = s.pc := by
  cases ev with
  | none => rfl
  | some p => obtain ⟨b, nb⟩ := p; cases b <;> rfl

theorem exec_ldr_eq {w : RegWidth} {sz : MemWidth} {signed : Bool} {rt : Arm64.Reg}
    {addr : AddrMode} {s : Arm64.State}
    (hb : checkAddrSPAligned s addr = true)
    (hr : s.mem.canRead (evalAddrMode s addr).1 sz.bytes = true) :
    exec (.ldr w sz signed rt addr) s =
      ((wbState s (evalAddrMode s addr).2).writeReg64 rt
          (loadVal w (s.mem.readSized sz signed (evalAddrMode s addr).1))).advancePC := by
  rw [exec_ldr_gen]
  simp only [execLdr, hb, hr, Bool.not_true, Bool.false_eq_true, ↓reduceIte, State.writeReg]
  cases w <;> cases h : (evalAddrMode s addr).2 <;> simp [h, wbState] <;> rfl

theorem loadVal_lt (w : RegWidth) (m : Memory) (sz : MemWidth) (signed : Bool) (a : Word) :
    (loadVal w (m.readSized sz signed a)).toNat < loadBound sz signed := by
  unfold loadBound
  split
  · exact (loadVal w _).isLt
  · rename_i hs
    simp only [Bool.not_eq_true] at hs; subst hs
    have hv : (m.readSized sz false a).toNat < 2 ^ (8 * sz.bytes) := by
      cases sz <;> simp [Memory.readSized, BitVec.toNat_setWidth] <;> omega
    cases w
    · simp only [loadVal, BitVec.toNat_setWidth]
      exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.mod_le _ _) (Nat.mod_le _ _)) hv
    · exact hv

theorem Holds.writeBelow {f : Fn} {E : Env} {S S' : Ty} {s : Arm64.State} {ι : Val}
    (h : Holds f E S s ι) {rd : Arm64.Reg} {x : Var} {b : Nat} (hw : writeBelow S rd x b = some S')
    {v : Word} (hv : ι x = v.toNat) (hb : v.toNat < b) : Holds f E S' (s.writeReg64 rd v) ι := by
  unfold A64.writeBelow at hw
  cases hw' : A64.write S rd (.var x) with
  | none => rw [hw'] at hw; cases hw
  | some S1 =>
    rw [hw', Option.map_some] at hw; cases hw
    refine (h.write hw' (by simp [HasInt, hv])).addFacts ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;>
      simp [Constr.holds, Constr.eval, Constr.lt, hv, IExpr.eval, IExpr.var, IExpr.lit, IExpr.add] <;> omega

/-- The rule context at a valuation that differs only above `fresh`. -/
theorem RuleCtx.congr {f : Fn} {E : Env} {P : Perm} {s : Arm64.State} {ι ι' : Val}
    (C : RuleCtx f E P s ι) (hι : ∀ x < f.fresh, ι' x = ι x) : RuleCtx f E P s ι' := by
  have hs := C.sigOk
  have hfp : ∀ c ∈ f.caps, ∀ x, c.cap.fp ι' E.F x → c.cap.fp ι E.F x := fun c hc x hx =>
    ((cap_congr (T := E.T) (fun y hy =>
      hι y (C.protLt y (param_protected (capVars_params hs c hc y hy))))).1 x).1 hx
  refine ⟨C.struct, C.caps, fun c hc x hx => C.perm c hc x (hfp c hc x hx), C.mapped,
    fun c hc he x hx => C.permW c hc he x (hfp c hc x hx), C.mappedW, fun x hx => ?_, fun p hp => ?_,
    C.spBound, C.stackW, fun c hc x hx => C.capsStack c hc x (hfp c hc x hx), C.hP0, C.hP⟩
  · have hm : x ∈ f.regVar.map (·.2) := by
      unfold Fn.spVar at hx
      exact List.mem_map.2 ⟨(Reg.sp, x), lookup_mem hx, rfl⟩
    rw [hι x (C.protLt x (List.mem_append_left _ (List.mem_append_right _ hm)))]; exact C.spv x hx
  · rw [hι p.2 (C.protLt p.2 (List.mem_append_right _ (List.mem_map.2 ⟨p, hp, rfl⟩)))]
    exact C.vv p hp

theorem Holds.dropFacts {f : Fn} {E : Env} {S : Ty} {s : Arm64.State} {ι : Val}
    {ps : List Constr} (h : Holds f E (S.addFacts ps) s ι) : Holds f E S s ι :=
  ⟨h.regs, fun p hp => h.facts p (List.mem_append_right _ hp), h.flags, h.prot, h.mem, h.vregs,
    h.slots, h.slots4, h.run, h.own⟩

/-- The written-back base has the type `ldrAddr` gives. -/
def WbOk (ι : Val) (base : Arm64.Reg) : Option IExpr → Option (Arm64.Reg × Word) → Prop
  | none, none => True
  | some e', some (b', nb) => b' = base ∧ HasInt ι nb e'
  | _, _ => False

/-- The write-back part of `ldrAddr`: it depends only on the base register's type, not on the
    index's variable. -/
theorem ldrAddr_wb {f : Fn} {E : Env} {S : Ty} {s : Arm64.State} {ι : Val}
    (h : Holds f E S s ι) {y : Var} {addr : AddrMode} {base : Arm64.Reg} {e : IExpr}
    {wb : Option IExpr} {ds : List Constr} (ha : ldrAddr S y addr = some (base, e, wb, ds)) :
    WbOk ι base wb (evalAddrMode s addr).2 := by
  unfold WbOk
  have hreg : ∀ {b : Arm64.Reg} {e0 : IExpr}, (src? b).bind S.reg = some e0 →
      HasInt ι (s.readReg64 b) e0 := by
    intro b e0 hb
    cases hq : src? b with
    | none => rw [hq] at hb; cases hb
    | some q =>
      rw [hq, Option.bind_some] at hb
      rw [readReg64_src? hq]; exact h.regs _ (lookup_mem hb)
  cases addr with
  | Offset b off | UnscaledOffset b off =>
    simp only [ldrAddr] at ha
    obtain ⟨e0, he0, he⟩ := Option.map_eq_some_iff.1 ha
    cases he
    simp [evalAddrMode]
  | PreIndex b off =>
    simp only [ldrAddr] at ha
    obtain ⟨e0, he0, he⟩ := Option.map_eq_some_iff.1 ha
    cases he
    simp [evalAddrMode]; exact hasInt_add (hreg he0) (hasInt_toInt ι off)
  | PostIndex b off =>
    simp only [ldrAddr] at ha
    obtain ⟨e0, he0, he⟩ := Option.map_eq_some_iff.1 ha
    cases he
    simp [evalAddrMode]; exact hasInt_add (hreg he0) (hasInt_toInt ι off)
  | RegOffset b ix ext amt =>
    simp only [ldrAddr] at ha
    cases hb : (src? b).bind S.reg <;> cases hi : readTy S ix <;> simp only [hb, hi] at ha
    all_goals try cases ha
    split at ha
    · split at ha
      · cases ha; simp [evalAddrMode]
      · split at ha
        · cases ha; simp [evalAddrMode]
        · split at ha
          · cases ha; simp [evalAddrMode]
          · cases ha
    · cases ha

/-- The base register after an access's write-back has the type `wbTy` gives it. -/
theorem Holds.wb {f : Fn} {E : Env} {S : Ty} {s : Arm64.State} {ι : Val} (h : Holds f E S s ι)
    {base : Arm64.Reg} {wb : Option IExpr} (hq : (src? base).isSome)
    {ev : Option (Arm64.Reg × Word)} (hwb : WbOk ι base wb ev) :
    Holds f E (Fn.wbTy S base wb) (wbState s ev) ι := by
  cases wb with
  | none =>
    cases ev with
    | none => simpa [Fn.wbTy, wbState] using h
    | some _ => exact hwb.elim
  | some e' =>
    cases ev with
    | none => exact hwb.elim
    | some p =>
      obtain ⟨b', nb⟩ := p
      obtain ⟨rfl, hnb⟩ : b' = base ∧ HasInt ι nb e' := hwb
      simp only [wbState]
      have hw1 : ∃ S', A64.write S b' e' = some S' := by
        cases b' with
        | gpr i =>
          obtain ⟨q, hq'⟩ := Option.isSome_iff_exists.1 hq
          exact ⟨_, by simp only [A64.write]; rw [show gpr? (.gpr i) = some q from hq']; rfl⟩
        | sp => exact ⟨_, rfl⟩
        | xzr => simp [src?, gpr?] at hq
      obtain ⟨S', hw1⟩ := hw1
      simp only [Fn.wbTy, hw1, Option.getD_some]
      exact h.write hw1 hnb

theorem and15_eq (v : Word) : (v &&& 0b1111#64).toNat = v.toNat % 16 := by
  rw [BitVec.toNat_and]
  have : (0b1111#64 : Word).toNat = 2 ^ 4 - 1 := rfl
  rw [this, Nat.and_two_pow_sub_one_eq_mod]

/-- `spOk`: an access through sp has sp 16-byte aligned, so upstream's check passes. -/
theorem spOk_aligned {f : Fn} {E : Env} {S : Ty} {s : Arm64.State} {ι : Val}
    (hs : f.sigOk = true) (hE : E.CapsOk f) (h : Holds f E S s ι) {addr : AddrMode}
    {base : Arm64.Reg} (hq : (src? base).isSome) (hbase : addr.baseReg = base)
    (hok : f.spOk S base = true) : checkAddrSPAligned s addr = true := by
  unfold checkAddrSPAligned checkRegSPAligned; rw [hbase]
  cases base with
  | gpr _ => rfl
  | xzr => simp [src?, gpr?] at hq
  | sp =>
    simp only [Fn.spOk] at hok
    cases he : S.reg Reg.sp with
    | none => rw [he] at hok; cases hok
    | some e =>
      rw [he] at hok
      have hd := h.ent hs hE hok
      have hv : HasInt ι (reg s Reg.sp) e := h.regs _ (lookup_mem he)
      have hd' : e.eval ι % 16 = 0 := by simpa [Constr.holds, Constr.eval] using hd
      unfold HasInt at hv
      simp only [State.spAligned, beq_iff_eq]
      apply BitVec.eq_of_toNat_eq
      rw [and15_eq]
      have : reg s Reg.sp = s.sp := rfl
      rw [this] at hv
      simp only [BitVec.toNat_ofNat, Nat.zero_mod]
      have := s.sp.isLt
      omega

theorem writeReg64_pc' (s : Arm64.State) (r : Arm64.Reg) (v : Word) :
    (s.writeReg64 r v).pc = s.pc := by cases r <;> rfl

theorem exec_ldr_x64 (s : Arm64.State) (a : Word) :
    loadVal .W64 (s.mem.readSized .X64 false a) = s.mem.read64 a := rfl

theorem ldrSuccs_sound {f : Fn} {E : Env} {P : Perm} {S : Ty} {s : Arm64.State} {ι : Val} {k : Nat}
    (C : RuleCtx f E P s ι) (h : Holds f E S s ι) (hpc : s.pc = f.pcOf k) {w : RegWidth}
    {sz : MemWidth} {signed : Bool} {rt : Arm64.Reg} {addr : AddrMode} {outs : List (Nat × Ty)}
    (hs : f.ldrSuccs k S w sz signed rt addr = some outs) :
    InstrOk P (.ldr w sz signed rt addr) s ∧
      (exec (.ldr w sz signed rt addr) s).status = .Running ∧
      Lands f E (exec (.ldr w sz signed rt addr) s) ι outs := by
  unfold Fn.ldrSuccs at hs
  cases ha : ldrAddr S (f.freshAt S) addr <;> cases hrt : gpr? rt <;> simp only [ha, hrt] at hs
  all_goals try cases hs
  rename_i t q
  obtain ⟨base, e, wb, ds⟩ := t
  simp only at hs
  split at hs
  rotate_left
  · cases hs
  rename_i hc
  simp only [Bool.and_eq_true, Bool.or_eq_true] at hc
  obtain ⟨⟨⟨hcap, hok⟩, hwr⟩, hcheck⟩ := hc
  -- the index's variable first
  have h0 := C.fresh h (idxVal s addr)
  have C0 := C.congr (setVal_low (S := S) ι (idxVal s addr))
  have hy : setVal ι (f.freshAt S) (idxVal s addr) (f.freshAt S) = idxVal s addr := by simp [setVal]
  obtain ⟨hds, hq, hbase, hea, -⟩ := ldrAddr_sound h0 hy ha
  have h1 := h0.addFacts hds
  have hn : 0 < sz.bytes := by cases sz <;> decide
  have hacc : P.canRead (ea s addr) sz.bytes ∧ s.mem.canRead (ea s addr) sz.bytes = true := by
    rcases hcap with hcap | hcap
    · exact capFor_sound C0 h1 hn hea hcap
    · obtain ⟨a, b, -, -⟩ := stack_access C0 h1 hn hea hcap; exact ⟨a, b⟩
  obtain ⟨hP, hM⟩ := hacc
  have hsp := spOk_aligned C0.sigOk C0.caps h1 hq hbase hok
  have hc' : Lower.checkAccess (.ldr w sz signed rt addr) s.pc false (Lower.accessSize sz signed) addr = true := by
    rw [hpc]
    exact hcheck
  obtain ⟨hallow, hrun⟩ := Lower.checkAccess_sound h.run P hc' hsp hM
    (Nat.mod_one _) hP
  refine ⟨hallow, hrun, ?_⟩
  rw [exec_ldr_eq hsp hM]
  have hwbh := h1.wb hq (ldrAddr_wb h1.dropFacts ha) (ev := (evalAddrMode s addr).2)
  have hpc' : ((wbState s (evalAddrMode s addr).2).writeReg64 rt
          (loadVal w (s.mem.readSized sz signed (evalAddrMode s addr).1))).advancePC.pc =
      s.pc + 4#64 := by
    simp only [State.advancePC]; rw [writeReg64_pc', wbState_pc]
  split at hs
  · -- a slot's value
    rename_i v hv
    obtain ⟨S', hw', rfl⟩ := Option.map_eq_some_iff.1 hs
    split at hv
    rotate_left
    · cases hv
    rename_i hcond
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
    obtain ⟨⟨⟨hst, hsz⟩, hw64⟩, hsg⟩ := hcond
    have hsz' : sz = .X64 := by revert hsz; cases sz <;> decide
    have hw' : w = .W64 := by revert hw64; cases w <;> decide
    subst hsz' hw' hsg
    cases hoff : f.offOf e <;> rw [hoff] at hv <;> simp only [Option.bind_none, Option.bind_some] at hv
    · cases hv
    rename_i c
    obtain ⟨x, hx, hev⟩ := offOf_sound hoff (setVal ι (f.freshAt S) (idxVal s addr))
    obtain ⟨-, -, hwe, -⟩ := stackFor_sound C0 h1 hea hst
    have haddr := slot_addr C0 hx (w := ea s addr) (c := c) (by rw [hwe, hev])
    obtain ⟨-, -, hslot⟩ := h1.slots (c, v) (lookup_mem hv)
    rw [← haddr] at hslot
    refine lands_next hpc hpc' ?_ (setVal_low (S := S) ι (idxVal s addr))
    apply Holds.advancePC
    apply hwbh.write hw'
    rw [exec_ldr_x64]
    exact hslot
  · -- a 4-byte slot's value
    rename_i v _ hv
    split at hv
    rotate_left
    · cases hv
    rename_i hcond
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hcond
    obtain ⟨⟨hst, hsz⟩, hsw⟩ := hcond
    have hsz' : sz = .W32 := by revert hsz; cases sz <;> decide
    subst hsz'
    cases hoff : f.offOf e <;> rw [hoff] at hv <;> simp only [Option.bind_none, Option.bind_some] at hv
    · cases hv
    rename_i c
    obtain ⟨x, hx, hev⟩ := offOf_sound hoff (setVal ι (f.freshAt S) (idxVal s addr))
    obtain ⟨-, -, hwe, -⟩ := stackFor_sound C0 h1 hea hst
    have haddr := slot_addr C0 hx (w := ea s addr) (c := c) (by rw [hwe, hev])
    obtain ⟨-, -, hslot⟩ := h1.slots4 (c, v) (lookup_mem hv)
    rw [← haddr] at hslot
    simp only [ea] at hslot
    generalize hA : (evalAddrMode s addr).1 = A at hslot hpc' ⊢
    generalize hR : s.mem.read32 A = R at hslot
    have hr32 := R.isLt
    have hti := BitVec.toInt_eq_toNat_cond R
    -- the fresh variable: the loaded word's value (signed: as an integer)
    have hm : v.maxVar ≤ (S.addFacts ds).maxVar :=
      Ty.le_maxVar_slot4 (S := S.addFacts ds) (p := (c, v)) (lookup_mem hv)
    have common : ∀ xv : Int,
        (∀ x < f.fresh, setVal (setVal ι (f.freshAt S) (idxVal s addr))
          (f.freshAt (S.addFacts ds)) xv x = ι x) ∧
        v.eval (setVal (setVal ι (f.freshAt S) (idxVal s addr)) (f.freshAt (S.addFacts ds)) xv) =
          v.eval (setVal ι (f.freshAt S) (idxVal s addr)) ∧
        setVal (setVal ι (f.freshAt S) (idxVal s addr)) (f.freshAt (S.addFacts ds)) xv
          (f.freshAt (S.addFacts ds)) = xv := fun xv => by
      refine ⟨fun x hx => by rw [setVal_low (S := S.addFacts ds) _ _ x hx, setVal_low (S := S) ι _ x hx],
        IExpr.eval_congr_max (fun y hy => ?_), by simp [setVal]⟩
      have : y ≠ f.freshAt (S.addFacts ds) := by unfold Fn.freshAt; omega
      simp [setVal, this]
    cases signed with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hs
      obtain ⟨S', hw', rfl⟩ := Option.map_eq_some_iff.1 hs
      obtain ⟨hlow, hvy, hxv⟩ := common R.toNat
      have h' := C0.fresh h1 R.toNat
      have hwbh' := h'.wb hq (ldrAddr_wb h'.dropFacts ha) (ev := (evalAddrMode s addr).2)
      refine lands_next hpc hpc' ?_ hlow
      apply Holds.advancePC
      have hval : (loadVal w (s.mem.readSized .W32 false A)).toNat = R.toNat := by
        rw [← hR]
        have := (s.mem.read32 A).isLt
        cases w <;> simp [loadVal, Memory.readSized, BitVec.toNat_setWidth] <;> omega
      refine hwbh'.write32 hw' (by rw [hxv, hval]) (by rw [hval]; omega) ?_
      rw [hvy, hval]
      omega
    | true =>
      simp only [↓reduceIte] at hs
      obtain ⟨S', hw', rfl⟩ := Option.map_eq_some_iff.1 hs
      obtain ⟨hlow, hvy, hxv⟩ := common R.toInt
      have h' := C0.fresh h1 R.toInt
      have hwbh' := h'.wb hq (ldrAddr_wb h'.dropFacts ha) (ev := (evalAddrMode s addr).2)
      refine lands_next hpc hpc' ?_ hlow
      apply Holds.advancePC
      have hw64 : w = .W64 := by revert hsw; cases w <;> decide
      subst hw64
      have hval : loadVal .W64 (s.mem.readSized .W32 true A) = R.signExtend 64 := by
        rw [← hR]; rfl
      have e1 := BitVec.toInt_signExtend_of_le (v := 64) (x := R) (by decide)
      have e2 := BitVec.toInt_eq_toNat_cond (R.signExtend 64)
      have hy64 := (R.signExtend 64).isLt
      refine (hwbh'.write hw' ?_).addFacts ?_
      · unfold HasInt
        rw [srepT, IExpr.eval_var, hxv, hval, ← e1]
        by_cases hc : 2 * (R.signExtend 64).toNat < 2 ^ 64
        · rw [if_pos hc] at e2; rw [e2]
        · rw [if_neg hc] at e2; rw [e2]; omega
      · intro d hd
        simp only [srepT, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl <;>
          simp only [Constr.holds, Constr.eval, Constr.lt, IExpr.eval_var, IExpr.eval_lit,
            IExpr.eval_sub, IExpr.eval_add, decide_eq_true_eq, hxv, hvy] <;>
          by_cases hc : 2 * R.toNat < 2 ^ 32 <;> simp only [hc, ↓reduceIte] at hti <;> omega
  · obtain ⟨S', hw', rfl⟩ := Option.map_eq_some_iff.1 hs
    have h' := C0.fresh h1 (loadVal w (s.mem.readSized sz signed (evalAddrMode s addr).1)).toNat
    have hwb := ldrAddr_wb h'.dropFacts ha
    have hlow : ∀ x < f.fresh, setVal (setVal ι (f.freshAt S) (idxVal s addr))
        (f.freshAt (S.addFacts ds))
        (loadVal w (s.mem.readSized sz signed (evalAddrMode s addr).1)).toNat x = ι x :=
      fun x hx => by rw [setVal_low (S := S.addFacts ds) _ _ x hx, setVal_low (S := S) ι _ x hx]
    refine lands_next hpc hpc' ?_ hlow
    apply Holds.advancePC
    exact (h'.wb hq hwb).writeBelow hw' (by simp [setVal]) (loadVal_lt _ _ _ _ _)

end NoCompiler.A64
