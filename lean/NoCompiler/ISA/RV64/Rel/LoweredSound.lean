import NoCompiler.ISA.RV64.Rel.Lowered
import NoCompiler.Rel.Checker.Gen.Sound
import NoCompiler.ISA.RV64.Rel.SoundStep

/-!
Soundness of the RV64 symbolic step read off the lowering (`Rel/Lowered.lean`): RV64 as a
machine of the generic relational checker (`mach`), the domain's transfers (`flow_sound`, a
`Generic.Rel.Symbolic.Sound`), and `sym : Gen.Sym mach isa` by `Generic.Rel.sym_sound`. The only
RV64 instruction semantics used directly are the three cases with no lowered successor
(`unimp`, misaligned `jal`/`jalr` constant targets).
-/
namespace NoCompiler.Rel.Lowered

open NoCompiler.Shared
open NoCompiler.RV64.Lower (Opaque Aux view)

/-- RV64, as the generic checker's soundness proof sees it. -/
def mach : Gen.Mach where
  S := State
  step c := Step c Perm.top
  inDom := Shared.Dom.mem
  pc s := s.pc
  live s := s.exit = none
  reg := regN
  nB := 0
  flag _ _ := false
  mem s := s.mem
  setPc s p := s.setPc p
  setPc_pc _ _ _ := rfl
  setPc_live _ _ := Iff.rfl
  setPc_reg _ _ _ := rfl
  setPc_mem _ _ := rfl
  xrep _ _ _ := True
  xw _ _ := 0
  xrep_init _ _ _ _ _ := trivial
  setPc_xrep _ _ _ _ := Iff.rfl
  setPc_xw _ _ _ := rfl
  setPc_xinit _ _ := Iff.rfl
  uf _ _ _ _ := 0

abbrev MS := MState 64 LReg Aux

/-- A domain state represents a micro-operation state of a lowered run. -/
structure Holds (ρ : Env) (q : FlowState) (m : MS) : Prop where
  pc : match q.side.pc with | some p => m.pc = p | none => m.pc = ρ.w 1
  live : m.aux.2.2 = none
  x0 : m.reg (some 0) = 0
  regs : ∀ r : Reg, r.val ≠ 0 → m.reg (some r) = (q.side.regs r.val).W ρ
  slot0 : (q.side.regs 0).W ρ = 0
  mem : m.mem = q.side.mem.M ρ
  tmp : ∀ T, q.tmp = some T → m.reg none = T.W ρ &&& ~~~1
  ret : aligned (ρ.w 1) 4

variable {ρ : Env} {q : FlowState} {m : MS}

theorem atom_sound (h : Holds ρ q m) {e : VExp 64 LReg} {t : Tm} (ht : atom q e = some t) :
    t.W ρ = e.eval m := by
  cases e with
  | lit v =>
    change some (Tm.lit v) = some t at ht
    cases ht; rfl
  | reg r =>
    cases r with
    | none => exact absurd ht (by intro h'; cases h')
    | some r =>
      change some (if r.val = 0 then Tm.lit 0 else q.side.regs r.val) = some t at ht
      cases ht
      by_cases h0 : r.val = 0
      · have : r = 0 := Fin.ext h0
        subst this
        rw [if_pos h0]
        exact h.x0.symm
      · rw [if_neg h0]
        exact (h.regs r h0).symm
  | pc =>
    change q.side.pc.map Tm.lit = some t at ht
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp ht
    have hpc := h.pc
    rw [hp] at hpc
    exact hpc.symm
  | bin => exact absurd ht (by intro h'; cases h')
  | not => exact absurd ht (by intro h'; cases h')
  | zext => exact absurd ht (by intro h'; cases h')
  | sext => exact absurd ht (by intro h'; cases h')
  | flag => exact absurd ht (by intro h'; cases h')

theorem bin2_sound (h : Holds ρ q m) {x y : VExp 64 LReg} {f : Tm → Tm → Tm} {t : Tm}
    (ht : bin2 q x y f = some t) :
    ∃ a b, a.W ρ = x.eval m ∧ b.W ρ = y.eval m ∧ t = f a b := by
  simp only [bin2, Option.bind_eq_some_iff, Option.map_eq_some_iff] at ht
  obtain ⟨a, ha, b, hb, rfl⟩ := ht
  exact ⟨a, b, atom_sound h ha, atom_sound h hb, rfl⟩

theorem binV_eq {e : VExp 64 LReg} {p} (h : binV e = some p) : e = .bin p.1 p.2.1 p.2.2 := by
  cases e <;> simp [binV] at h; subst h; rfl

theorem litV_eq {e : VExp 64 LReg} {v} (h : litV e = some v) : e = .lit v := by
  cases e <;> simp [litV] at h; subst h; rfl

theorem notV_eq {e : VExp 64 LReg} {a} (h : notV e = some a) : e = .not a := by
  cases e <;> simp [notV] at h; subst h; rfl

theorem litOfTm_eq {t : Tm} {v} (h : litOfTm t = some v) : t = .lit v := by
  cases t <;> simp [litOfTm] at h; subst h; rfl

theorem orElse_some {a : Option Tm} {f : Unit → Option Tm} {t : Tm} (h : a.orElse f = some t) :
    a = some t ∨ f () = some t := by
  cases a <;> simp_all [Option.orElse]

theorem shAddW_sound (h : Holds ρ q m) {e : VExp 64 LReg} {t : Tm} (ht : shAddW q e = some t) :
    t.W ρ = e.eval m := by
  simp only [shAddW, Option.bind_eq_some_iff] at ht
  obtain ⟨⟨op, l, y⟩, he, ht⟩ := ht
  have he := binV_eq he
  split at ht
  · simp only [Option.bind_eq_some_iff] at ht
    obtain ⟨⟨op2, x, k⟩, hl, ht⟩ := ht
    have hl := binV_eq hl
    split at ht
    · simp only [Option.bind_eq_some_iff] at ht
      obtain ⟨k', hk, r, hr, ht⟩ := ht
      have hk := litV_eq hk
      obtain ⟨a, b, ha, hb, rfl⟩ := bin2_sound h ht
      (try dsimp only at he); (try dsimp only at ht); (try dsimp only at hk); (try dsimp only at hl); (try dsimp only at hr); (try dsimp only at hn); (try dsimp only at hy); (try dsimp only at hx); (try dsimp only at hp)
      subst_vars
      simp only [shAdd] at hr
      split at hr
      · cases hr; subst_vars; simp [NoCompiler.Rel.nf_W, evalR, VExp.eval, BinOp.eval, ha, hb]
      · split at hr
        · cases hr; subst_vars; simp [NoCompiler.Rel.nf_W, evalR, VExp.eval, BinOp.eval, ha, hb]
        · split at hr
          · cases hr; subst_vars; simp [NoCompiler.Rel.nf_W, evalR, VExp.eval, BinOp.eval, ha, hb]
          · cases hr
    · cases ht
  · cases ht

theorem regShW_sound (h : Holds ρ q m) {e : VExp 64 LReg} {t : Tm} (ht : regShW q e = some t) :
    t.W ρ = e.eval m := by
  simp only [regShW, Option.bind_eq_some_iff] at ht
  obtain ⟨⟨op, x, r⟩, he, rop, hop, ⟨op2, y, k⟩, hr, ht⟩ := ht
  have he := binV_eq he
  have hr := binV_eq hr
  split at ht
  · rename_i hc
    obtain ⟨h1, h2⟩ := hc
    have hk := litV_eq h2
    obtain ⟨a, b, ha, hb, rfl⟩ := bin2_sound h ht
    (try dsimp only at he); (try dsimp only at ht); (try dsimp only at hk); (try dsimp only at hl); (try dsimp only at hr); (try dsimp only at hn); (try dsimp only at hy); (try dsimp only at hx); (try dsimp only at hp)
    subst_vars
    cases op <;> simp [regShift] at hop <;> subst hop <;>
      simp [NoCompiler.Rel.nf_W, evalR, VExp.eval, BinOp.eval, ha, hb,
        NoCompiler.RV64.Lower.and63_toNat, NoCompiler.RV64.Lower.nat_and63]
  · cases ht

theorem notArgW_sound (h : Holds ρ q m) {e : VExp 64 LReg} {t : Tm} (ht : notArgW q e = some t) :
    t.W ρ = e.eval m := by
  simp only [notArgW, Option.bind_eq_some_iff] at ht
  obtain ⟨⟨op, x, r⟩, he, y, hy, ht⟩ := ht
  have he := binV_eq he
  have hy := notV_eq hy
  (try dsimp only at he); (try dsimp only at ht); (try dsimp only at hk); (try dsimp only at hl); (try dsimp only at hr); (try dsimp only at hn); (try dsimp only at hy); (try dsimp only at hx); (try dsimp only at hp)
  subst_vars
  split at ht
  · obtain ⟨a, b, ha, hb, rfl⟩ := bin2_sound h ht
    subst_vars
    simp [NoCompiler.Rel.nf_W, evalR, VExp.eval, BinOp.eval, ha, hb]
  · split at ht
    · obtain ⟨a, b, ha, hb, rfl⟩ := bin2_sound h ht
      subst_vars
      simp [NoCompiler.Rel.nf_W, evalR, VExp.eval, BinOp.eval, ha, hb]
    · cases ht

theorem xnorW_sound (h : Holds ρ q m) {e : VExp 64 LReg} {t : Tm} (ht : xnorW q e = some t) :
    t.W ρ = e.eval m := by
  simp only [xnorW, Option.bind_eq_some_iff] at ht
  obtain ⟨x, hx, ⟨op, a', b'⟩, hp, ht⟩ := ht
  have hx := notV_eq hx
  have hp := binV_eq hp
  (try dsimp only at he); (try dsimp only at ht); (try dsimp only at hk); (try dsimp only at hl); (try dsimp only at hr); (try dsimp only at hn); (try dsimp only at hy); (try dsimp only at hx); (try dsimp only at hp)
  subst_vars
  split at ht
  · obtain ⟨a, b, ha, hb, rfl⟩ := bin2_sound h ht
    subst_vars
    simp [NoCompiler.Rel.nf_W, evalR, VExp.eval, BinOp.eval, ha, hb]
  · cases ht

theorem immW_sound (h : Holds ρ q m) {e : VExp 64 LReg} {t : Tm} (ht : immW q e = some t) :
    t.W ρ = e.eval m := by
  simp only [immW, Option.bind_eq_some_iff] at ht
  obtain ⟨⟨op, x, r⟩, he, sop, hop, n, hn, ht⟩ := ht
  have he := binV_eq he
  have hn := litV_eq hn
  (try dsimp only at he); (try dsimp only at ht); (try dsimp only at hk); (try dsimp only at hl); (try dsimp only at hr); (try dsimp only at hn); (try dsimp only at hy); (try dsimp only at hx); (try dsimp only at hp)
  subst_vars
  split at ht
  · obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp ht
    have ha' := atom_sound h ha
    cases op <;> simp [immShift] at hop <;> subst hop <;>
      simp [NoCompiler.Rel.nf_W, evalSh, VExp.eval, BinOp.eval, ha']
  · cases ht

theorem ringW_sound (h : Holds ρ q m) {e : VExp 64 LReg} {t : Tm} (ht : ringW q e = some t) :
    t.W ρ = e.eval m := by
  simp only [ringW, Option.bind_eq_some_iff] at ht
  obtain ⟨⟨op, x, y⟩, he, rop, hop, ht⟩ := ht
  have he := binV_eq he
  obtain ⟨a, b, ha, hb, rfl⟩ := bin2_sound h ht
  (try dsimp only at he); (try dsimp only at ht); (try dsimp only at hk); (try dsimp only at hl); (try dsimp only at hr); (try dsimp only at hn); (try dsimp only at hy); (try dsimp only at hx); (try dsimp only at hp)
  subst_vars
  cases op <;> simp [ringOp] at hop <;> subst hop <;>
    simp [NoCompiler.Rel.nf_W, evalR, VExp.eval, BinOp.eval, ha, hb]

theorem word_sound (h : Holds ρ q m) {e : VExp 64 LReg} {t : Tm} (ht : word q e = some t) :
    t.W ρ = e.eval m := by
  unfold word at ht
  rcases orElse_some ht with hw | ht
  · exact shAddW_sound h hw
  rcases orElse_some ht with hw | ht
  · exact regShW_sound h hw
  rcases orElse_some ht with hw | ht
  · exact notArgW_sound h hw
  rcases orElse_some ht with hw | ht
  · exact xnorW_sound h hw
  rcases orElse_some ht with hw | ht
  · exact immW_sound h hw
  rcases orElse_some ht with hw | ht
  · exact ringW_sound h hw
  · exact atom_sound h ht

theorem branchOp_sound {c : CExp 64 LReg} {op : BrOp} {a b : VExp 64 LReg}
    (h : branchOp c = some (op, a, b)) : c.eval m = evalBr op (a.eval m) (b.eval m) := by
  unfold branchOp at h
  split at h <;> cases h <;> simp [CExp.eval, evalBr, bne]

theorem cond_sound (h : Holds ρ q m) {c : CExp 64 LReg} {v : Generic.Rel.Cond Tm}
    (hc : flowCond q c = some v) :
    (match v with | .known b => b | .term test => test.B ρ) = c.eval m := by
  simp only [flowCond, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc
  obtain ⟨⟨op, x, y⟩, hb, t, ht, rfl⟩ := hc
  obtain ⟨a, b, ha, hb', rfl⟩ := bin2_sound h ht
  simp [NoCompiler.Rel.nf_B, branchOp_sound hb, ha, hb']

theorem mapM_sound (h : Holds ρ q m) :
    ∀ {srcs : List LReg} {args : List Tm}, srcs.mapM (fun s => atom q (.reg s)) = some args →
      args.map (·.W ρ) = srcs.map m.reg
  | [], args, hs => by simp at hs; subst hs; rfl
  | s :: srcs, args, hs => by
    cases ha : atom q (.reg s) with
    | none => simp [List.mapM_cons, ha] at hs
    | some a =>
      cases hr : srcs.mapM (fun s => atom q (.reg s)) with
      | none => simp [List.mapM_cons, ha, hr] at hs
      | some as =>
        simp [List.mapM_cons, ha, hr] at hs
        subst hs
        have := atom_sound h ha
        simp only [VExp.eval] at this
        simp only [List.map_cons, this, mapM_sound h hr]

theorem opTm_sound {x : Opaque} {args : List Tm} {t : Tm} (ht : opTm x args = some t) :
    t.W ρ = x.eval (args.map (·.W ρ)) := by
  unfold opTm at ht
  split at ht <;> cases ht <;>
    simp [NoCompiler.Rel.nf_W, Opaque.eval, evalI_iopR, sext32_add]

/-! ### The transfers -/

theorem Holds.set (h : Holds ρ q m) {r : Reg} (hr : r.val ≠ 0) {t : Tm} {v : Word}
    (hv : t.W ρ = v) : Holds ρ (setSide q (Gen.set q.side r.val t)) (m.setReg (some r) v) where
  pc := h.pc
  live := h.live
  x0 := by
    have : (0 : Reg) ≠ r := fun e => hr (e ▸ rfl)
    simp [MState.setReg, this, h.x0]
  regs r' hr' := by
    by_cases e : r' = r
    · subst e; simp [MState.setReg, setSide, Gen.set, hv]
    · have : r'.val ≠ r.val := fun h' => e (Fin.ext h')
      simp [MState.setReg, setSide, Gen.set, e, this, h.regs r' hr']
  slot0 := by
    have : (0 : Nat) ≠ r.val := fun e => hr e.symm
    simp [setSide, Gen.set, this, h.slot0]
  mem := h.mem
  tmp T hT := by simpa [MState.setReg] using h.tmp T hT
  ret := h.ret

theorem Holds.clear (h : Holds ρ q m) (v : Word) :
    Holds ρ { q with tmp := none } (m.setReg none v) where
  pc := h.pc
  live := h.live
  x0 := by simpa [MState.setReg] using h.x0
  regs r hr := by simpa [MState.setReg] using h.regs r hr
  slot0 := h.slot0
  mem := h.mem
  tmp _ hT := by cases hT
  ret := h.ret

theorem okJump_sound (h : Holds ρ q m) {T : Tm} (hok : okJump T = true) :
    (T.W ρ &&& ~~~1) &&& 3 = 0 := by
  cases T with
  | var i =>
    simp only [okJump, beq_iff_eq] at hok
    subst hok
    simp only [Tm.W_var]
    rw [and_not_one_of_aligned h.ret]
    exact (NoCompiler.RV64.Lower.and3_eq_zero _).mpr h.ret
  | lit w =>
    simp only [okJump, beq_iff_eq] at hok
    simpa using hok
  | _ => simp [okJump] at hok

theorem alignedT_sound (h : Holds ρ q m) {t : VExp 64 LReg} (ht : alignedT q t = true) :
    t.eval m &&& 3 = 0 := by
  unfold alignedT at ht
  split at ht
  · subst_vars
    cases hq : q.tmp with
    | none => simp [hq] at ht
    | some T =>
      rw [hq] at ht
      simp only [VExp.eval, h.tmp T hq]
      exact okJump_sound h (by simpa using ht)
  · cases hv : (word q t).bind litOfTm with
    | none => simp [hv] at ht
    | some v =>
      rw [hv] at ht
      obtain ⟨T, hw, hT⟩ := Option.bind_eq_some_iff.mp hv
      have hT := litOfTm_eq hT
      subst hT
      have := word_sound h hw
      simp only [Tm.W_lit] at this
      rw [← this]
      simpa using ht

theorem guardOk_sound (h : Holds ρ q m) {c : CExp 64 LReg} (hc : guardOk q c = true) :
    c.eval m = true := by
  cases c with
  | eq l r =>
    simp only [guardOk] at hc
    cases hl : binV l with
    | none => simp [hl] at hc
    | some p =>
      obtain ⟨op, t, k⟩ := p
      rw [hl] at hc
      have hl := binV_eq hl
      simp only [Option.any_some, Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨⟨⟨rfl, hk⟩, hr⟩, ha⟩ := hc
      have hk := litV_eq hk
      have hr := litV_eq hr
      dsimp only at hl
      subst hl hk hr
      simpa [CExp.eval, VExp.eval, BinOp.eval] using alignedT_sound h ha
  | _ => simp [guardOk] at hc

theorem jumpOf_sound (h : Holds ρ q m) {e : VExp 64 LReg} {o : Option Word}
    (hj : jumpOf q e = some o) :
    match o with | some p => e.eval m = p | none => e.eval m = ρ.w 1 := by
  unfold jumpOf at hj
  split at hj
  · subst_vars
    obtain ⟨T, hq, hT⟩ := Option.bind_eq_some_iff.mp hj
    have ht := h.tmp T hq
    cases T with
    | var i =>
      simp only [tmpJump] at hT
      split at hT
      · cases hT
        subst_vars
        simp only [VExp.eval, ht, Tm.W_var]
        exact and_not_one_of_aligned h.ret
      · cases hT
    | lit w =>
      simp only [tmpJump, Option.some.injEq] at hT
      subst hT
      simp [VExp.eval, ht]
    | _ => simp [tmpJump] at hT
  · obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp hj
    obtain ⟨T, hw, hT⟩ := Option.bind_eq_some_iff.mp hv
    have hT := litOfTm_eq hT
    subst hT
    have := word_sound h hw
    simp only [Tm.W_lit] at this
    exact this.symm

theorem Holds.setPc (h : Holds ρ q m) {e : VExp 64 LReg} {o : Option Word}
    (hj : jumpOf q e = some o) :
    Holds ρ (setSide q { q.side with pc := o }) { m with pc := e.eval m } where
  pc := by
    have := jumpOf_sound h hj
    cases o <;> simpa [setSide] using this
  live := h.live
  x0 := h.x0
  regs := h.regs
  slot0 := h.slot0
  mem := h.mem
  tmp := h.tmp
  ret := h.ret

theorem flow_sound {ld : LdOp → Tm → Tm → Tm}
    (hld : ∀ op m a, (ld op m a).eval ρ = (Tm.ld op m a).eval ρ) :
    @Generic.Rel.Symbolic.Sound 64 LReg Opaque Aux Tm FlowState RV64.Lower.isa.decR (flow ld)
      RV64.Lower.sem (fun c => c.B ρ) (Holds ρ) where
  step := by
    intro q q' op m t es h hs hm
    change flowStep ld q op = some q' at hs
    cases op with
    | setReg d e =>
      simp only [MOp.step, Prod.mk.injEq, Out.ok.injEq] at hm
      obtain ⟨rfl, -⟩ := hm
      cases d with
      | none =>
        change tmpSet q e = some q' at hs
        unfold tmpSet at hs
        split at hs
        · cases hs; exact h.clear _
        · obtain ⟨⟨op, ea, mk⟩, he, hs⟩ := Option.bind_eq_some_iff.mp hs
          have he := binV_eq he
          split at hs
          · rename_i hc
            obtain ⟨h1, h2⟩ := hc
            have hk := litV_eq h2
            obtain ⟨T, hT, rfl⟩ := Option.map_eq_some_iff.mp hs
            (try dsimp only at he); (try dsimp only at ht); (try dsimp only at hk); (try dsimp only at hl); (try dsimp only at hr); (try dsimp only at hn); (try dsimp only at hy); (try dsimp only at hx); (try dsimp only at hp)
            subst_vars
            refine { (h.clear _) with tmp := ?_ }
            intro T' hT'
            cases hT'
            simp [MState.setReg, VExp.eval, BinOp.eval, word_sound h hT]
          · cases hs
      | some r =>
        change (if r.val = 0 then none else (word q e).map fun t =>
          setSide q (Gen.set q.side r.val t)) = some q' at hs
        split at hs
        · cases hs
        · obtain ⟨T, hT, rfl⟩ := Option.map_eq_some_iff.mp hs
          exact h.set (by assumption) (word_sound h hT)
    | load d acc a =>
      simp only [MOp.step] at hm
      split at hm
      · simp only [Prod.mk.injEq, Out.ok.injEq] at hm
        obtain ⟨rfl, -⟩ := hm
        cases d with
        | none => cases hs; exact h.clear _
        | some r =>
          change (if r.val = 0 then none else (word q a).bind fun A =>
            (Generic.Rel.loadTerm ld acc q.side.mem A).map fun v =>
              setSide q (Gen.set q.side r.val v)) = some q' at hs
          split at hs
          · cases hs
          · obtain ⟨A, hA, hs⟩ := Option.bind_eq_some_iff.mp hs
            obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp hs
            refine h.set (by assumption) ?_
            rw [Generic.Rel.loadTerm_sound hld hv, word_sound h hA, ← h.mem]
      · cases hm
    | store acc a e =>
      simp only [MOp.step] at hm
      split at hm
      · simp only [Prod.mk.injEq, Out.ok.injEq] at hm
        obtain ⟨rfl, -⟩ := hm
        change ((word q a).bind fun A => (word q e).map fun V =>
          setSide q { q.side with mem := .st acc.bytes q.side.mem A V }) = some q' at hs
        simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hs
        obtain ⟨A, hA, V, hV, rfl⟩ := hs
        exact { pc := h.pc, live := h.live, x0 := h.x0, regs := h.regs, slot0 := h.slot0,
                mem := by simp [setSide, h.mem, word_sound h hA, word_sound h hV]
                tmp := h.tmp, ret := h.ret }
      · cases hm
    | guard c =>
      change (if guardOk q c then some q else none) = some q' at hs
      split at hs
      · cases hs
        simp only [MOp.step] at hm
        split at hm
        · simp only [Prod.mk.injEq, Out.ok.injEq] at hm
          exact hm.1 ▸ h
        · cases hm
      · cases hs
    | setPc e =>
      simp only [MOp.step, Prod.mk.injEq, Out.ok.injEq] at hm
      obtain ⟨rfl, -⟩ := hm
      change ((jumpOf q e).map fun o => setSide q { q.side with pc := o }) = some q' at hs
      obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.mp hs
      exact h.setPc ho
    | «opaque» x ds srcs =>
      change opStep q x ds srcs = some q' at hs
      unfold opStep at hs
      split at hs
      · split at hs
        · cases hs
        · obtain ⟨args, hargs, hs⟩ := Option.bind_eq_some_iff.mp hs
          obtain ⟨T, hT, rfl⟩ := Option.map_eq_some_iff.mp hs
          simp only [MOp.step, Prod.mk.injEq, Out.ok.injEq] at hm
          obtain ⟨rfl, -⟩ := hm
          have hv := opTm_sound (ρ := ρ) hT
          rw [mapM_sound h hargs] at hv
          have := h.set (by assumption) hv
          exact { pc := this.pc, live := this.live, x0 := this.x0, regs := this.regs,
                  slot0 := this.slot0, mem := this.mem, tmp := this.tmp, ret := this.ret }
      · cases hs
    | _ => cases hs
  cond := by
    intro q c v m h hc
    have := cond_sound h hc
    cases v <;> exact this

/-! ### The machine -/

theorem holds_init {σ : Side} {s : State} (hrep : Gen.Rep mach 1 ρ σ s)
    (hret : aligned (ρ.w 1) 4) : Holds ρ { side := σ } (view s) where
  pc := hrep.1
  live := hrep.2.1
  x0 := by simp [view, State.reg]
  regs r hr := by
    have := hrep.2.2.1 r.val r.isLt
    simpa [mach, regN, Gen.get, view] using this
  slot0 := by
    have := hrep.2.2.1 0 (by decide)
    simpa [mach, regN, Gen.get, State.reg] using this.symm
  mem := hrep.2.2.2.2.1
  tmp _ hT := by cases hT
  ret := hret

theorem rep_of_holds {q : FlowState} {t : State} (h : Holds ρ q (view t)) :
    Gen.Rep mach 1 ρ q.side t := by
  refine ⟨h.pc, h.live, ?_, ?_, h.mem, trivial⟩
  · intro r hr
    by_cases h0 : r = 0
    · subst h0
      simpa [mach, regN, Gen.get, State.reg] using h.slot0.symm
    · have := h.regs ⟨r, hr⟩ h0
      simpa [mach, regN, Gen.get, view, hr] using this
  · intro k hk; exact absurd hk (Nat.not_lt_zero _)

theorem get_W {σ : Side} {s : State} (hrep : Gen.Rep mach 1 ρ σ s) (r : Reg) :
    (σ.get r).W ρ = s.reg r := by
  by_cases h0 : r.val = 0
  · have : r = 0 := Fin.ext h0
    subst this; simp [Side.get, State.reg]
  · have := hrep.2.2.1 r.val r.isLt
    simp only [Side.get, h0, ↓reduceIte]
    simpa [mach, regN, Gen.get] using this.symm

theorem lowered_sound {ld : LdOp → Tm → Tm → Tm}
    (hld : ∀ op m a, (ld op m a).eval ρ = (Tm.ld op m a).eval ρ)
    {σ : Side} {s s' : State} {i : Instr} (hrep : Gen.Rep mach 1 ρ σ s)
    (hret : aligned (ρ.w 1) 4) (hx : exec i s = some s') :
    Gen.Covers mach 1 ρ s' (lowered ld i σ) :=
  Generic.Rel.Result.covers_finish mach (post := fun q => Holds ρ q (view s'))
    (fun hq hf => Option.some.inj hf ▸ rep_of_holds hq)
    (Generic.Rel.sym_sound RV64.Lower.isa (flow ld) (flow_sound hld) 16
      (holds_init hrep hret) hx)

theorem stepL_sound {ld : LdOp → Tm → Tm → Tm}
    (hld : ∀ op m a, (ld op m a).eval ρ = (Tm.ld op m a).eval ρ)
    {σ : Side} {s s' : State} {p : Word} {i : Instr} (hrep : Gen.Rep mach 1 ρ σ s)
    (hsp : s.pc = p) (hret : aligned (ρ.w 1) 4) (hx : exec i s = some s') :
    Gen.Covers mach 1 ρ s' (stepL ld p i σ) := by
  cases i
  case unimp => simp [exec_unimp] at hx
  case ecall => simp [exec_ecall] at hx
  case jal rd off =>
    simp only [stepL]
    split
    · exact lowered_sound hld hrep hret hx
    · rename_i hal
      simp [exec, jumpTo, hsp, hal] at hx
  case jalr rd rs1 off =>
    simp only [stepL]
    split
    · rename_i t hnf
      split
      · exact lowered_sound hld hrep hret hx
      · rename_i hal
        have ht := congrArg (Tm.W ρ) hnf
        simp only [NoCompiler.Rel.nf_W, Tm.W_rop, Tm.W_lit, evalR, get_W hrep] at ht
        subst ht
        simp only [exec, jumpTo, if_neg hal] at hx
        cases hx
    · exact lowered_sound hld hrep hret hx
  all_goals exact lowered_sound hld hrep hret hx

/-- The RV64 symbolic step read off the lowering represents the machine's steps. -/
theorem sym : Gen.Sym mach isa where
  ra_lt := by decide
  sp_lt := by decide
  inDom_iff D p := by simp [isa, mach]
  cutOk_sound _ _ _ _ _ _ _ _ := ⟨trivial, trivial⟩
  sound c ld ρ σ s s' p hld hrep hpc hret _ hstep := by
    have hsp : s.pc = p := by
      have := hrep.1
      rw [hpc] at this
      exact this
    show Gen.Covers mach 1 ρ s' (symL c ld p σ)
    cases hstep with
    | exec _ hi _ hx =>
      rw [hsp] at hi
      simp only [symL, hi]
      exact stepL_sound hld hrep hsp hret hx
    | sys _ hi _ _ =>
      rw [hsp] at hi
      simp only [symL, hi, stepL]
      trivial

end NoCompiler.Rel.Lowered
