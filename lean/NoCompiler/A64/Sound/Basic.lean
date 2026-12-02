import NoCompiler.A64.Lemmas
import NoCompiler.Core.Rank
import NoCompiler.Typed.Sound.Inv
import NoCompiler.Typed.Sound.Congr

/-
The invariant of a checked AArch64 function at a point (`Holds`), and what carries it: the
entailment procedure, fresh variables, register writes, and subtyping along an edge.
-/
namespace NoCompiler.A64
open NoCompiler.Typed

/-- The flags an add or subtract of `wa` and `wb` sets, at the flags' width. -/
def flagsOf (fl : Flags) (wa wb : Word) : Arm64.PState :=
  if fl.w32 then
    (Arm64.AddWithCarry32 (wa.setWidth 32)
      (if fl.sub then ~~~(wb.setWidth 32) else wb.setWidth 32) fl.sub).2
  else (Arm64.AddWithCarry64 wa (if fl.sub then ~~~wb else wb) fl.sub).2

/-- The flags are those of `a − b` (or `a + b`) for words of the types `a`, `b`. -/
def FlagsOk (ι : Val) : Option Flags → Arm64.State → Prop
  | none, _ => True
  | some fl, s => ∃ wa wb : Word, HasInt ι wa fl.a ∧ HasInt ι wb fl.b ∧ s.pstate = flagsOf fl wa wb

/-- What a run fixes: the token meanings and footprints, the entry state and its valuation. -/
structure Env where
  T : TokEnv
  F : TokFp
  s0 : Arm64.State
  ι0 : Val
  /-- The permission of the run (the signature's, at the entry). -/
  P0 : Perm

/-- `m'` keeps `m`'s permissions and adds no `lazyFree`. -/
def MemMono (m m' : Arm64.Memory) : Prop :=
  (∀ a, m'.perm a = m.perm a) ∧ (∀ a, m'.isLazyFree a = true → m.isLazyFree a = true)

theorem MemMono.refl (m : Arm64.Memory) : MemMono m m := ⟨fun _ => rfl, fun _ h => h⟩

theorem MemMono.trans {m m' m'' : Arm64.Memory} (h : MemMono m m') (h' : MemMono m' m'') :
    MemMono m m'' :=
  ⟨fun a => (h'.1 a).trans (h.1 a), fun a ha => h.2 a (h'.2 a ha)⟩


/-- What the memory keeps from the entry: every byte readable or writable on entry still is
    (upstream's stores change no permission; they only clear `lazyFree`, which `canRead`
    asks to be clear), and the capabilities are valid in it. -/
structure MemOk (f : Fn) (E : Env) (m : Arm64.Memory) : Prop where
  rd : ∀ a, E.s0.mem.canRead a 1 = true → m.canRead a 1 = true
  wr : ∀ a, E.s0.mem.canWrite a 1 = true → m.canWrite a 1 = true
  caps : ∀ c ∈ f.caps, c.cap.valid E.T E.ι0 E.F (fun a => m.read8 a)
  /-- No permission changed, no byte became lazily freed. -/
  mono : MemMono E.s0.mem m
  /-- Only bytes the run's permission may write changed. -/
  frame : ∀ x, ¬ E.P0.writable x → m.read8 x = E.s0.mem.read8 x

/-- The type `S` describes state `s` under valuation `ι`. -/
structure Holds (f : Fn) (E : Env) (S : Ty) (s : Arm64.State) (ι : Val) : Prop where
  regs : ∀ p ∈ S.regs, HasInt ι (reg s p.1) p.2
  facts : ∀ p ∈ S.facts, p.holds ι
  flags : FlagsOk ι S.flags s
  prot : ∀ x ∈ f.protectedVars, ι x = E.ι0 x
  mem : MemOk f E s.mem
  /-- The low halves of v8 to v15 not marked in the type as on entry (AAPCS64's callee-saved
      vector state). -/
  vregs : ∀ i : Nat, 8 ≤ i → i < 16 → i ∉ S.vdirty → (s.vregs.read (BitVec.ofNat 5 i)).truncate 64 =
    (E.s0.vregs.read (BitVec.ofNat 5 i)).truncate 64
  /-- The stack slots: inside the stack region, the word there has the slot's type. -/
  slots : ∀ p ∈ S.slots, -(f.sig.stack : Int) ≤ p.1 ∧ p.1 + 8 ≤ 0 ∧
    HasInt ι (s.mem.read64 (reg E.s0 Reg.sp + BitVec.ofInt 64 p.1)) p.2
  /-- The 4-byte slots: inside the stack region, the word there is the slot's type modulo 2^32. -/
  slots4 : ∀ p ∈ S.slots4, -(f.sig.stack : Int) ≤ p.1 ∧ p.1 + 4 ≤ 0 ∧
    ((s.mem.read32 (reg E.s0 Reg.sp + BitVec.ofInt 64 p.1)).toNat : Int) % 2 ^ 32 =
      p.2.eval ι % 2 ^ 32
  run : s.status = .Running

/-- The capabilities are valid on entry. -/
def Env.CapsOk (f : Fn) (E : Env) : Prop := ∀ c ∈ f.caps, c.cap.valid E.T E.ι0 E.F (mem E.s0)

/-! ### Capabilities depend only on the variables they mention -/

def capVars (c : Cap) : List Var :=
  c.guard.vars ++ match c.kind with
    | .bytes b => b.base.vars ++ b.len.vars ++ b.fields.flatMap (·.ty.vars)
    | .token _ => []

theorem cap_congr {T : TokEnv} {ι ι' : Val} {F : TokFp} {c : Cap}
    (h : ∀ x ∈ capVars c, ι x = ι' x) :
    (∀ x, c.fp ι F x ↔ c.fp ι' F x) ∧ (∀ m, c.valid T ι F m ↔ c.valid T ι' F m) := by
  have hg : c.guard.eval ι = c.guard.eval ι' :=
    Constr.eval_congr _ (fun x hx => h x (List.mem_append_left _ hx))
  cases hk : c.kind with
  | token t =>
    refine ⟨fun x => ?_, fun m => ?_⟩
    · simp [Cap.fp, Cap.regions, hk, hg]
    · simp [Cap.valid, hk, Constr.holds, hg]
  | bytes b =>
    have hv : ∀ x, x ∈ b.base.vars ++ b.len.vars ++ b.fields.flatMap (·.ty.vars) → ι x = ι' x := by
      intro x hx; apply h; unfold capVars; rw [hk]; exact List.mem_append_right _ hx
    have hb := IExpr.eval_congr b.base (fun x hx => hv x (by simp [hx]))
    have hl := IExpr.eval_congr b.len (fun x hx => hv x (by simp [hx]))
    have hf : ∀ fd ∈ b.fields, fd.ty.eval ι = fd.ty.eval ι' := fun fd hfd =>
      IExpr.eval_congr _ (fun x hx => hv x (by
        simp only [List.mem_append, List.mem_flatMap]; exact .inr ⟨fd, hfd, hx⟩))
    refine ⟨fun x => ?_, fun m => ?_⟩
    · simp [Cap.fp, Cap.regions, hk, hg, BytesCap.region, hb, hl]
    · simp only [Cap.valid, hk, Constr.holds, hg, hb, hl]
      constructor
      · intro hv hg'
        obtain ⟨a, b', c', d, u⟩ := hv hg'
        refine ⟨a, b', c', fun fd hfd => ?_, fun hh => by simpa [BytesCap.region, hb, hl] using u hh⟩
        exact field_holds_congr hb hl (hf fd hfd) (d fd hfd)
      · intro hv hg'
        obtain ⟨a, b', c', d, u⟩ := hv hg'
        refine ⟨a, b', c', fun fd hfd => ?_, fun hh => by simpa [BytesCap.region, hb, hl] using u hh⟩
        exact field_holds_congr hb.symm hl.symm (hf fd hfd).symm (d fd hfd)

/-! ### The structural conditions, unpacked -/

theorem sigOk_spec {f : Fn} (h : f.sigOk = true) :
    (∀ t ∈ f.sig.take, (∃ x, t.kind = .bytes x) ∧ ∀ y ∈ capVars t, y ∈ f.sig.params) ∧
    (∀ c ∈ f.sig.give, c.guard = .tt ∧ ∃ x, c.kind = .bytes x ∧ x.fields = [] ∧ x.heap = false ∧
      ∀ y ∈ x.base.vars ++ x.len.vars, y ∈ f.sig.params ∨ y ∈ f.sig.outVars) ∧
    (∀ b ∈ f.sig.borrow, ∃ x, b.cap.kind = .bytes x ∧ b.outFields = x.fields ∧
      ∀ y ∈ capVars b.cap, y ∈ f.sig.params) ∧
    (∀ p ∈ f.sig.inRegs, ∀ y ∈ p.2.vars, y ∈ f.sig.params) ∧
    (∀ y ∈ f.sig.pre.vars, y ∈ f.sig.params) ∧
    (∀ p ∈ f.sig.outRegs, ∀ y ∈ p.2.vars, y ∈ f.sig.params ∨ y ∈ f.sig.outVars) ∧
    (∀ y ∈ f.sig.post.vars, y ∈ f.sig.params ∨ y ∈ f.sig.outVars) ∧
    (∀ y ∈ f.sig.outVars, y ∉ f.sig.params) := by
  unfold Fn.sigOk at h
  simp only [Bool.and_eq_true, List.isEmpty_iff, Bool.not_eq_true', List.all_eq_true,
    List.contains_iff_mem, Bool.or_eq_true, decide_eq_true_eq, and_assoc] at h
  obtain ⟨ht, hg, hb, hi, hpre, ho, hpost, -, hov⟩ := h
  refine ⟨fun t htm => ?_, fun c hc => ?_, fun b hbm => ?_, hi, hpre, ho, hpost, fun y hy => ?_⟩
  · have := ht t htm
    split at this
    · rename_i x hx
      refine ⟨⟨x, hx⟩, fun y hy => ?_⟩
      unfold capVars at hy; rw [hx] at hy
      simp only [List.all_eq_true, List.contains_iff_mem] at this
      exact this y (by simpa using hy)
    · simp at this
  · have := hg c hc
    simp only [beq_iff_eq] at this
    obtain ⟨hgd, hk⟩ := this
    refine ⟨hgd, ?_⟩
    split at hk
    · rename_i x hx
      simp only [Bool.and_eq_true, List.isEmpty_iff, Bool.not_eq_true', List.all_eq_true,
        Bool.or_eq_true, List.contains_iff_mem] at hk
      obtain ⟨⟨hf, hh⟩, hv⟩ := hk
      exact ⟨x, hx, hf, hh, fun y hy => hv y hy⟩
    · simp at hk
  · have := hb b hbm
    split at this
    · rename_i x hx
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.contains_iff_mem] at this
      refine ⟨x, hx, this.1, fun y hy => this.2 y ?_⟩
      unfold capVars at hy; rw [hx] at hy; simpa using hy
    · simp at this
  · have := hov y hy; simpa using this

theorem caps_cap (f : Fn) : f.caps.map (·.cap) = f.sig.entryCaps := by
  unfold Fn.caps
  rw [List.map_map]
  exact List.zipIdx_map_fst 0 _

theorem caps_mem {f : Fn} : ∀ c ∈ f.caps, c.cap ∈ f.sig.entryCaps := by
  intro c hc
  rw [← caps_cap f]
  exact List.mem_map_of_mem hc

/-- The entry capabilities mention only parameters. -/
theorem entryCaps_params {f : Fn} (h : f.sigOk = true) :
    ∀ c ∈ f.sig.entryCaps, ∀ y ∈ capVars c, y ∈ f.sig.params := by
  obtain ⟨ht, -, hb, -⟩ := sigOk_spec h
  intro c hc y hy
  rcases List.mem_append.1 hc with hc | hc
  · obtain ⟨b, hbm, rfl⟩ := List.mem_map.1 hc
    exact (hb b hbm).choose_spec.2.2 y hy
  · exact (ht c hc).2 y hy

theorem structOk_spec {f : Fn} (h : f.structOk = true) :
    f.sigOk = true ∧ f.regVar.map (·.1) = keptRegs ∧ f.protectedVars.Nodup ∧
    (∀ x ∈ f.protectedVars, x < f.fresh) ∧ (∀ y ∈ f.sig.outVars, y ∉ f.protectedVars) ∧
    (∀ L ∈ f.loops, f.pos L.head ≤ f.pos L.last ∧ L.last < f.size ∧ ∀ x ∈ L.meas.vars, x < f.fresh) ∧
    f.loops.Pairwise (fun K L => f.pos K.head < f.pos L.head ∧
      (f.pos K.last < f.pos L.head ∨ f.pos L.last ≤ f.pos K.last)) ∧
    f.entry.toNat % 4 = 0 ∧ 4 * f.size < 2 ^ 64 := by
  unfold Fn.structOk at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true,
    List.contains_iff_mem, Bool.not_eq_true', and_assoc] at h
  obtain ⟨hs, hr, hn, hp, ho, -, hl, hpw, he, hsz⟩ := h
  refine ⟨hs, hr, by simpa using hn, hp, fun y hy => by simpa using ho y hy, fun L hL => ?_, hpw, he, hsz⟩
  have := hl L hL
  exact ⟨this.1, this.2.2.1, this.2.2.2.2⟩

/-- A point's position in τ is a position: τ is empty or a permutation of the points. -/
theorem pos_lt {f : Fn} (h : f.structOk = true) {k : Nat} (hk : k < f.size) : f.pos k < f.size := by
  unfold Fn.structOk at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true,
    List.contains_iff_mem, Bool.not_eq_true', and_assoc] at h
  obtain ⟨-, -, -, -, -, ht, -⟩ := h
  unfold Fn.pos
  split
  · exact hk
  · rename_i hne
    simp only [Bool.or_eq_true, List.isEmpty_iff, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
      List.mem_range, List.contains_iff_mem] at ht
    rcases ht with ht | ⟨hl, hall⟩
    · exact absurd ht hne
    · rw [← hl]; exact List.idxOf_lt_length_of_mem (hall k hk)

/-- The capabilities mention only parameters. -/
theorem capVars_params {f : Fn} (h : f.sigOk = true) :
    ∀ c ∈ f.caps, ∀ y ∈ capVars c.cap, y ∈ f.sig.params :=
  fun c hc => entryCaps_params h c.cap (caps_mem c hc)

theorem param_protected {f : Fn} {x : Var} (h : x ∈ f.sig.params) : x ∈ f.protectedVars :=
  List.mem_append_left _ (List.mem_append_left _ h)

/-! ### Using the invariant -/

namespace Holds
variable {f : Fn} {E : Env} {S : Ty} {s : Arm64.State} {ι : Val}

theorem caps (hs : f.sigOk = true) (hE : E.CapsOk f) (h : Holds f E S s ι) :
    ∀ c ∈ f.caps, c.cap.valid E.T ι E.F (A64.mem s) := by
  intro c hc
  exact ((cap_congr (fun y hy => (h.prot y (param_protected (capVars_params hs c hc y hy))).symm)).2 _).1
    (h.mem.caps c hc)

theorem hyps (hs : f.sigOk = true) (hE : E.CapsOk f) (h : Holds f E S s ι) :
    ∀ p ∈ (f.sty S).hyps, p.holds ι :=
  STy.hyps_holds (m := A64.mem s) (T := E.T) (F := E.F) h.facts (h.caps hs hE)

theorem ent (hs : f.sigOk = true) (hE : E.CapsOk f) (h : Holds f E S s ι) {ψ : Constr}
    (he : f.ent S ψ = true) : ψ.holds ι :=
  STy.ent_sound he (h.hyps hs hE)

theorem entEqMod (hs : f.sigOk = true) (hE : E.CapsOk f) (h : Holds f E S s ι) {a b : IExpr}
    (he : f.entEqMod S a b = true) : (a.eval ι - b.eval ι) % 2 ^ 64 = 0 :=
  STy.entEqMod_sound he (h.hyps hs hE)

end Holds

/-! ### Fresh variables -/

theorem foldr_max_le' {α : Type} (g : α → Nat) {l : List α} {a : α} (h : a ∈ l) :
    g a ≤ l.foldr (fun p m => max (g p) m) 0 := foldr_max_le g l a h

theorem Ty.le_maxVar_reg {S : Ty} {p : Reg × IExpr} (hp : p ∈ S.regs) : p.2.maxVar ≤ S.maxVar := by
  unfold Ty.maxVar; have := foldr_max_le' (fun p : Reg × IExpr => p.2.maxVar) hp; omega

theorem Ty.le_maxVar_fact {S : Ty} {p : Constr} (hp : p ∈ S.facts) : p.maxVar ≤ S.maxVar := by
  unfold Ty.maxVar; have := foldr_max_le' Constr.maxVar hp; omega

theorem Ty.le_maxVar_slot {S : Ty} {p : Int × IExpr} (hp : p ∈ S.slots) :
    p.2.maxVar ≤ S.maxVar := by
  unfold Ty.maxVar; have := foldr_max_le' (fun p : Int × IExpr => p.2.maxVar) hp; omega

theorem Ty.le_maxVar_slot4 {S : Ty} {p : Int × IExpr} (hp : p ∈ S.slots4) :
    p.2.maxVar ≤ S.maxVar := by
  unfold Ty.maxVar; have := foldr_max_le' (fun p : Int × IExpr => p.2.maxVar) hp; omega

theorem Ty.le_maxVar_flags {S : Ty} {fl : Flags} (h : S.flags = some fl) :
    fl.a.maxVar ≤ S.maxVar ∧ fl.b.maxVar ≤ S.maxVar := by
  unfold Ty.maxVar; simp only [h, Ty.flagsMaxVar]; omega

/-- `ι` with `x` set to `v`. -/
def setVal (ι : Val) (x : Var) (v : Int) : Val := fun y => if y = x then v else ι y

theorem FlagsOk.congr {ι ι' : Val} {fl : Option Flags} {s : Arm64.State}
    (hc : ∀ fl' : Flags, fl = some fl' → fl'.a.eval ι = fl'.a.eval ι' ∧ fl'.b.eval ι = fl'.b.eval ι')
    (h : FlagsOk ι fl s) : FlagsOk ι' fl s := by
  cases fl with
  | none => trivial
  | some fl =>
    obtain ⟨wa, wb, ha, hb, hp⟩ := h
    have := hc fl rfl
    exact ⟨wa, wb, ha.of_eq this.1, hb.of_eq this.2, hp⟩

/-- The invariant ignores a variable above the type's and below none of the protected ones. -/
theorem Holds.fresh {f : Fn} {E : Env} {S : Ty} {s : Arm64.State} {ι : Val} (h : Holds f E S s ι)
    {x : Var} (hx : S.maxVar < x) (hxf : f.fresh ≤ x) (hpf : ∀ y ∈ f.protectedVars, y < f.fresh)
    (v : Int) : Holds f E S s (setVal ι x v) := by
  have hle : ∀ e : IExpr, e.maxVar ≤ S.maxVar → e.eval ι = e.eval (setVal ι x v) := fun e he =>
    IExpr.eval_congr_max (fun y hy => by
      have : y ≠ x := by omega
      simp [setVal, this])
  refine ⟨fun p hp' => (h.regs p hp').of_eq (hle _ (Ty.le_maxVar_reg hp')),
    fun p hp' => ?_, ?_, fun y hy => ?_, h.mem, h.vregs,
    fun p hp' => ⟨(h.slots p hp').1, (h.slots p hp').2.1,
      (h.slots p hp').2.2.of_eq (hle _ (Ty.le_maxVar_slot hp'))⟩,
    fun p hp' => ⟨(h.slots4 p hp').1, (h.slots4 p hp').2.1,
      by rw [(h.slots4 p hp').2.2, hle _ (Ty.le_maxVar_slot4 hp')]⟩, h.run⟩
  · exact (Constr.holds_congr (fun y hy => by
      have := Ty.le_maxVar_fact hp'
      have : y ≠ x := by omega
      simp [setVal, this])).1 (h.facts p hp')
  · refine FlagsOk.congr (fun fl hfl => ?_) h.flags
    have := Ty.le_maxVar_flags hfl
    exact ⟨hle _ this.1, hle _ this.2⟩
  · have : y ≠ x := Nat.ne_of_lt (Nat.lt_of_lt_of_le (hpf y hy) hxf)
    simp only [setVal, this, ↓reduceIte]; exact h.prot y hy

theorem setVal_hasInt (ι : Val) (x : Var) (w : Word) : HasInt (setVal ι x w.toNat) w (.var x) := by
  simp [HasInt, setVal]

theorem setVal_word_facts (ι : Val) (x : Var) (w : Word) :
    ∀ p ∈ [Constr.le (.lit 0) (.var x), .lt (.var x) (.lit (2 ^ 64))], p.holds (setVal ι x w.toNat) := by
  have := w.isLt
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;>
    simp [Constr.holds, Constr.eval, Constr.lt, setVal, IExpr.eval, IExpr.var, IExpr.lit, IExpr.add] <;> omega

/-! ### Register writes -/

theorem Holds.setReg {f : Fn} {E : Env} {S : Ty} {s s' : Arm64.State} {ι : Val}
    (h : Holds f E S s ι) {q : Reg} {e : IExpr} (hv : HasInt ι (reg s' q) e)
    (ho : ∀ r, r ≠ q → reg s' r = reg s r) (hfl : FlagsOk ι S.flags s')
    (hm : s'.mem = s.mem) (hvr : s'.vregs = s.vregs)
    (hrun : s'.status = .Running) : Holds f E (S.setReg q e) s' ι := by
  refine ⟨fun p hp => ?_, h.facts, hfl, h.prot, hm ▸ h.mem, by rw [hvr]; exact h.vregs, by rw [hm]; exact h.slots,
    by rw [hm]; exact h.slots4, hrun⟩
  simp only [Ty.setReg, List.mem_cons, List.mem_filter, bne_iff_ne, ne_eq] at hp
  rcases hp with rfl | ⟨hp, hne⟩
  · exact hv
  · rw [ho _ hne]; exact h.regs p hp

theorem Holds.addFacts {f : Fn} {E : Env} {S : Ty} {s : Arm64.State} {ι : Val}
    (h : Holds f E S s ι) {ps : List Constr} (hp : ∀ p ∈ ps, p.holds ι) :
    Holds f E (S.addFacts ps) s ι :=
  ⟨h.regs, fun p hm => by
    rcases List.mem_append.1 hm with hm | hm
    · exact hp p hm
    · exact h.facts p hm, h.flags, h.prot, h.mem, h.vregs, h.slots, h.slots4, h.run⟩

theorem Holds.setFlags {f : Fn} {E : Env} {S : Ty} {s : Arm64.State} {ι : Val}
    (h : Holds f E S s ι) {fl : Option Flags} (hf : FlagsOk ι fl s) :
    Holds f E { S with flags := fl } s ι :=
  ⟨h.regs, h.facts, hf, h.prot, h.mem, h.vregs, h.slots, h.slots4, h.run⟩

/-! ### Subtyping and edges -/

theorem flagsSub_sound {f : Fn} {E : Env} {S : Ty} {s : Arm64.State} {ι : Val}
    (hs : f.sigOk = true) (hE : E.CapsOk f) (h : Holds f E S s ι) {θ : Subst} {fl' : Option Flags}
    (hsub : f.flagsSub S θ S.flags fl' = true) : FlagsOk (IExpr.upd ι θ) fl' s := by
  have hfl := h.flags
  unfold Fn.flagsSub at hsub
  split at hsub
  · trivial
  · rename_i fl fl'' hS
    simp only [Bool.and_eq_true, beq_iff_eq] at hsub
    obtain ⟨⟨⟨hsb, hw⟩, ha⟩, hb⟩ := hsub
    rw [hS] at hfl
    obtain ⟨wa, wb, hwa, hwb, hp⟩ := hfl
    refine ⟨wa, wb, hwa.congr' ?_, hwb.congr' ?_, by rw [hp]; unfold flagsOf; rw [hsb, hw]⟩
    · have := h.entEqMod hs hE ha; simpa using this
    · have := h.entEqMod hs hE hb; simpa using this
  · simp at hsub

theorem sub_sound {f : Fn} {E : Env} {S S' : Ty} {s : Arm64.State} {ι : Val}
    (hs : f.sigOk = true) (hE : E.CapsOk f) (h : Holds f E S s ι) {θ : Subst}
    (hθ : ∀ p ∈ θ, p.1 ∉ f.protectedVars) (hsub : f.sub S θ S' = true) :
    Holds f E S' s (IExpr.upd ι θ) := by
  unfold Fn.sub at hsub
  simp only [Bool.and_eq_true, List.all_eq_true] at hsub
  obtain ⟨⟨⟨⟨⟨hf, hr⟩, hfl⟩, hsl⟩, hsl4⟩, hvd⟩ := hsub
  refine ⟨fun p hp => ?_, fun p hp => ?_, flagsSub_sound hs hE h hfl, fun x hx => ?_,
    h.mem, fun i h1 h2 hi => h.vregs i h1 h2 (fun hm => hi (by simpa using hvd i hm)),
    fun p hp => ?_, fun p hp => ?_, h.run⟩
  · have := hr p hp
    split at this
    · rename_i e he
      have hv := h.regs _ (lookup_mem he)
      exact hv.congr' (by have := h.entEqMod hs hE this; simpa using this)
    · cases this
  · have := h.ent hs hE (hf p hp)
    simpa [Constr.holds] using this
  · rw [upd_of_not_mem (fun p hp e => hθ p hp (e ▸ hx))]; exact h.prot x hx
  · have := hsl p hp
    split at this
    · rename_i e he
      obtain ⟨h1, h2, hv⟩ := h.slots _ (lookup_mem he)
      exact ⟨h1, h2, hv.congr' (by have := h.entEqMod hs hE this; simpa using this)⟩
    · cases this
  · have := hsl4 p hp
    split at this
    · rename_i e he
      obtain ⟨h1, h2, hv⟩ := h.slots4 _ (lookup_mem he)
      have hd := h.ent hs hE this
      refine ⟨h1, h2, ?_⟩
      have hd' : (e.eval ι - p.2.eval (IExpr.upd ι θ)) % 4294967296 = 0 := by
        simpa [Constr.holds, Constr.eval] using hd
      simp only at hv
      rw [hv]
      omega
    · cases this

/-- The loops as `Core.Span`s, for the rank. -/
def Fn.spans (f : Fn) : List (Core.Span Val) :=
  f.loops.map fun L => ⟨f.pos L.head, f.pos L.last, L.meas.eval⟩

theorem loopAt_some {f : Fn} {k : Nat} {L : Loop} (h : f.loopAt k = some L) : L ∈ f.loops ∧ L.head = k := by
  unfold Fn.loopAt at h
  have := List.find?_some h
  exact ⟨List.mem_of_find?_eq_some h, by simpa using this⟩

/-- An edge carries the invariant to its target's recorded type, and gives what the rank needs:
    a forward edge keeps the measure of every loop holding both ends, a backward edge goes to the
    head of a loop holding its source and lowers that loop's (non-negative) measure. -/
theorem edgeOk_sound {f : Fn} {E : Env} {S S' : Ty} {s : Arm64.State} {ι : Val}
    (hs : f.sigOk = true) (hE : E.CapsOk f) (h : Holds f E S s ι) {k : Option Nat} {k' : Nat}
    {θ : Subst} (he : f.edgeOk k S S' k' θ = true) :
    k' < f.size ∧ Holds f E S' s (IExpr.upd ι θ) ∧
    (∀ k₀, k = some k₀ → ∀ K ∈ f.spans, K.Inside (f.pos k₀) → K.Inside (f.pos k') →
      (f.pos k₀ < f.pos k' ∨ K.head ≠ f.pos k') → K.meas (IExpr.upd ι θ) = K.meas ι) ∧
    (f.sig.isPartial = false → ∀ k₀, k = some k₀ → f.pos k' ≤ f.pos k₀ → ∃ K ∈ f.spans,
      K.head = f.pos k' ∧ K.Inside (f.pos k₀) ∧ 0 ≤ K.meas ι ∧ K.meas (IExpr.upd ι θ) < K.meas ι) := by
  unfold Fn.edgeOk at he
  simp only [Bool.or_eq_true] at he
  rcases he with he | he
  rotate_left
  · -- a contradictory type: no state has it
    simp only [Bool.and_eq_true] at he
    have := h.ent hs hE he.2
    simp [Constr.holds, Constr.eval] at this
  unfold Fn.edgeOk0 at he
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at he
  obtain ⟨⟨⟨hk', hθ⟩, hsub⟩, hback⟩ := he
  have hθp : ∀ p ∈ θ, p.1 ∉ f.protectedVars := fun p hp => by
    have := (hθ p hp); simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_iff_mem] at this
    simpa using this.1
  refine ⟨hk', sub_sound hs hE h hθp hsub, fun k₀ hk₀ K hK hin hin' hlt => ?_,
    fun hpp k₀ hk₀ hle => ?_⟩
  · subst hk₀
    obtain ⟨L, hL, rfl⟩ := List.mem_map.1 hK
    simp only [Core.Span.Inside] at hin hin'
    apply IExpr.eval_congr
    intro x hx
    apply upd_of_not_mem
    intro p hp e
    have := (hθ p hp)
    simp only [Bool.and_eq_true, List.all_eq_true] at this
    have h2 := this.2 L hL
    have hik : f.inLoop L k₀ = true := by simp [Fn.inLoop]; omega
    have hik' : f.inLoop L k' = true := by simp [Fn.inLoop]; omega
    have hnb : (decide (f.pos k' ≤ f.pos k₀) && L.head == k') = false := by
      rcases hlt with hlt | hlt
      · simp; omega
      · simp; intro _ e; exact hlt (by rw [e])
    simp only [hnb, hik, hik', Bool.not_false, Bool.and_self, Bool.not_true,
      Bool.false_or, Bool.not_eq_true'] at h2
    have hc := List.contains_iff_mem.2 (e ▸ hx)
    rw [h2] at hc; cases hc
  · subst hk₀
    have hb : decide (f.pos k' ≤ f.pos k₀) = true := by simpa using hle
    simp only [hb, hpp, Bool.not_false, Bool.and_true, Bool.and_self, and_self, ↓reduceIte,
      Bool.true_and] at hback
    split at hback
    · rename_i L k₁ hL hk₁
      cases hk₁
      simp only [Bool.and_eq_true] at hback
      obtain ⟨⟨hin, h0⟩, hlt⟩ := hback
      obtain ⟨hLm, hLh⟩ := loopAt_some hL
      have h0' := h.ent hs hE h0
      have hlt' := h.ent hs hE hlt
      simp only [Constr.holds, Constr.eval, Constr.lt, decide_eq_true_eq, IExpr.eval_lit,
        IExpr.eval_add, IExpr.eval_subst] at h0' hlt'
      simp only [Fn.inLoop, Bool.and_eq_true, decide_eq_true_eq] at hin
      exact ⟨⟨f.pos L.head, f.pos L.last, L.meas.eval⟩, List.mem_map.2 ⟨L, hLm, rfl⟩,
        by rw [hLh], hin, h0', by
        simp only; omega⟩
    · cases hback

theorem edge_sound {f : Fn} {E : Env} {S : Ty} {s : Arm64.State} {ι : Val}
    (hs : f.sigOk = true) (hE : E.CapsOk f) (h : Holds f E S s ι) {k : Option Nat} {k' : Nat}
    (he : f.edge k S k' = true) : ∃ S' θ, f.tyAt k' = some S' ∧ f.edgeOk k S S' k' θ = true := by
  unfold Fn.edge at he
  split at he
  · simp only [Bool.and_eq_true] at he
    have := h.ent hs hE he.2
    simp [Constr.holds, Constr.eval] at this
  · rename_i S' hS'
    exact ⟨S', _, hS', he⟩

/-! ### Marking the vector registers -/

/-- Marking a vector register only weakens the type. -/
theorem Holds.markV {f : Fn} {E : Env} {S : Ty} {s : Arm64.State} {ι : Val}
    (h : Holds f E S s ι) (j : BitVec 5) : Holds f E (S.markV j) s ι := by
  unfold Ty.markV
  split
  · exact ⟨h.regs, h.facts, h.flags, h.prot, h.mem,
      fun i h1 h2 hi => h.vregs i h1 h2 (fun hm => hi (List.mem_cons_of_mem _ hm)),
      h.slots, h.slots4, h.run⟩
  · exact h

/-- A register of v8 to v15 not marked after marking `j` is not `j`. -/
theorem markV_ne {S : Ty} {j : BitVec 5} {i : Nat} (h1 : 8 ≤ i) (h2 : i < 16)
    (hi : i ∉ (S.markV j).vdirty) : BitVec.ofNat 5 i ≠ j := by
  intro e
  have hj : j.toNat = i := by rw [← e]; simp; omega
  unfold Ty.markV at hi
  rw [if_pos (by omega)] at hi
  exact hi (by simp [hj])

theorem markV_vdirty {S : Ty} {j : BitVec 5} {i : Nat} (hi : i ∉ (S.markV j).vdirty) :
    i ∉ S.vdirty := by
  unfold Ty.markV at hi
  split at hi
  · exact fun hm => hi (List.mem_cons_of_mem _ hm)
  · exact hi

end NoCompiler.A64
