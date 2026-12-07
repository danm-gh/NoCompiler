import NoCompiler.Generic.Typed
import NoCompiler.ISA.AArch64.Lemmas
import NoCompiler.ISA.AArch64.Rel.Lemmas
import NoCompiler.Generic.TypedSlots
import NoCompiler.Core.Rank
import NoCompiler.Typed.Checker.Soundness.Inv
import NoCompiler.Typed.Checker.Soundness.Congr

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

/-- The capabilities of `Ty.own` under the current token footprints `F` (they change at calls
    that borrow a token): valid in memory `m`, apart from each other and from the static ones
    where either is written, inside the run's permission and outside the stack, inside the
    function's pool (what it may give back or return in a token), byte ranges without fields;
    and the allocator's units of the entry that miss the pool and the stack are still units
    (the signature's Q5). -/
structure OwnOk (f : Fn) (E : Env) (own : List HCap) (m : Arm64.Memory) (ι : Val) (F : TokFp) : Prop where
  valid : ∀ c ∈ own, c.cap.valid E.T ι F (fun a => m.read8 a)
  sep : ∀ c ∈ own, ∀ d ∈ own, c.id ≠ d.id → c.cap.exclusive = true →
    ∀ x, c.cap.fp ι F x → ¬ d.cap.fp ι F x
  apart : ∀ c ∈ own, ∀ d ∈ f.caps, (c.cap.exclusive = true ∨ d.cap.exclusive = true) →
    ∀ x, c.cap.fp ι F x → ¬ d.cap.fp E.ι0 E.F x
  ids : (own.map (·.id)).Nodup ∧ ∀ c ∈ own, ∀ d ∈ f.caps, c.id ≠ d.id
  perm : ∀ c ∈ own, ∀ x, c.cap.fp ι F x →
    E.P0.readable x ∧ (c.cap.exclusive = true → E.P0.writable x)
  stack : ∀ c ∈ own, ∀ x, c.cap.fp ι F x → ¬ (Spec.stackRegion E.s0 f.sig.stack).mem x
  pool : ∀ c ∈ own, ∀ x, c.cap.fp ι F x → f.sig.pool E.ι0 E.F x
  units : ∀ r, (E.T heapTok).unit (E.F heapTok) r →
    (∀ x, r.mem x → ¬ f.sig.pool E.ι0 E.F x ∧ ¬ (Spec.stackRegion E.s0 f.sig.stack).mem x) →
    (E.T heapTok).unit (F heapTok) r
  nofields : ∀ c ∈ own, ∀ b, c.cap.kind = .bytes b → b.fields = []
  excl : ∀ c ∈ own, c.cap.exclusive = true

/-- The 8-byte stack slots hold in memory `m` (M6: the shared `Generic.Typed.SlotsHold`). -/
abbrev SlotsOk (f : Fn) (E : Env) (ι : Val) (m : Arm64.Memory) (sl : List (Int × IExpr)) : Prop :=
  Generic.Typed.SlotsHold 64 8 1 f.sig.stack (reg E.s0 Reg.sp) (fun a => m.read8 a) sl ι

/-- The 4-byte stack slots hold in memory `m` (their values modulo `2^32`). -/
abbrev Slots4Ok (f : Fn) (E : Env) (ι : Val) (m : Arm64.Memory) (sl : List (Int × IExpr)) : Prop :=
  Generic.Typed.SlotsHold 64 4 1 f.sig.stack (reg E.s0 Reg.sp) (fun a => m.read8 a) sl ι

theorem slotVal8 {m : Arm64.Memory} {a : Word} {e : IExpr} {ι : Val} :
    Generic.Typed.SlotVal 8 (fun x => m.read8 x) a e ι ↔ HasInt ι (m.read64 a) e := by
  unfold Generic.Typed.SlotVal HasInt
  rw [show Shared.readLE (fun x => m.read8 x) a 8 = (m.read64 a).toNat from Rel.readLE_view8 m a]

theorem slotVal4 {m : Arm64.Memory} {a : Word} {e : IExpr} {ι : Val} :
    Generic.Typed.SlotVal 4 (fun x => m.read8 x) a e ι ↔
      ((m.read32 a).toNat : Int) % 2 ^ 32 = e.eval ι % 2 ^ 32 := by
  unfold Generic.Typed.SlotVal
  rw [show Shared.readLE (fun x => m.read8 x) a 4 = (m.read32 a).toNat from Rel.readLE_view4 m a]

theorem SlotsOk.of {f : Fn} {E : Env} {ι : Val} {m : Arm64.Memory} {sl : List (Int × IExpr)}
    (h : ∀ p ∈ sl, -(f.sig.stack : Int) ≤ p.1 ∧ p.1 + 8 ≤ 0 ∧
      HasInt ι (m.read64 (reg E.s0 Reg.sp + BitVec.ofInt 64 p.1)) p.2) : SlotsOk f E ι m sl :=
  fun p hp => ⟨(h p hp).1, (h p hp).2.1, Int.emod_one _, slotVal8.mpr (h p hp).2.2⟩

theorem Slots4Ok.of {f : Fn} {E : Env} {ι : Val} {m : Arm64.Memory} {sl : List (Int × IExpr)}
    (h : ∀ p ∈ sl, -(f.sig.stack : Int) ≤ p.1 ∧ p.1 + 4 ≤ 0 ∧
      ((m.read32 (reg E.s0 Reg.sp + BitVec.ofInt 64 p.1)).toNat : Int) % 2 ^ 32 = p.2.eval ι % 2 ^ 32) :
    Slots4Ok f E ι m sl :=
  fun p hp => ⟨(h p hp).1, (h p hp).2.1, Int.emod_one _, slotVal4.mpr (h p hp).2.2⟩

/-- The type `S` describes state `s` under valuation `ι`. -/
structure Holds (f : Fn) (E : Env) (S : Ty) (s : Arm64.State) (ι : Val) : Prop where
  regs : Generic.Typed.RegsHold S.regs (reg s) ι
  facts : Generic.Typed.FactsHold S.facts ι
  flags : FlagsOk ι S.flags s
  prot : ∀ x ∈ f.protectedVars, ι x = E.ι0 x
  mem : MemOk f E s.mem
  /-- The low halves of v8 to v15 not marked in the type as on entry (AAPCS64's callee-saved
      vector state). -/
  vregs : ∀ i : Nat, 8 ≤ i → i < 16 → i ∉ S.vdirty → (s.vregs.read (BitVec.ofNat 5 i)).truncate 64 =
    (E.s0.vregs.read (BitVec.ofNat 5 i)).truncate 64
  /-- The stack slots: inside the stack region, the word there has the slot's type. -/
  slots : SlotsOk f E ι s.mem S.slots
  /-- The 4-byte slots: inside the stack region, the word there is the slot's type modulo 2^32. -/
  slots4 : Slots4Ok f E ι s.mem S.slots4
  run : s.status = .Running
  /-- The capabilities beyond the static ones, under some current token footprints. -/
  own : ∃ F, OwnOk f E S.own s.mem ι F

/-- The capabilities are valid on entry. -/
def Env.CapsOk (f : Fn) (E : Env) : Prop := ∀ c ∈ f.caps, c.cap.valid E.T E.ι0 E.F (mem E.s0)

/-! ### Capabilities depend only on the variables they mention -/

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

theorem exitCap_eq {b : Borrow} {x : BytesCap} (hk : b.cap.kind = .bytes x)
    (hf : b.outFields = x.fields) : b.exitCap = b.cap := by
  unfold Borrow.exitCap
  rw [hk]
  simp only [hf]
  cases hc : b.cap
  simp only [hc] at hk
  subst hk
  rfl

theorem exitCap_tok {b : Borrow} {t : String} (hk : b.cap.kind = .token t) : b.exitCap = b.cap := by
  unfold Borrow.exitCap; rw [hk]

theorem sigOk_spec {f : Fn} (h : f.sigOk = true) :
    (∀ t ∈ f.sig.take, (∃ x, t.kind = .bytes x ∧ (x.heap = true → x.fields = [] ∧ x.mode = .rw)) ∧
      ∀ y ∈ capVars t, y ∈ f.sig.params) ∧
    (∀ c ∈ f.sig.give, c.guard = .tt ∧ ∃ x, c.kind = .bytes x ∧ x.fields = [] ∧ x.heap = false ∧
      ∀ y ∈ x.base.vars ++ x.len.vars, y ∈ f.sig.params ∨ y ∈ f.sig.outVars) ∧
    (∀ b ∈ f.sig.borrow, b.exitCap = b.cap ∧ (∀ y ∈ capVars b.cap, y ∈ f.sig.params) ∧
      ((∃ x, b.cap.kind = .bytes x ∧ x.heap = false) ∨
        (∃ t, b.cap.kind = .token t ∧ b.cap.guard = .tt))) ∧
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
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.isEmpty_iff,
        List.all_eq_true, List.contains_iff_mem] at this
      refine ⟨⟨x, hx, fun hh => this.1.elim (fun h1 => by simp [h1] at hh) fun h1 => ⟨h1.1, by simpa using h1.2⟩⟩,
        fun y hy => ?_⟩
      unfold capVars at hy; rw [hx] at hy
      exact this.2 y (by simpa using hy)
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
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.all_eq_true,
        List.contains_iff_mem] at this
      obtain ⟨⟨hh, hf⟩, hv⟩ := this
      refine ⟨exitCap_eq hx hf, fun y hy => hv y ?_, .inl ⟨x, hx, hh⟩⟩
      unfold capVars at hy; rw [hx] at hy; simpa using hy
    · rename_i t hx
      simp only [beq_iff_eq] at this
      refine ⟨exitCap_tok hx, fun y hy => ?_, .inr ⟨t, hx, this⟩⟩
      unfold capVars at hy; rw [hx, this] at hy; simp [Constr.vars] at hy
  · have := hov y hy; simpa using this

theorem caps_mem {f : Fn} : ∀ c ∈ f.caps, c.cap ∈ f.sig.entryCaps := by
  intro c hc
  unfold Fn.caps at hc
  obtain ⟨⟨c', i⟩, hz, rfl⟩ := List.mem_map.1 hc
  have hz := (List.mem_filter.1 hz).1
  obtain ⟨-, hi, he⟩ := List.mem_zipIdx hz
  rw [he]; exact List.getElem_mem _


theorem caps_idx {f : Fn} {c : HCap} (hc : c ∈ f.caps) : ∃ i, ∃ hi : i < f.sig.entryCaps.length,
    c.id = i ∧ c.cap = f.sig.entryCaps[i] ∧ Fn.isStatic f.sig.entryCaps[i] = true := by
  unfold Fn.caps at hc
  obtain ⟨⟨c', i⟩, hm, rfl⟩ := List.mem_map.1 hc
  obtain ⟨hm, hs⟩ := List.mem_filter.1 hm
  obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 hm)
  exact ⟨i, hi, rfl, he.symm, by rw [he]; exact hs⟩

theorem ownInit_idx {f : Fn} {c : HCap} (hc : c ∈ f.ownInit) : ∃ i, ∃ hi : i < f.sig.entryCaps.length,
    c.id = i ∧ c.cap = f.sig.entryCaps[i] ∧ Fn.isStatic f.sig.entryCaps[i] = false := by
  unfold Fn.ownInit at hc
  obtain ⟨⟨c', i⟩, hm, rfl⟩ := List.mem_map.1 hc
  obtain ⟨hm, hs⟩ := List.mem_filter.1 hm
  obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 hm)
  exact ⟨i, hi, rfl, he.symm, by rw [he]; simpa using hs⟩

theorem zipIdx_filter_nodup {α : Type} (l : List α) (p : α × Nat → Bool) :
    ((l.zipIdx.filter p).map Prod.snd).Nodup := by
  have h := (List.filter_sublist (l := l.zipIdx) (p := p)).map Prod.snd
  rw [List.zipIdx_map_snd] at h
  exact (List.nodup_range' ..).sublist h

theorem ownInit_ids (f : Fn) : (f.ownInit.map (·.id)).Nodup := by
  unfold Fn.ownInit
  rw [List.map_map]
  exact zipIdx_filter_nodup _ _

theorem caps_ids_nodup (f : Fn) : (f.caps.map (·.id)).Nodup := by
  unfold Fn.caps
  rw [List.map_map]
  exact zipIdx_filter_nodup _ _
theorem caps_static {f : Fn} {c : HCap} (hc : c ∈ f.caps) : Fn.isStatic c.cap = true := by
  unfold Fn.caps at hc
  obtain ⟨⟨c', i⟩, hz, rfl⟩ := List.mem_map.1 hc
  exact (List.mem_filter.1 hz).2

/-- A static capability's meaning does not depend on the token footprints. -/
theorem static_fp {c : Cap} (hc : Fn.isStatic c = true) (ι : Val) (F F' : TokFp) (x : Word) :
    c.fp ι F x ↔ c.fp ι F' x := by
  unfold Fn.isStatic at hc
  split at hc
  · rename_i b hk; simp [Cap.fp, Cap.regions, hk]
  · cases hc

theorem static_valid {c : Cap} (hc : Fn.isStatic c = true) (T : TokEnv) (ι : Val) (F F' : TokFp)
    (m : Word → Byte) : c.valid T ι F m ↔ c.valid T ι F' m := by
  unfold Fn.isStatic at hc
  split at hc
  · rename_i b hk
    simp only [Bool.not_eq_true'] at hc
    simp [Cap.valid, hk, hc]
  · cases hc

/-- The entry capabilities mention only parameters. -/
theorem entryCaps_params {f : Fn} (h : f.sigOk = true) :
    ∀ c ∈ f.sig.entryCaps, ∀ y ∈ capVars c, y ∈ f.sig.params := by
  obtain ⟨ht, -, hb, -⟩ := sigOk_spec h
  intro c hc y hy
  rcases List.mem_append.1 hc with hc | hc
  · obtain ⟨b, hbm, rfl⟩ := List.mem_map.1 hc
    exact (hb b hbm).2.1 y hy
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
  obtain ⟨hs, hr, hn, hp, ho, -, hl, hpw, he, hsz, -⟩ := h
  refine ⟨hs, hr, by simpa using hn, hp, fun y hy => by simpa using ho y hy, fun L hL => ?_, hpw, he, hsz⟩
  have := hl L hL
  exact ⟨this.1, this.2.2.1, this.2.2.2.2⟩

/-- A callee that may exit makes the caller one that may (`structOk`'s last conjunct). -/
theorem structOk_exits {f : Fn} (h : f.structOk = true) {p : Word × Typed.Sig} (hp : p ∈ f.callees)
    (hg : p.2.exits.Allows) : f.sig.exits.Allows := by
  unfold Fn.structOk at h
  simp only [Bool.and_eq_true] at h
  have := List.all_eq_true.mp h.2 p hp
  simp only [Bool.or_eq_true, beq_iff_eq] at this
  rcases this with h1 | h1
  · rw [h1] at hg; exact hg.elim
  · rw [h1]; trivial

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
    ∀ p ∈ (f.sty S).hyps, p.holds ι := by
  obtain ⟨F, ho⟩ := h.own
  refine STy.hyps_holds (m := A64.mem s) (T := E.T) (F := F) h.facts (fun c hc => ?_)
  rcases List.mem_append.1 hc with hc | hc
  · exact (static_valid (caps_static hc) _ _ _ _ _).1 (h.caps hs hE c hc)
  · exact ho.valid c hc

theorem hypsS (hs : f.sigOk = true) (hE : E.CapsOk f) (h : Holds f E S s ι) :
    ∀ p ∈ (f.styS S).hyps, p.holds ι :=
  STy.hyps_holds (m := A64.mem s) (T := E.T) (F := E.F) h.facts (h.caps hs hE)

theorem entS (hs : f.sigOk = true) (hE : E.CapsOk f) (h : Holds f E S s ι) {ψ : Constr}
    (he : (f.styS S).ent ψ = true) : ψ.holds ι :=
  STy.ent_sound he (h.hypsS hs hE)

theorem ent (hs : f.sigOk = true) (hE : E.CapsOk f) (h : Holds f E S s ι) {ψ : Constr}
    (he : f.ent S ψ = true) : ψ.holds ι :=
  STy.ent_sound he (h.hyps hs hE)

theorem entEqMod (hs : f.sigOk = true) (hE : E.CapsOk f) (h : Holds f E S s ι) {a b : IExpr}
    (he : f.entEqMod S a b = true) : (a.eval ι - b.eval ι) % 2 ^ 64 = 0 :=
  STy.entEqMod_sound he (h.hyps hs hE)

end Holds

/-! ### Fresh variables -/

theorem Ty.le_maxVar_reg {S : Ty} {p : Reg × IExpr} (hp : p ∈ S.regs) : p.2.maxVar ≤ S.maxVar := by
  unfold Ty.maxVar; have := Typed.foldr_max_le (fun p : Reg × IExpr => p.2.maxVar) _ _ hp; omega

theorem Ty.le_maxVar_fact {S : Ty} {p : Constr} (hp : p ∈ S.facts) : p.maxVar ≤ S.maxVar := by
  unfold Ty.maxVar; have := Typed.foldr_max_le Constr.maxVar _ _ hp; omega

theorem Ty.le_maxVar_slot {S : Ty} {p : Int × IExpr} (hp : p ∈ S.slots) :
    p.2.maxVar ≤ S.maxVar := by
  unfold Ty.maxVar; have := Typed.foldr_max_le (fun p : Int × IExpr => p.2.maxVar) _ _ hp; omega

theorem Ty.le_maxVar_slot4 {S : Ty} {p : Int × IExpr} (hp : p ∈ S.slots4) :
    p.2.maxVar ≤ S.maxVar := by
  unfold Ty.maxVar; have := Typed.foldr_max_le (fun p : Int × IExpr => p.2.maxVar) _ _ hp; omega


theorem Ty.le_maxVar_own {S : Ty} {c : HCap} (hc : c ∈ S.own) : STy.capMaxVar c ≤ S.maxVar := by
  unfold Ty.maxVar; have := Typed.foldr_max_le (fun c : HCap => STy.capMaxVar c) _ _ hc; omega

theorem capVars_le {c : HCap} {x : Var} (hx : x ∈ capVars c.cap) : x ≤ STy.capMaxVar c := by
  have hg : c.cap.guard.maxVar ≤ STy.capMaxVar c := by
    unfold STy.capMaxVar; exact Nat.le_max_left _ _
  unfold capVars at hx
  rcases List.mem_append.1 hx with hx | hx
  · exact Nat.le_trans (Constr.le_maxVar hx) hg
  · split at hx
    · rename_i b hk
      rw [STy.capMaxVar_bytes hk]
      simp only [List.mem_append, List.mem_flatMap] at hx
      rcases hx with (hx | hx) | ⟨fd, hfd, hx⟩
      · have := IExpr.le_maxVar hx
        exact Nat.le_trans this (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
      · have := IExpr.le_maxVar hx
        exact Nat.le_trans this (Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _)
          (Nat.le_max_right _ _)) (Nat.le_max_right _ _))
      · have h1 := IExpr.le_maxVar hx
        have h2 := Typed.foldr_max_le (fun fd : Field => fd.ty.maxVar) _ _ hfd
        exact Nat.le_trans h1 (Nat.le_trans h2 (Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _)
          (Nat.le_max_right _ _)) (Nat.le_max_right _ _)))
    · cases hx

/-- `OwnOk` depends on the valuation only through the own capabilities' variables. -/
theorem OwnOk.congr {f : Fn} {E : Env} {own : List HCap} {m : Arm64.Memory} {ι ι' : Val} {F : TokFp}
    (h : OwnOk f E own m ι F) (ho : ∀ c ∈ own, ∀ x ∈ capVars c.cap, ι x = ι' x) :
    OwnOk f E own m ι' F := by
  have fo := fun c (hc : c ∈ own) => cap_congr (T := E.T) (F := F) (ho c hc)
  refine ⟨fun c hc => ((fo c hc).2 _).1 (h.valid c hc), fun c hc d hd hne hex x hx hy => ?_,
    fun c hc d hd hex x hx => h.apart c hc d hd hex x (((fo c hc).1 x).2 hx), h.ids,
    fun c hc x hx => h.perm c hc x (((fo c hc).1 x).2 hx),
    fun c hc x hx => h.stack c hc x (((fo c hc).1 x).2 hx),
    fun c hc x hx => h.pool c hc x (((fo c hc).1 x).2 hx), h.units, h.nofields, h.excl⟩
  exact h.sep c hc d hd hne hex x (((fo c hc).1 x).2 hx) (((fo d hd).1 x).2 hy)

/-- Fewer own capabilities (without repeated ids). -/
theorem OwnOk.mono {f : Fn} {E : Env} {own own' : List HCap} {m : Arm64.Memory} {ι : Val} {F : TokFp}
    (h : OwnOk f E own m ι F) (hs : ∀ c ∈ own', c ∈ own) (hn : (own'.map (·.id)).Nodup) :
    OwnOk f E own' m ι F :=
  ⟨fun c hc => h.valid c (hs c hc), fun c hc d hd => h.sep c (hs c hc) d (hs d hd),
    fun c hc => h.apart c (hs c hc), ⟨hn, fun c hc => h.ids.2 c (hs c hc)⟩,
    fun c hc => h.perm c (hs c hc), fun c hc => h.stack c (hs c hc), fun c hc => h.pool c (hs c hc),
    h.units, fun c hc => h.nofields c (hs c hc), fun c hc => h.excl c (hs c hc)⟩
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
    h.slots.congr fun p hp' => (hle _ (Ty.le_maxVar_slot hp')).symm,
    h.slots4.congr fun p hp' => (hle _ (Ty.le_maxVar_slot4 hp')).symm, h.run,
    h.own.elim fun F ho => ⟨F, ho.congr fun c hc y hy => by
      have : y ≠ x := Nat.ne_of_lt (Nat.lt_of_le_of_lt (Nat.le_trans (capVars_le hy) (Ty.le_maxVar_own hc)) hx)
      simp [setVal, this]⟩⟩
  · exact (Constr.holds_congr (fun y hy => by
      have := Ty.le_maxVar_fact hp'
      have : y ≠ x := by omega
      simp [setVal, this])).1 (h.facts p hp')
  · refine FlagsOk.congr (fun fl hfl => ?_) h.flags
    have := Ty.le_maxVar_flags hfl
    exact ⟨hle _ this.1, hle _ this.2⟩
  · have : y ≠ x := Nat.ne_of_lt (Nat.lt_of_lt_of_le (hpf y hy) hxf)
    simp only [setVal, this, ↓reduceIte]; exact h.prot y hy

/-! ### Register writes -/

theorem Holds.setReg {f : Fn} {E : Env} {S : Ty} {s s' : Arm64.State} {ι : Val}
    (h : Holds f E S s ι) {q : Reg} {e : IExpr} (hv : HasInt ι (reg s' q) e)
    (ho : ∀ r, r ≠ q → reg s' r = reg s r) (hfl : FlagsOk ι S.flags s')
    (hm : s'.mem = s.mem) (hvr : s'.vregs = s.vregs)
    (hrun : s'.status = .Running) : Holds f E (S.setReg q e) s' ι := by
  exact ⟨Generic.Typed.RegsHold.set h.regs ho hv, h.facts, hfl, h.prot, hm ▸ h.mem,
    by rw [hvr]; exact h.vregs, by rw [hm]; exact h.slots,
    by rw [hm]; exact h.slots4, hrun, hm ▸ h.own⟩

theorem Holds.addFacts {f : Fn} {E : Env} {S : Ty} {s : Arm64.State} {ι : Val}
    (h : Holds f E S s ι) {ps : List Constr} (hp : ∀ p ∈ ps, p.holds ι) :
    Holds f E (S.addFacts ps) s ι :=
  ⟨h.regs, Generic.Typed.FactsHold.append hp h.facts, h.flags, h.prot, h.mem,
    h.vregs, h.slots, h.slots4, h.run, h.own⟩

theorem Holds.setFlags {f : Fn} {E : Env} {S : Ty} {s : Arm64.State} {ι : Val}
    (h : Holds f E S s ι) {fl : Option Flags} (hf : FlagsOk ι fl s) :
    Holds f E { S with flags := fl } s ι :=
  ⟨h.regs, h.facts, hf, h.prot, h.mem, h.vregs, h.slots, h.slots4, h.run, h.own⟩

/-! ### Subtyping and edges -/

/-- Own capabilities each inside one before (`capSub`), identities distinct. -/
theorem OwnOk.sub {f : Fn} {E : Env} {own own' : List HCap} {m : Arm64.Memory} {ι : Val}
    {F : TokFp} {S : STy} {θ : Subst} (h : OwnOk f E own m ι F)
    (hh : ∀ p ∈ S.hyps, p.holds ι)
    (hs : ∀ c' ∈ own', ∃ c ∈ own, S.capSub θ c c' = true) (hn : (own'.map (·.id)).Nodup) :
    OwnOk f E own' m (IExpr.upd ι θ) F := by
  have hc : ∀ c' ∈ own', ∃ c ∈ own, (c.id = c'.id ∧ c'.cap.exclusive = c.cap.exclusive ∧
      (∀ x, c'.cap.fp (IExpr.upd ι θ) F x → c.cap.fp ι F x) ∧
      (∀ m, c.cap.valid E.T ι F m → c'.cap.valid E.T (IExpr.upd ι θ) F m)) ∧
      S.capSub θ c c' = true := by
    intro c' hc'
    obtain ⟨c, hcm, hcs⟩ := hs c' hc'
    exact ⟨c, hcm, STy.capSub_sound (T := E.T) (F := F) hcs hh, hcs⟩
  refine ⟨fun c' hc' => ?_, fun c' hc' d' hd' hne _ x hx hy => ?_,
    fun c' hc' d hd _ x hx => ?_, ⟨hn, fun c' hc' d hd => ?_⟩, fun c' hc' x hx => ?_,
    fun c' hc' x hx => ?_, fun c' hc' x hx => ?_, h.units, fun c' hc' b' hb' => ?_,
    fun c' hc' => ?_⟩
  · obtain ⟨c, hcm, ⟨-, -, -, hv⟩, -⟩ := hc c' hc'
    exact hv _ (h.valid c hcm)
  · obtain ⟨c, hcm, ⟨hid, -, hfp, -⟩, -⟩ := hc c' hc'
    obtain ⟨d, hdm, ⟨hid', -, hfp', -⟩, -⟩ := hc d' hd'
    exact h.sep c hcm d hdm (by rw [hid, hid']; exact hne) (h.excl c hcm) x (hfp x hx) (hfp' x hy)
  · obtain ⟨c, hcm, ⟨-, -, hfp, -⟩, -⟩ := hc c' hc'
    exact h.apart c hcm d hd (.inl (h.excl c hcm)) x (hfp x hx)
  · obtain ⟨c, hcm, ⟨hid, -⟩, -⟩ := hc c' hc'
    rw [← hid]; exact h.ids.2 c hcm d hd
  · obtain ⟨c, hcm, ⟨-, -, hfp, -⟩, -⟩ := hc c' hc'
    have := h.perm c hcm x (hfp x hx)
    exact ⟨this.1, fun _ => this.2 (h.excl c hcm)⟩
  · obtain ⟨c, hcm, ⟨-, -, hfp, -⟩, -⟩ := hc c' hc'
    exact h.stack c hcm x (hfp x hx)
  · obtain ⟨c, hcm, ⟨-, -, hfp, -⟩, -⟩ := hc c' hc'
    exact h.pool c hcm x (hfp x hx)
  · obtain ⟨c, hcm, -, hcs⟩ := hc c' hc'
    unfold STy.capSub at hcs
    rw [hb'] at hcs
    cases hk : c.cap.kind with
    | token _ => rw [hk] at hcs; simp at hcs
    | bytes b =>
      rw [hk] at hcs
      have hf := h.nofields c hcm b hk
      simp only [Bool.and_eq_true, hf, List.any_nil, List.all_eq_true] at hcs
      obtain ⟨-, hall⟩ := hcs
      cases e : b'.fields with
      | nil => rfl
      | cons g r => have := hall.2 g (by rw [e]; exact List.mem_cons_self ..); simp at this
  · obtain ⟨c, hcm, ⟨-, hex, -⟩, -⟩ := hc c' hc'
    rw [hex]; exact h.excl c hcm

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

private theorem factsSub_sound {f : Fn} {E : Env} {S : Ty} {s : Arm64.State} {ι : Val}
    (hs : f.sigOk = true) (hE : E.CapsOk f) (h : Holds f E S s ι) (θ : Subst)
    (known goals : List Constr) (subset : ∀ p ∈ known, p ∈ S.facts)
    (checked : f.factsSub S θ known goals = true) :
    ∀ q ∈ goals, q.holds (IExpr.upd ι θ) := by
  induction goals generalizing known with
  | nil => simp
  | cons q qs ih =>
    cases known with
    | nil =>
      intro p hp
      have hp' := h.ent hs hE (List.all_eq_true.1 checked p hp)
      simpa [Constr.holds] using hp'
    | cons a as =>
      simp only [Fn.factsSub, Bool.and_eq_true, Bool.or_eq_true] at checked
      intro p hp
      rcases List.mem_cons.1 hp with rfl | hp
      · have fact : (p.subst θ).holds ι := by
          rcases checked.1 with ⟨empty, same⟩ | same | inferred
          · cases θ with
            | nil =>
              have direct := h.facts a (subset _ (by simp))
              have pq := eq_of_beq same
              have identity : IExpr.upd ι [] = ι := rfl
              rw [Constr.holds, Constr.eval_subst, identity, ← pq]
              exact direct
            | cons _ _ => cases empty
          · rw [← eq_of_beq same]
            exact h.facts a (subset _ (by simp))
          · exact h.ent hs hE inferred
        simpa [Constr.holds] using fact
      · exact ih as (fun r hr => subset r (List.mem_cons_of_mem _ hr)) checked.2 p hp

theorem sub_sound {f : Fn} {E : Env} {S S' : Ty} {s : Arm64.State} {ι : Val}
    (hs : f.sigOk = true) (hE : E.CapsOk f) (h : Holds f E S s ι) {θ : Subst}
    (hθ : ∀ p ∈ θ, p.1 ∉ f.protectedVars) (hsub : f.sub S θ S' = true) :
    Holds f E S' s (IExpr.upd ι θ) := by
  unfold Fn.sub at hsub
  simp only [Bool.and_eq_true, List.all_eq_true] at hsub
  obtain ⟨⟨⟨⟨⟨⟨⟨hf, hr⟩, hfl⟩, hsl⟩, hsl4⟩, hvd⟩, hnd⟩, hown⟩ := hsub
  have hown' : ∃ F, OwnOk f E S'.own s.mem (IExpr.upd ι θ) F := by
    obtain ⟨F, ho⟩ := h.own
    refine ⟨F, ho.sub (h.hyps hs hE) (fun c' hc' => ?_) (by simpa using hnd)⟩
    obtain ⟨c, hc, hcs⟩ := List.any_eq_true.1 (hown c' hc')
    exact ⟨c, hc, hcs⟩
  refine ⟨fun p hp => ?_, fun p hp => ?_, flagsSub_sound hs hE h hfl, fun x hx => ?_,
    h.mem, fun i h1 h2 hi => h.vregs i h1 h2 (fun hm => hi (by simpa using hvd i hm)),
    fun p hp => ?_, fun p hp => ?_, h.run, hown'⟩
  · have := hr p hp
    split at this
    · rename_i e he
      have hv : HasInt ι (reg s p.1) e := h.regs _ (lookup_mem he)
      exact hv.congr' (by have := h.entEqMod hs hE this; simpa using this)
    · cases this
  · exact factsSub_sound hs hE h θ _ _ (fun _ hp => hp) hf p hp
  · rw [upd_of_not_mem (fun p hp e => hθ p hp (e ▸ hx))]; exact h.prot x hx
  · have := hsl p hp
    split at this
    · rename_i e he
      obtain ⟨h1, h2, h3, hv⟩ := h.slots _ (lookup_mem he)
      exact ⟨h1, h2, h3, slotVal8.mpr ((slotVal8.mp hv).congr' (by have := h.entEqMod hs hE this; simpa using this))⟩
    · cases this
  · have := hsl4 p hp
    split at this
    · rename_i e he
      obtain ⟨h1, h2, h3, hv⟩ := h.slots4 _ (lookup_mem he)
      have hd := h.ent hs hE this
      refine ⟨h1, h2, h3, slotVal4.mpr ?_⟩
      replace hv := slotVal4.mp hv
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
    rcases Bool.or_eq_true _ _ ▸ he with direct | inferred
    · exact ⟨S', [], hS', (Bool.and_eq_true _ _ ▸ direct).2⟩
    · exact ⟨S', _, hS', inferred⟩

/-! ### Marking the vector registers -/

/-- Marking a vector register only weakens the type. -/
theorem Holds.markV {f : Fn} {E : Env} {S : Ty} {s : Arm64.State} {ι : Val}
    (h : Holds f E S s ι) (j : BitVec 5) : Holds f E (S.markV j) s ι := by
  unfold Ty.markV
  split
  · exact ⟨h.regs, h.facts, h.flags, h.prot, h.mem,
      fun i h1 h2 hi => h.vregs i h1 h2 (fun hm => hi (List.mem_cons_of_mem _ hm)),
      h.slots, h.slots4, h.run, h.own⟩
  · exact h

/-- A register of v8 to v15 not marked after marking `j` is not `j`. -/
theorem markV_ne {S : Ty} {j : BitVec 5} {i : Nat} (h1 : 8 ≤ i) (h2 : i < 16)
    (hi : i ∉ (S.markV j).vdirty) : BitVec.ofNat 5 i ≠ j := by
  intro e
  have hj : j.toNat = i := by rw [← e]; simp; omega
  unfold Ty.markV at hi
  rw [if_pos (by omega)] at hi
  exact hi (by simp [hj])

/-- A memory change that keeps the bytes of the own capabilities keeps `OwnOk`: their byte
    ranges have no fields, and a token's invariant reads only its footprint. -/
theorem OwnOk.store {f : Fn} {E : Env} {own : List HCap} {m m' : Arm64.Memory} {ι : Val}
    {F : TokFp} (h : OwnOk f E own m ι F)
    (hk : ∀ x, (∃ c ∈ own, (∃ t, c.cap.kind = .token t) ∧ c.cap.fp ι F x) → m'.read8 x = m.read8 x) :
    OwnOk f E own m' ι F := by
  refine ⟨fun c hc => ?_, h.sep, h.apart, h.ids, h.perm, h.stack, h.pool, h.units, h.nofields, h.excl⟩
  have hv := h.valid c hc
  intro hg
  have hv := hv hg
  cases hk' : c.cap.kind with
  | bytes b =>
    rw [hk'] at hv; simp only at hv ⊢
    obtain ⟨a1, a2, a3, -, a5⟩ := hv
    refine ⟨a1, a2, a3, fun fd hfd => ?_, a5⟩
    rw [h.nofields c hc b hk'] at hfd; cases hfd
  | token t =>
    rw [hk'] at hv; simp only at hv ⊢
    refine (E.T t).local_ _ _ _ (fun x hx => (hk x ⟨c, hc, ⟨t, hk'⟩, ?_⟩).symm) hv
    obtain ⟨r, hr, hm⟩ := hx
    exact ⟨r, by simp [Cap.regions, hk', show c.cap.guard.eval ι = true from hg, hr], hm⟩


theorem nodup_map_inj {α β : Type} {f : α → β} : ∀ {l : List α}, (l.map f).Nodup →
    ∀ {x y : α}, x ∈ l → y ∈ l → f x = f y → x = y
  | [], _, _, _, hx, _, _ => by cases hx
  | a :: l, h, x, y, hx, hy, e => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at h
    rcases List.mem_cons.1 hx with rfl | hx' <;> rcases List.mem_cons.1 hy with rfl | hy'
    · rfl
    · exact absurd ⟨y, hy', e.symm⟩ h.1
    · exact absurd ⟨x, hx', e⟩ h.1
    · exact nodup_map_inj h.2 hx' hy' e

end NoCompiler.A64
