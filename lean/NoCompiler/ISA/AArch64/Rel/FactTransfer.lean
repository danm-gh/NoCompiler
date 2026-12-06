import NoCompiler.ISA.AArch64.Spec
import NoCompiler.ISA.AArch64.Typed.Checker.Soundness.Store
import NoCompiler.ISA.AArch64.Adequacy

/-!
Transfer of checked facts across AArch64 proof regions.

A region's postcondition relates its exit state `t` to its entry state `s`: some registers are
preserved or hold a value computed at `s`, and memory is unchanged, changed only in listed byte
ranges, or unknown. That relation is a `Frame`. A fact the next region needs is stated over its
own entry state with symbolic `Term`s (registers, constants, offsets and 64-bit loads), and is
pulled back through the frames to a fact over the earlier state:

* a register is replaced by the value the frame gives for it, and is unresolved otherwise;
* a load is kept only when the frame proves memory unchanged at its bytes: memory is the same,
  or every write range is disjoint from the load (same symbolic base, disjoint offsets);
* a permission (`canRead`/`canWrite`) depends only on its address: the permission is fixed for
  the run;
* `Mapped` needs the memory mapping to be preserved (`same`, or writes, which only clear lazy-free).

The pulled-back fact must be one of the checked facts at the earlier state. `report` lists, for
every needed fact that does not transfer, the dependency that was not preserved or the missing
source fact. `transfer` gives the facts that do transfer whatever the report says; `transferAll`
gives all of them when the report is empty. Both checks run in the kernel (`decide`).
-/

namespace NoCompiler.A64.Rel.Facts
open Arm64

/-- A 64-bit value of a state, read through registers and memory. -/
inductive Term where
  | reg (r : BitVec 5)
  | sp
  | const (v : Word)
  | add (a : Term) (k : Word)
  | load64 (a : Term)
  deriving DecidableEq, Repr

def Term.eval : Term → Arm64.State → Word
  | .reg r, s => s.readReg64 (.gpr r)
  | .sp, s => s.sp
  | .const v, _ => v
  | .add a k, s => a.eval s + k
  | .load64 a, s => s.mem.read64 (a.eval s)

/-- A checked fact about a state under the permission of the run. -/
inductive Fact where
  | eq (a b : Term)
  | read32 (a : Term) (v : BitVec 32)
  | canRead (a : Term) (n : Nat)
  | canWrite (a : Term) (n : Nat)
  | mapped
  deriving DecidableEq, Repr

def Fact.Holds (P : Perm) (s : Arm64.State) : Fact → Prop
  | .eq a b => a.eval s = b.eval s
  | .read32 a v => s.mem.read32 (a.eval s) = v
  | .canRead a n => P.canRead (a.eval s) n
  | .canWrite a n => P.canWrite (a.eval s) n
  | .mapped => Mapped P s.mem

/-- All facts of a list, as nested conjunctions (anonymous constructors build and take them apart). -/
def All (P : Perm) (s : Arm64.State) : List Fact → Prop
  | [] => True
  | f :: fs => f.Holds P s ∧ All P s fs

theorem All.of_forall {P : Perm} {s : Arm64.State} :
    ∀ {fs : List Fact}, (∀ f ∈ fs, f.Holds P s) → All P s fs
  | [], _ => trivial
  | _ :: _, h => ⟨h _ (List.mem_cons_self ..), All.of_forall fun f hf => h f (List.mem_cons_of_mem _ hf)⟩

theorem All.get {P : Perm} {s : Arm64.State} :
    ∀ {fs : List Fact}, All P s fs → ∀ f ∈ fs, f.Holds P s
  | _ :: _, ⟨h, _⟩, _, .head _ => h
  | _ :: _, ⟨_, hs⟩, f, .tail _ hf => All.get hs f hf

/-! ## Frames -/

/-- What a region's postcondition says about its memory. Write ranges are `(address at the
    region's entry state, length)`. -/
inductive MemFrame where
  | same
  | writes (ws : List (Term × Nat))
  | unknown
  deriving DecidableEq, Repr

/-- A region's postcondition as a relation between entry `s` and exit `t`: `x t r = e s` for
    each listed `(r, e)`, `t.sp = e s` if given, and the memory frame. -/
structure Frame where
  regs : List (BitVec 5 × Term)
  sp : Option Term := none
  mem : MemFrame
  deriving Repr

def RegsHold (s t : Arm64.State) : List (BitVec 5 × Term) → Prop
  | [] => True
  | (r, e) :: rs => t.readReg64 (.gpr r) = e.eval s ∧ RegsHold s t rs

def inRange (base : Word) (n : Nat) (a : Word) : Prop := (a - base).toNat < n

def MemFrame.Holds (s t : Arm64.State) : MemFrame → Prop
  | .same => t.mem = s.mem
  | .writes ws =>
    (∀ a, (∀ w ∈ ws, ¬ inRange (w.1.eval s) w.2 a) → t.mem.read8 a = s.mem.read8 a) ∧
      MemMono s.mem t.mem
  | .unknown => True

def SpHolds (s t : Arm64.State) : Option Term → Prop
  | none => True
  | some e => t.sp = e.eval s

structure Frame.Holds (F : Frame) (s t : Arm64.State) : Prop where
  regs : RegsHold s t F.regs
  sp : SpHolds s t F.sp
  mem : F.mem.Holds s t

/-- Frames of consecutive regions, latest first, from `s` to `t`. -/
def Chain : List Frame → Arm64.State → Arm64.State → Prop
  | [], s, t => s = t
  | F :: Fs, s, t => ∃ u, Chain Fs s u ∧ F.Holds u t

/-! ## Pulling terms and facts back through a frame -/

/-- Why a needed fact does not transfer. -/
inductive Missing where
  /-- The frame does not determine this register. -/
  | reg (r : BitVec 5)
  | sp
  /-- Memory at these bytes (address at the earlier state) may have changed. -/
  | memory (a : Term) (n : Nat)
  /-- The memory mapping may have changed. -/
  | mapping
  /-- The pulled-back fact is not among the checked facts at the earlier state. -/
  | unchecked (f : Fact)
  deriving DecidableEq, Repr

/-- Constant offset normal form: `(base, offset)` with `t = base + offset`. Constants share the
    base `const 0`, so two constant addresses compare by offset. -/
def Term.split : Term → Term × Word
  | .add a k => let p := a.split; (p.1, p.2 + k)
  | .const v => (.const 0, v)
  | t => (t, 0)

/-- `[a, a+n)` and `[b, b+m)` are disjoint for a common symbolic base. -/
def disjoint (a : Term) (n : Nat) (b : Term) (m : Nat) : Bool :=
  let x := a.split
  let y := b.split
  x.1 == y.1 && decide (n ≤ (y.2 - x.2).toNat) && decide (m ≤ (x.2 - y.2).toNat)

def MemFrame.keeps : MemFrame → Term → Nat → Bool
  | .same, _, _ => true
  | .writes ws, a, n => ws.all fun w => disjoint a n w.1 w.2
  | .unknown, _, _ => false

def Frame.lookup (F : Frame) (r : BitVec 5) : Option Term :=
  (F.regs.find? (·.1 == r)).map (·.2)

def pullTerm (F : Frame) : Term → Except Missing Term
  | .reg r => match F.lookup r with
    | some e => .ok e
    | none => .error (.reg r)
  | .sp => match F.sp with
    | some e => .ok e
    | none => .error .sp
  | .const v => .ok (.const v)
  | .add a k => (pullTerm F a).map (·.add k)
  | .load64 a => match pullTerm F a with
    | .ok a' => if F.mem.keeps a' 8 then .ok (.load64 a') else .error (.memory a' 8)
    | .error m => .error m

def pullFact (F : Frame) : Fact → Except Missing Fact
  | .eq a b => match pullTerm F a, pullTerm F b with
    | .ok a', .ok b' => .ok (.eq a' b')
    | .error m, _ => .error m
    | _, .error m => .error m
  | .read32 a v => match pullTerm F a with
    | .ok a' => if F.mem.keeps a' 4 then .ok (.read32 a' v) else .error (.memory a' 4)
    | .error m => .error m
  | .canRead a n => (pullTerm F a).map (.canRead · n)
  | .canWrite a n => (pullTerm F a).map (.canWrite · n)
  | .mapped => match F.mem with
    | .unknown => .error .mapping
    | _ => .ok .mapped

def pullChain : List Frame → Fact → Except Missing Fact
  | [], f => .ok f
  | F :: Fs, f => match pullFact F f with
    | .ok g => pullChain Fs g
    | .error m => .error m

/-- `none` when `f` transfers from the checked facts `known`; otherwise the reason. -/
def unresolved (Fs : List Frame) (known : List Fact) (f : Fact) : Option Missing :=
  match pullChain Fs f with
  | .ok g => if known.contains g then none else some (.unchecked g)
  | .error m => some m

/-- Each needed fact that does not transfer, with its reason. -/
def report (Fs : List Frame) (known need : List Fact) : List (Fact × Missing) :=
  need.filterMap fun f => (unresolved Fs known f).map (f, ·)

/-- The needed facts that transfer. -/
def resolved (Fs : List Frame) (known need : List Fact) : List Fact :=
  need.filter fun f => (unresolved Fs known f).isNone

/-! ## Soundness -/

theorem RegsHold.find {s t : Arm64.State} :
    ∀ {rs : List (BitVec 5 × Term)} {r : BitVec 5} {p : BitVec 5 × Term},
      RegsHold s t rs → rs.find? (·.1 == r) = some p → t.readReg64 (.gpr r) = p.2.eval s
  | (r', e) :: rs, r, p, ⟨hr, hs⟩, h => by
    simp only [List.find?_cons] at h
    by_cases eq : r' = r
    · subst eq
      simp only [beq_self_eq_true, Option.some.injEq] at h
      subst h; exact hr
    · have ne : (r' == r) = false := by simpa using eq
      rw [ne] at h
      exact RegsHold.find hs h

theorem Term.split_eval (s : Arm64.State) : ∀ t : Term, t.eval s = t.split.1.eval s + t.split.2
  | .add a k => by
    simp only [split, eval]
    rw [split_eval s a, BitVec.add_assoc]
  | .const v => by simp [split, eval]
  | .reg _ | .sp | .load64 _ => by simp [split]

private theorem disjoint_core (B oa ob : Word) (n m j : Nat)
    (hn : n ≤ (ob - oa).toNat) (hm : m ≤ (oa - ob).toNat) (hj : j < n) :
    ¬ ((B + oa + BitVec.ofNat 64 j) - (B + ob)).toNat < m := by
  have : j < 2 ^ 64 := Nat.lt_of_lt_of_le hj (Nat.le_trans hn (Nat.le_of_lt (BitVec.isLt _)))
  bv_omega

theorem disjoint_sound {s : Arm64.State} {a b : Term} {n m : Nat} (h : disjoint a n b m = true) :
    ∀ j < n, ¬ inRange (b.eval s) m (a.eval s + BitVec.ofNat 64 j) := by
  intro j hj
  simp only [disjoint, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨base, hn⟩, hm⟩ := h
  unfold inRange
  rw [Term.split_eval s a, Term.split_eval s b, base]
  exact disjoint_core _ _ _ n m j hn hm hj

theorem MemFrame.keeps_byte {s t : Arm64.State} {F : MemFrame} {a : Term} {n : Nat}
    (hF : F.Holds s t) (hk : F.keeps a n = true) :
    ∀ j < n, t.mem.read8 (a.eval s + BitVec.ofNat 64 j) = s.mem.read8 (a.eval s + BitVec.ofNat 64 j) := by
  intro j hj
  cases F with
  | same => rw [show t.mem = s.mem from hF]
  | writes ws =>
    refine hF.1 _ fun w hw => ?_
    exact disjoint_sound (List.all_eq_true.1 hk w hw) j hj
  | unknown => cases hk

theorem MemFrame.keeps_read64 {s t : Arm64.State} {F : MemFrame} {a : Term}
    (hF : F.Holds s t) (hk : F.keeps a 8 = true) :
    t.mem.read64 (a.eval s) = s.mem.read64 (a.eval s) := by
  have h := MemFrame.keeps_byte hF hk
  unfold Memory.read64
  simp only
  rw [h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide),
    h 5 (by decide), h 6 (by decide), h 7 (by decide)]

theorem MemFrame.keeps_read32 {s t : Arm64.State} {F : MemFrame} {a : Term}
    (hF : F.Holds s t) (hk : F.keeps a 4 = true) :
    t.mem.read32 (a.eval s) = s.mem.read32 (a.eval s) := by
  have h := MemFrame.keeps_byte hF hk
  unfold Memory.read32
  simp only
  rw [h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide)]

theorem pullTerm_sound {F : Frame} {s t : Arm64.State} (hF : F.Holds s t) :
    ∀ {a a' : Term}, pullTerm F a = .ok a' → a.eval t = a'.eval s
  | .reg r, a', h => by
    simp only [pullTerm, Frame.lookup] at h
    cases hf : F.regs.find? (·.1 == r) with
    | none => rw [hf] at h; cases h
    | some p =>
      rw [hf] at h; cases h
      exact RegsHold.find hF.regs hf
  | .sp, a', h => by
    have hs := hF.sp
    simp only [pullTerm] at h
    cases e : F.sp with
    | none => rw [e] at h; cases h
    | some e' => rw [e] at h hs; cases h; exact hs
  | .const v, a', h => by cases h; rfl
  | .add a k, a', h => by
    simp only [pullTerm] at h
    cases ha : pullTerm F a with
    | error m => rw [ha] at h; cases h
    | ok b =>
      rw [ha] at h; cases h
      simp only [Term.eval, pullTerm_sound hF ha]
  | .load64 a, a', h => by
    simp only [pullTerm] at h
    cases ha : pullTerm F a with
    | error m => rw [ha] at h; cases h
    | ok b =>
      rw [ha] at h
      simp only at h
      split at h
      · rename_i hk
        cases h
        simp only [Term.eval, pullTerm_sound hF ha]
        exact MemFrame.keeps_read64 hF.mem hk
      · cases h

theorem MemFrame.mapped {P : Perm} {s t : Arm64.State} {F : MemFrame} (hF : F.Holds s t)
    (known : F ≠ .unknown) (h : Mapped P s.mem) : Mapped P t.mem := by
  cases F with
  | same => rw [show t.mem = s.mem from hF]; exact h
  | writes ws => exact ⟨fun x hx => hF.2.canRead1 (h.1 x hx), fun x hx => hF.2.canWrite1 (h.2 x hx)⟩
  | unknown => exact absurd rfl known

theorem pullFact_sound {P : Perm} {F : Frame} {s t : Arm64.State} (hF : F.Holds s t) :
    ∀ {f g : Fact}, pullFact F f = .ok g → g.Holds P s → f.Holds P t
  | .eq a b, g, h, hg => by
    simp only [pullFact] at h
    cases ha : pullTerm F a <;> cases hb : pullTerm F b <;> rw [ha, hb] at h <;> cases h
    simp only [Fact.Holds] at hg ⊢
    rw [pullTerm_sound hF ha, pullTerm_sound hF hb]; exact hg
  | .read32 a v, g, h, hg => by
    simp only [pullFact] at h
    cases ha : pullTerm F a with
    | error m => rw [ha] at h; cases h
    | ok b =>
      rw [ha] at h; simp only at h
      split at h
      · rename_i hk
        cases h
        simp only [Fact.Holds] at hg ⊢
        rw [pullTerm_sound hF ha, MemFrame.keeps_read32 hF.mem hk]; exact hg
      · cases h
  | .canRead a n, g, h, hg => by
    simp only [pullFact] at h
    cases ha : pullTerm F a <;> rw [ha] at h <;> cases h
    simp only [Fact.Holds] at hg ⊢
    rw [pullTerm_sound hF ha]; exact hg
  | .canWrite a n, g, h, hg => by
    simp only [pullFact] at h
    cases ha : pullTerm F a <;> rw [ha] at h <;> cases h
    simp only [Fact.Holds] at hg ⊢
    rw [pullTerm_sound hF ha]; exact hg
  | .mapped, g, h, hg => by
    simp only [pullFact] at h
    cases hm : F.mem with
    | unknown => rw [hm] at h; cases h
    | same | writes _ =>
      rw [hm] at h; cases h
      exact MemFrame.mapped hF.mem (by rw [hm]; simp) hg

theorem pullChain_sound {P : Perm} :
    ∀ {Fs : List Frame} {s t : Arm64.State} {f g : Fact},
      Chain Fs s t → pullChain Fs f = .ok g → g.Holds P s → f.Holds P t
  | [], s, t, f, g, hc, h, hg => by
    cases h; cases hc; exact hg
  | F :: Fs, s, t, f, g, ⟨u, hc, hF⟩, h, hg => by
    simp only [pullChain] at h
    cases hf : pullFact F f with
    | error m => rw [hf] at h; cases h
    | ok f' =>
      rw [hf] at h
      exact pullFact_sound hF hf (pullChain_sound hc h hg)

theorem holds_of_unresolved_none {P : Perm} {Fs : List Frame} {s t : Arm64.State}
    {known : List Fact} {f : Fact} (hc : Chain Fs s t) (hk : All P s known)
    (h : unresolved Fs known f = none) : f.Holds P t := by
  unfold unresolved at h
  cases hp : pullChain Fs f with
  | error m => rw [hp] at h; cases h
  | ok g =>
    rw [hp] at h
    simp only at h
    split at h
    · rename_i mem
      exact pullChain_sound hc hp (hk.get g (List.elem_iff.1 mem))
    · cases h

/-- The facts that transfer hold at the later state, whatever is unresolved. -/
theorem transfer {P : Perm} {Fs : List Frame} {s t : Arm64.State} {known : List Fact}
    (hc : Chain Fs s t) (hk : All P s known) (need : List Fact) :
    All P t (resolved Fs known need) :=
  All.of_forall fun f hf => by
    obtain ⟨_, h⟩ := List.mem_filter.1 hf
    exact holds_of_unresolved_none hc hk (Option.isNone_iff_eq_none.1 h)

/-- All needed facts hold at the later state when nothing is unresolved. -/
theorem transferAll {P : Perm} {Fs : List Frame} {s t : Arm64.State} {known need : List Fact}
    (hc : Chain Fs s t) (hk : All P s known) (h : (report Fs known need).isEmpty = true) :
    All P t need :=
  All.of_forall fun f hf => by
    apply holds_of_unresolved_none hc hk
    cases hu : unresolved Fs known f with
    | none => rfl
    | some m =>
      have : (f, m) ∈ report Fs known need :=
        List.mem_filterMap.2 ⟨f, hf, by rw [hu]; rfl⟩
      simp [List.isEmpty_iff.1 h] at this

/-- One region: the frame of its postcondition, from `s` to `t`. -/
theorem Chain.one {F : Frame} {s t : Arm64.State} (h : F.Holds s t) : Chain [F] s t :=
  ⟨s, rfl, h⟩

theorem Chain.cons {F : Frame} {Fs : List Frame} {s u t : Arm64.State}
    (hc : Chain Fs s u) (h : F.Holds u t) : Chain (F :: Fs) s t :=
  ⟨u, hc, h⟩

/-! ## Values and memory across a chain -/

def pullTermChain : List Frame → Term → Except Missing Term
  | [], a => .ok a
  | F :: Fs, a => match pullTerm F a with
    | .ok b => pullTermChain Fs b
    | .error m => .error m

/-- `a` at the later state is `a'` at the earlier state (kernel-decidable). -/
def pullsTo (Fs : List Frame) (a a' : Term) : Bool :=
  match pullTermChain Fs a with
  | .ok b => b == a'
  | .error _ => false

theorem Chain.eval {Fs : List Frame} {s t : Arm64.State} {a a' : Term}
    (hc : Chain Fs s t) (h : pullsTo Fs a a' = true) : a.eval t = a'.eval s := by
  unfold pullsTo at h
  split at h
  · rename_i b hb
    have e : b = a' := by simpa using h
    subst e
    induction Fs generalizing a t with
    | nil => cases hb; cases hc; rfl
    | cons F Fs ih =>
      obtain ⟨u, hc', hF⟩ := hc
      simp only [pullTermChain] at hb
      cases hp : pullTerm F a with
      | error m => rw [hp] at hb; cases hb
      | ok c => rw [hp] at hb; exact (pullTerm_sound hF hp).trans (ih hc' hb)
  · cases h

/-- Memory is unchanged across regions whose frames all keep it. -/
theorem Chain.mem_eq {Fs : List Frame} {s t : Arm64.State} (hc : Chain Fs s t)
    (h : Fs.all (fun F => F.mem == .same) = true) : t.mem = s.mem := by
  induction Fs generalizing t with
  | nil => cases hc; rfl
  | cons F Fs ih =>
    obtain ⟨u, hc', hF⟩ := hc
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    have hm := hF.mem
    rw [h.1] at hm
    exact (show t.mem = u.mem from hm).trans (ih hc' h.2)

/-! ## Memory frames of stores -/

/-- A sized store at `a` changes only `[a, a + bytes)`. -/
theorem MemFrame.writeSized {s t : Arm64.State} {a : Term} {sz : MemWidth} {v : Word}
    (h : t.mem = s.mem.writeSized sz (a.eval s) v) : (MemFrame.writes [(a, sz.bytes)]).Holds s t := by
  refine ⟨fun x outside => ?_, h ▸ memMono_writeSized _ _ _ _⟩
  rw [h]
  apply read8_writeSized
  intro j hj eq
  apply outside (a, sz.bytes) (List.mem_singleton_self _)
  unfold inRange
  have small : j < 2 ^ 64 := Nat.lt_of_lt_of_le hj (by cases sz <;> decide)
  simp only
  rw [eq, show a.eval s + BitVec.ofNat 64 j - a.eval s = BitVec.ofNat 64 j by bv_omega,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
  exact hj

end NoCompiler.A64.Rel.Facts
