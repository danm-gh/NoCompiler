import NoCompiler.Core.RelCall

/-!
A toy instance of the relational call contracts (`Core/RelCall`): a machine whose state is
`(pc, acc)` and whose instructions add a constant to `acc` and jump. The caller (pcs 0 and 1)
calls a callee at 10 that adds 5 to `acc`: the original in two instructions (+2, +3), the
candidate in one (+5). The contract is "equal entries at 10; equal exits at 1". `RelSim.ofCalls` composes
the caller's own steps with the contract, and `RelSim.totalRefine` gives total refinement.
-/
namespace RelTests.RelCall
open NoCompiler.Core

abbrev St := Nat × Nat

def T : CallTarget where
  State := St
  Image := Nat → Option (Nat × Nat)
  Perm := Unit
  Dom := Nat × Nat
  Word := Nat
  Reg := Unit
  decWord := inferInstance
  step img _ s t := ∃ q k, img s.1 = some (q, k) ∧ t = (q, s.2 + k)
  inD d s := d.1 ≤ s.1 ∧ s.1 < d.1 + d.2
  domSub d e := e.1 ≤ d.1 ∧ d.1 + d.2 ≤ e.1 + e.2
  permLe _ _ := True
  pc s := s.1
  live _ := True
  liveOk _ := true
  live_sound _ := trivial
  sp _ := 0
  link _ := 0
  reg _ _ := 0
  abiOk _ _ _ _ := true
  AbiHolds _ _ _ _ := True
  abi_sound _ := trivial
  loansOk _ _ := true
  loans_sound _ := trivial
  inD_mono := fun ⟨h1, h2⟩ ⟨h3, h4⟩ => ⟨by omega, by omega⟩
  step_mono _ h := h
  step_restrict _ _ h := h

/-- The original: call, `+2`, `+3` and return, exit. -/
def imgL : Nat → Option (Nat × Nat)
  | 0 => some (10, 0)
  | 10 => some (11, 2)
  | 11 => some (1, 3)
  | 1 => some (100, 0)
  | _ => none

/-- The candidate: call, `+5` and return, exit. -/
def imgR : Nat → Option (Nat × Nat)
  | 0 => some (10, 0)
  | 10 => some (1, 5)
  | 1 => some (100, 0)
  | _ => none

def dom : T.Dom := ((0 : Nat), (20 : Nat))

def shape (n : Nat) : CallContract T where
  target := (10 : Nat)
  returnAddr := none
  callee := ((10 : Nat), n)
  arguments := []
  stackBytes := 0
  loans := ()

def k : RelContract T where
  left := shape 2
  right := shape 1
  Rin l r := l = r ∧ l.1 = 10
  Rout _ _ l' r' := l' = r' ∧ l'.1 = 1

theorem step_iff {img : T.Image} {P : T.Perm} {s t : St} :
    T.step img P s t ↔ ∃ q k, img s.1 = some (q, k) ∧ t = (q, s.2 + k) := Iff.rfl

/-- The original callee from 10: `(10, a) → (11, a + 2) → (1, a + 5)`. -/
theorem left_run {a : Nat} {f : St} (h : Run (T.step imgL ()) (T.inD ((10 : Nat), (2 : Nat))) (10, a) f) :
    f = (1, a + 5) := by
  cases h with
  | done hn => exact absurd ⟨Nat.le_refl _, by simp⟩ hn
  | step _ hs h =>
    obtain ⟨q, c, hi, rfl⟩ := hs
    simp [imgL] at hi; obtain ⟨rfl, rfl⟩ := hi
    cases h with
    | done hn => exact absurd ⟨by simp, by simp⟩ hn
    | step _ hs h =>
      obtain ⟨q, c, hi, rfl⟩ := hs
      simp [imgL] at hi; obtain ⟨rfl, rfl⟩ := hi
      cases h with
      | done _ => simp
      | step hin _ _ => exact absurd hin (by simp [T])

theorem right_run {a : Nat} {f : St} (h : Run (T.step imgR ()) (T.inD ((10 : Nat), (1 : Nat))) (10, a) f) :
    f = (1, a + 5) := by
  cases h with
  | done hn => exact absurd ⟨Nat.le_refl _, by simp⟩ hn
  | step _ hs h =>
    obtain ⟨q, c, hi, rfl⟩ := hs
    simp [imgR] at hi; obtain ⟨rfl, rfl⟩ := hi
    cases h with
    | done _ => rfl
    | step hin _ _ => exact absurd hin (by simp [T])

theorem left_total (a : Nat) :
    Exec (T.step imgL ()) (T.inD ((10 : Nat), (2 : Nat))) (fun _ => True) (10, a) := by
  refine .step ⟨Nat.le_refl _, by simp⟩ ⟨(11, a + 2), 11, 2, rfl, rfl⟩ fun t ht => ?_
  obtain ⟨q, c, hi, rfl⟩ := ht
  simp [imgL] at hi; obtain ⟨rfl, rfl⟩ := hi
  refine .step ⟨by simp, by simp⟩ ⟨(1, a + 2 + 3), 1, 3, rfl, rfl⟩ fun t ht => ?_
  obtain ⟨q, c, hi, rfl⟩ := ht
  simp [imgL] at hi; obtain ⟨rfl, rfl⟩ := hi
  exact .done ⟨by simp [T], trivial⟩

theorem right_total (a : Nat) :
    Exec (T.step imgR ()) (T.inD ((10 : Nat), (1 : Nat))) (fun _ => True) (10, a) := by
  refine .step ⟨Nat.le_refl _, by simp⟩ ⟨(1, a + 5), 1, 5, rfl, rfl⟩ fun t ht => ?_
  obtain ⟨q, c, hi, rfl⟩ := ht
  simp [imgR] at hi; obtain ⟨rfl, rfl⟩ := hi
  exact .done ⟨by simp [T], trivial⟩

/-- The callee pair meets the contract. -/
theorem refines : k.Refines imgL imgR () () := by
  rintro s t ⟨_, _, rfl, h10⟩
  obtain ⟨p, a⟩ := s
  simp only at h10; subst h10
  refine ⟨fun _ l r _ hl hr => ?_, fun _ => right_total a⟩
  show l = r ∧ l.1 = 1
  rw [left_run hl, right_run hr]
  exact ⟨rfl, rfl⟩

/-- The relation: equal states at a caller point (0, 1), at the call (10), or finished. -/
def Inv (l r : St) : Prop := l = r ∧ (l.1 = 0 ∨ l.1 = 1 ∨ l.1 = 10 ∨ 20 ≤ l.1)

theorem own_step {l : St} (hp : l.1 = 0 ∨ l.1 = 1) :
    ∃ DL DR : St → Prop, DL l ∧ (∀ u, DL u → T.inD dom u) ∧ (∀ u, DR u → T.inD dom u) ∧
      ∀ l', Run (T.step imgL ()) DL l l' → ∃ r', Run (T.step imgR ()) DR l r' ∧ Inv l' r' := by
  obtain ⟨p, a⟩ := l
  simp only at hp
  refine ⟨(· = (p, a)), (· = (p, a)), rfl, ?_, ?_, fun l' run => ?_⟩
  · rintro u rfl; rcases hp with rfl | rfl <;> exact ⟨by simp [dom], by simp [dom]⟩
  · rintro u rfl; rcases hp with rfl | rfl <;> exact ⟨by simp [dom], by simp [dom]⟩
  obtain ⟨hs, hne⟩ := Run.single run
  obtain ⟨q, c, hi, rfl⟩ := hs
  have hR : T.step imgR () (p, a) (q, a + c) := by
    rcases hp with rfl | rfl <;> simp [imgL] at hi <;> obtain ⟨rfl, rfl⟩ := hi <;> exact ⟨_, _, rfl, rfl⟩
  refine ⟨(q, a + c), .step rfl hR (.done hne), rfl, ?_⟩
  rcases hp with rfl | rfl <;> simp [imgL] at hi <;> obtain ⟨rfl, rfl⟩ := hi <;> simp

theorem sim : RelSim (T.step imgL ()) (T.step imgR ()) (T.inD dom) (T.inD dom) Inv Inv := by
  refine RelSim.ofCalls (fun l r ⟨e, _⟩ => e ▸ Iff.rfl) (fun _ _ h _ => h) fun l r ⟨e, hp⟩ hin => ?_
  subst e
  rcases hp with h0 | h1 | h10 | hout
  · exact .inl (own_step (.inl h0))
  · exact .inl (own_step (.inr h1))
  · refine .inr ⟨k, refines, trivial, trivial, ⟨by simp [dom, k, shape], by simp [dom, k, shape]⟩,
      ⟨by simp [dom, k, shape], by simp [dom, k, shape]⟩,
      ⟨by rw [h10]; decide, by rw [h10]; decide⟩, ?_, ?_, ⟨rfl, h10⟩, ?_, fun l' r' ⟨e, h1⟩ => ⟨e, .inr (.inl h1)⟩⟩
    · exact CallContract.sound (by simp [CallContract.check, k, shape, T, h10])
    · exact CallContract.sound (by simp [CallContract.check, k, shape, T, h10])
    · obtain ⟨p, a⟩ := l; simp only at h10; subst h10; exact left_total a
  · exact absurd hin.2 (by simp [dom]; omega)

theorem detR : Det (T.step imgR ()) (T.inD dom) := by
  rintro s a b _ ⟨q, c, h1, rfl⟩ ⟨q', c', h2, rfl⟩
  rw [h1] at h2; cases h2; rfl

/-- The original from 0: call, the callee, return, exit. -/
theorem left_total0 (a : Nat) : Exec (T.step imgL ()) (T.inD dom) (fun _ => True) (0, a) := by
  refine .step ⟨by simp [dom], by simp [dom]⟩ ⟨(10, a), 10, 0, rfl, rfl⟩ fun t ht => ?_
  obtain ⟨q, c, hi, rfl⟩ := ht
  simp [imgL] at hi; obtain ⟨rfl, rfl⟩ := hi
  refine .step ⟨by simp [dom], by simp [dom]⟩ ⟨(11, a + 0 + 2), 11, 2, rfl, rfl⟩ fun t ht => ?_
  obtain ⟨q, c, hi, rfl⟩ := ht
  simp [imgL] at hi; obtain ⟨rfl, rfl⟩ := hi
  refine .step ⟨by simp [dom], by simp [dom]⟩ ⟨(1, a + 0 + 2 + 3), 1, 3, rfl, rfl⟩ fun t ht => ?_
  obtain ⟨q, c, hi, rfl⟩ := ht
  simp [imgL] at hi; obtain ⟨rfl, rfl⟩ := hi
  refine .step ⟨by simp [dom], by simp [dom]⟩ ⟨(100, a + 0 + 2 + 3 + 0), 100, 0, rfl, rfl⟩ fun t ht => ?_
  obtain ⟨q, c, hi, rfl⟩ := ht
  simp [imgL] at hi; obtain ⟨rfl, rfl⟩ := hi
  exact .done ⟨by simp [dom, T], trivial⟩

/-- **Total refinement** of the two programs from the caller's entry. -/
theorem refine0 (a : Nat) :
    TotalRefine (T.step imgL ()) (T.step imgR ()) (T.inD dom) (T.inD dom) Inv (0, a) (0, a) :=
  sim.totalRefine detR ⟨rfl, .inl rfl⟩ (left_total0 a)

end RelTests.RelCall
