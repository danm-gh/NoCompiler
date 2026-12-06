import NoCompiler.Rel.Main
import Std.Tactic.BVDecide

/-!
# Loop-free functions by symbolic execution and `bv_decide`

For small functions with forward branches only (e.g. TFLite Micro's requantization), each side is
explored with the sound symbolic explorer (`explore`, `explore_sound`). Every finished path gives
the terms of the observed registers and its path condition. `bv_equiv` reduces `PartialEquiv` to:
for every pair of paths whose conditions hold on an entry state satisfying the precondition, the
observed registers' terms agree. `lean/scripts/relcheck.py --bv` states one such goal per pair,
over the entry registers, and proves it with `bv_decide` (lemmas `bv_simps` turn the machine's
shifts by `toNat % 64` into shifts by a bit-vector amount, which `bv_decide` supports).
-/
namespace NoCompiler.Rel.Bv
open NoCompiler NoCompiler.Rel

/-- The explorer's configuration for one side: no cut points, conditions decided syntactically. -/
def cfgOf (c : Code) (D : Dom) : Gen.Cfg Code Dom where
  c := c
  D := D
  inDom := Lowered.isa.inDom
  cuts := []
  dec := Path.lookup

/-- Every finished path of the function at `e`: the terms of the registers `outs`, and the path
    condition. `none` unless every path returns (to the entry `ra`) with the entry memory. -/
def exploreOut (c : Code) (D : Dom) (e : Word) (fuel : Nat) (outs : List Reg) :
    Option (List (List Tm × Path)) :=
  match Gen.explore Lowered.isa (cfgOf c D) fuel [] (entrySide e) [] with
  | some l =>
    if l.all (fun o => o.1.pc == none && o.1.mem == .mvar 0) then
      some (l.map fun o => (outs.map o.1.get, o.2))
    else none
  | none => none

theorem exploreOut_spec {c : Code} {D : Dom} {e : Word} {fuel : Nat} {outs : List Reg}
    {S : List (List Tm × Path)} (h : exploreOut c D e fuel outs = some S) :
    ∃ l, Gen.explore Lowered.isa (cfgOf c D) fuel [] (entrySide e) [] = some l ∧
      (∀ o ∈ l, o.1.pc = none ∧ o.1.mem = .mvar 0) ∧ S = l.map fun o => (outs.map o.1.get, o.2) := by
  unfold exploreOut at h
  split at h
  · rename_i l hl
    split at h
    · rename_i ha
      refine ⟨l, hl, fun o ho => ?_, (Option.some.inj h).symm⟩
      have := List.all_eq_true.1 ha o ho
      simp only [Bool.and_eq_true, beq_iff_eq] at this
      exact this
    · cases h
  · cases h

theorem lookup_zip_get {f : Reg → Tm} : ∀ {outs : List Reg} {r : Reg} {t : Tm},
    (outs.zip (outs.map f)).lookup r = some t → t = f r
  | [], _, _, h => by simp at h
  | q :: rest, r, t, h => by
    simp only [List.map_cons, List.zip_cons_cons, List.lookup_cons] at h
    split at h
    · rename_i hq; simp only [beq_iff_eq] at hq; subst hq; exact (Option.some.inj h).symm
    · exact lookup_zip_get h

/-- A finished run from an entry state is represented by one of the explored paths, whose
    condition holds. -/
theorem reached {c : Code} {D : Dom} {e : Word} {fuel : Nat} {outs : List Reg}
    {S : List (List Tm × Path)} (h : exploreOut c D e fuel outs = some S)
    {s sf : State} (hpc : s.pc = e) (hlive : s.exit = none) (hal : aligned (s.reg Reg.ra) 4)
    (hout : ¬ D.mem (s.reg Reg.ra)) (hrun : Run c D s sf) :
    ∃ o ∈ S, o.2.Holds (entryEnv s) ∧ sf.pc = s.reg Reg.ra ∧ sf.exit = none ∧ sf.trace = s.trace ∧
      (∀ r ∈ outs, ∀ t, (outs.zip o.1).lookup r = some t → sf.reg r = t.W (entryEnv s)) ∧
      sf.mem = s.mem := by
  obtain ⟨l, hl, hall, hS⟩ := exploreOut_spec h
  obtain ⟨n, hn⟩ := (run_gen (tr := s.trace) hrun).toN
  have hLoad : LdSound (cfgOf c D).ldf := by
    intro ρ _ op m a _
    exact nf_eval ρ (.ld op m a)
  have hrep : Gen.Rep (traceMach s.trace) Lowered.isa.ra (entryEnv s) (entrySide e) s :=
    ⟨hpc, hlive, fun _ _ => rfl, fun _ hk => absurd hk (Nat.not_lt_zero _), rfl, trivial, rfl⟩
  have r := Gen.explore_sound (traceSym s.trace) (cfgOf c D) rfl lookup_sound hLoad
    (show aligned ((entryEnv s).w 1) 4 from hal) rfl
    _ _ _ _ _ hl s n hrep (by simp [Path.Holds]) rfl hn
  obtain ⟨o, ho, hP, u, m, hRep', hRest, _, _⟩ := r
  have hRep := sideRep_of_rep hRep'
  obtain ⟨hret, hmem⟩ := hall o ho
  have hpcu : u.pc = s.reg Reg.ra := by
    have hp := hRep.1
    rw [hret] at hp
    exact hp
  have hfin : ¬ (traceMach s.trace).inD D u := fun h => hout (hpcu ▸ h.1)
  rw [Core.Run.N.final hRest hfin] at *
  refine ⟨(outs.map o.1.get, o.2), hS ▸ List.mem_map_of_mem ho, hP, hpcu, hRep.2.1, hRep.2.2.1, ?_, ?_⟩
  · intro r _ t ht
    have : t = o.1.get r := lookup_zip_get ht
    rw [this]
    exact hRep.2.2.2.1 r
  · rw [hRep.2.2.2.2, hmem]; rfl

/-- The observed registers agree on every pair of paths whose conditions hold. -/
def PairsAgree (pre : State → Prop) (SL SR : List (List Tm × Path)) : Prop :=
  ∀ s, pre s → ∀ oL ∈ SL, ∀ oR ∈ SR, oL.2.Holds (entryEnv s) → oR.2.Holds (entryEnv s) →
    oL.1.map (·.W (entryEnv s)) = oR.1.map (·.W (entryEnv s))

theorem lookup_zip_map {outs : List Reg} {ts us : List Tm} {f : Tm → Word}
    (hlen : ts.length = outs.length) (hlen' : us.length = outs.length)
    (h : ts.map f = us.map f) {r : Reg} (hr : r ∈ outs) :
    ∃ t u, (outs.zip ts).lookup r = some t ∧ (outs.zip us).lookup r = some u ∧ f t = f u := by
  induction outs generalizing ts us with
  | nil => cases hr
  | cons q rest ih =>
    cases ts with
    | nil => simp at hlen
    | cons t ts =>
      cases us with
      | nil => simp at hlen'
      | cons u us =>
        simp only [List.map_cons, List.cons.injEq] at h
        simp only [List.zip_cons_cons, List.lookup_cons]
        by_cases hq : r = q
        · subst hq; simp [h.1]
        · have hr' : r ∈ rest := by simpa [hq] using hr
          have := ih (by simpa using hlen) (by simpa using hlen') h.2 hr'
          have hb : (r == q) = false := by simpa using hq
          simpa [hb] using this

theorem exploreOut_len {c : Code} {D : Dom} {e : Word} {fuel : Nat} {outs : List Reg}
    {S : List (List Tm × Path)} (h : exploreOut c D e fuel outs = some S) :
    ∀ o ∈ S, o.1.length = outs.length := by
  obtain ⟨l, _, _, hS⟩ := exploreOut_spec h
  subst hS
  intro o ho
  obtain ⟨o', _, rfl⟩ := List.mem_map.1 ho
  simp

/-- Loop-free functions whose explored paths agree pairwise are partially equivalent (results
    `outs`; the memory is unchanged on both sides). -/
theorem bv_equiv {cL cR : Code} {DL DR : Dom} {eL eR : Word} {fL fR : Nat} {outs : List Reg}
    {pre : State → Prop} {SL SR : List (List Tm × Path)}
    (hL : exploreOut cL DL eL fL outs = some SL) (hR : exploreOut cR DR eR fR outs = some SR)
    (hres : PairsAgree pre SL SR) :
    PartialEquiv cL DL eL cR DR eR pre ⟨outs, 0⟩ := by
  intro s sL sR hpc hent hpre hrL hrR
  obtain ⟨oL, hoL, hPL, pcL, exL, trL, regL, memL⟩ :=
    reached hL hpc hent.live hent.retAligned hent.retL hrL
  obtain ⟨oR, hoR, hPR, pcR, exR, trR, regR, memR⟩ :=
    reached hR (s := s.setPc eR) rfl hent.live hent.retAligned hent.retR hrR
  have hagree := hres s hpre oL hoL oR hoR hPL hPR
  refine ⟨by rw [pcL, pcR]; rfl, by rw [exL, exR], by rw [trL, trR]; rfl, ?_, ?_⟩
  · intro r hr
    obtain ⟨t, u, ht, hu, htu⟩ :=
      lookup_zip_map (exploreOut_len hL oL hoL) (exploreOut_len hR oR hoR) hagree hr
    rw [regL r hr t ht, regR r hr u hu]
    exact htu
  · intro x _
    rw [memL, memR]; rfl

/-! ## Shifts by a register, for `bv_decide` -/

theorem sll_bv (x y : Word) : x <<< (y.toNat % 64) = x <<< (y &&& 63#64) := by
  rw [BitVec.shiftLeft_eq']; congr 1
  rw [BitVec.toNat_and]; exact (Nat.and_two_pow_sub_one_eq_mod y.toNat 6).symm

theorem srl_bv (x y : Word) : x >>> (y.toNat % 64) = x >>> (y &&& 63#64) := by
  rw [BitVec.ushiftRight_eq']; congr 1
  rw [BitVec.toNat_and]; exact (Nat.and_two_pow_sub_one_eq_mod y.toNat 6).symm

theorem sra_bv (x y : Word) : x.sshiftRight (y.toNat % 64) = x.sshiftRight' (y &&& 63#64) := by
  rw [BitVec.sshiftRight']; congr 1
  rw [BitVec.toNat_and]; exact (Nat.and_two_pow_sub_one_eq_mod y.toNat 6).symm

theorem sll32_bv (x y : BitVec 32) : x <<< (y.toNat % 32) = x <<< (y &&& 31#32) := by
  rw [BitVec.shiftLeft_eq']; congr 1
  rw [BitVec.toNat_and]; exact (Nat.and_two_pow_sub_one_eq_mod y.toNat 5).symm

theorem srl32_bv (x y : BitVec 32) : x >>> (y.toNat % 32) = x >>> (y &&& 31#32) := by
  rw [BitVec.ushiftRight_eq']; congr 1
  rw [BitVec.toNat_and]; exact (Nat.and_two_pow_sub_one_eq_mod y.toNat 5).symm

theorem sra32_bv (x y : BitVec 32) : x.sshiftRight (y.toNat % 32) = x.sshiftRight' (y &&& 31#32) := by
  rw [BitVec.sshiftRight']; congr 1
  rw [BitVec.toNat_and]; exact (Nat.and_two_pow_sub_one_eq_mod y.toNat 5).symm

theorem and63 (y : BitVec 64) : (y &&& 63#64).toNat = y.toNat % 64 := by
  rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod y.toNat 6
theorem neg63 (y : BitVec 64) : ((0#64 - y) &&& 63#64).toNat = (64 - y.toNat % 64) % 64 := by
  rw [and63, BitVec.toNat_sub]; have := y.isLt; simp only [BitVec.toNat_ofNat]; omega
theorem and31 (y : BitVec 32) : (y &&& 31#32).toNat = y.toNat % 32 := by
  rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod y.toNat 5
theorem neg31 (y : BitVec 32) : ((0#32 - y) &&& 31#32).toNat = (32 - y.toNat % 32) % 32 := by
  rw [and31, BitVec.toNat_sub]; have := y.isLt; simp only [BitVec.toNat_ofNat]; omega

theorem srl_zero_bv {w : Nat} (x : BitVec w) : x >>> w = 0#w := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  exact Nat.div_eq_of_lt x.isLt

theorem ror_bv (x y : BitVec 64) :
    x.rotateRight (y.toNat % 64) = (x >>> (y &&& 63#64)) ||| (x <<< ((0#64 - y) &&& 63#64)) := by
  rw [BitVec.rotateRight_def, BitVec.ushiftRight_eq', BitVec.shiftLeft_eq', and63, neg63, Nat.mod_mod]
  by_cases hk : y.toNat % 64 = 0
  · rw [hk]; simp
  · rw [Nat.mod_eq_of_lt (show 64 - y.toNat % 64 < 64 by omega)]

theorem rol_bv (x y : BitVec 64) :
    x.rotateLeft (y.toNat % 64) = (x <<< (y &&& 63#64)) ||| (x >>> ((0#64 - y) &&& 63#64)) := by
  rw [BitVec.rotateLeft_def, BitVec.ushiftRight_eq', BitVec.shiftLeft_eq', and63, neg63, Nat.mod_mod]
  by_cases hk : y.toNat % 64 = 0
  · rw [hk]; simp [srl_zero_bv]
  · rw [Nat.mod_eq_of_lt (show 64 - y.toNat % 64 < 64 by omega)]

theorem ror32_bv (x y : BitVec 32) :
    x.rotateRight (y.toNat % 32) = (x >>> (y &&& 31#32)) ||| (x <<< ((0#32 - y) &&& 31#32)) := by
  rw [BitVec.rotateRight_def, BitVec.ushiftRight_eq', BitVec.shiftLeft_eq', and31, neg31, Nat.mod_mod]
  by_cases hk : y.toNat % 32 = 0
  · rw [hk]; simp
  · rw [Nat.mod_eq_of_lt (show 32 - y.toNat % 32 < 32 by omega)]

theorem rol32_bv (x y : BitVec 32) :
    x.rotateLeft (y.toNat % 32) = (x <<< (y &&& 31#32)) ||| (x >>> ((0#32 - y) &&& 31#32)) := by
  rw [BitVec.rotateLeft_def, BitVec.ushiftRight_eq', BitVec.shiftLeft_eq', and31, neg31, Nat.mod_mod]
  by_cases hk : y.toNat % 32 = 0
  · rw [hk]; simp [srl_zero_bv]
  · rw [Nat.mod_eq_of_lt (show 32 - y.toNat % 32 < 32 by omega)]

/-! ## Terms as explicit bit-vector expressions

relcheck writes each explored term as the expression `Tm.eval` computes, and the kernel checks the
two agree by `show` (definitional unfolding). A conditional term is `iteW`/`iteB` there, which
`iteW_eq`/`iteB_eq` turn into `if` for `bv_decide`. -/

def iteW (c : Bool) (a b : Word) : Word := V.W (if c then .w a else .w b)
def iteB (c : Bool) (a b : Bool) : Bool := V.B (if c then .b a else .b b)

theorem iteW_eq (c : Bool) (a b : Word) : iteW c a b = if c then a else b := by
  cases c <;> rfl
theorem iteB_eq (c : Bool) (a b : Bool) : iteB c a b = if c then a else b := by
  cases c <;> rfl

/-! ## `Tm.W`/`Tm.B` by constructor (for `simp`, bottom-up) -/

section
variable (ρ : Env)
theorem W_var (i : Nat) : (Tm.var i).W ρ = ρ.w i := rfl
theorem W_lit (w : Word) : (Tm.lit w).W ρ = w := rfl
theorem W_rop (op : ROp) (a b : Tm) : (Tm.rop op a b).W ρ = evalR op (a.W ρ) (b.W ρ) := rfl
theorem W_rwop (op : RWOp) (a b : Tm) : (Tm.rwop op a b).W ρ = evalRW op (a.W ρ) (b.W ρ) := rfl
theorem W_uop (op : UOp) (a : Tm) : (Tm.uop op a).W ρ = evalU op (a.W ρ) := rfl
theorem W_sh (op : ShOp) (a : Tm) (n : Nat) : (Tm.sh op a n).W ρ = evalSh op (a.W ρ) n := rfl
theorem W_shw (op : ShWOp) (a : Tm) (n : Nat) : (Tm.shw op a n).W ρ = evalShW op (a.W ρ) n := rfl
theorem W_b2w (c : Tm) : (Tm.b2w c).W ρ = bool64 (c.B ρ) := rfl
theorem W_ite (c a b : Tm) : (Tm.ite c a b).W ρ = bif c.B ρ then a.W ρ else b.W ρ := by
  show V.W (if (Tm.eval ρ c).B = true then Tm.eval ρ a else Tm.eval ρ b) = _
  unfold Tm.B Tm.W
  cases (Tm.eval ρ c).B <;> rfl
theorem B_blit (b : Bool) : (Tm.blit b).B ρ = b := rfl
theorem B_br (op : BrOp) (a b : Tm) : (Tm.br op a b).B ρ = evalBr op (a.W ρ) (b.W ρ) := rfl
theorem B_bnot (c : Tm) : (Tm.bnot c).B ρ = !(c.B ρ) := rfl
theorem B_ite (c a b : Tm) : (Tm.ite c a b).B ρ = bif c.B ρ then a.B ρ else b.B ρ := by
  show V.B (if (Tm.eval ρ c).B = true then Tm.eval ρ a else Tm.eval ρ b) = _
  unfold Tm.B
  cases (Tm.eval ρ c).B <;> rfl
end

theorem W_if (c : Bool) (x y : Word) : V.W (if c = true then V.w x else V.w y) = bif c then x else y := by
  cases c <;> rfl
theorem B_if (c : Bool) (x y : Bool) : V.B (if c = true then V.b x else V.b y) = bif c then x else y := by
  cases c <;> rfl

/-! ## `Tm.eval` with `cond` (no `Decidable` instance)

`Tm.eval` writes a conditional term as `if c = true then …`, whose instance repeats the condition;
nested conditionals then blow up when unfolded. `ev` is the same evaluation with `bif`. -/

def ev (ρ : Env) : Tm → V
  | .var i => .w (ρ.w i)
  | .hv s r => .w (ρ.h s r)
  | .lit x => .w x
  | .rop op a b => .w (evalR op (ev ρ a).W (ev ρ b).W)
  | .rwop op a b => .w (evalRW op (ev ρ a).W (ev ρ b).W)
  | .uop op a => .w (evalU op (ev ρ a).W)
  | .sh op a n => .w (evalSh op (ev ρ a).W n)
  | .shw op a n => .w (evalShW op (ev ρ a).W n)
  | .ld op m a => .w (loadVal op (ev ρ m).M (ev ρ a).W)
  | .b2w c => .w (bool64 (ev ρ c).B)
  | .blit b => .b b
  | .br op a b => .b (evalBr op (ev ρ a).W (ev ρ b).W)
  | .bnot c => .b (!(ev ρ c).B)
  | .ite c a b => bif (ev ρ c).B then ev ρ a else ev ρ b
  | .mvar j => .m (ρ.m j)
  | .st w m a v => .m (writeLE (ev ρ m).M (ev ρ a).W (ev ρ v).W.toNat w)
  | .uf k a b c => .w (ρ.u k (ev ρ a).W (ev ρ b).W (ev ρ c).W)

theorem eval_ev (ρ : Env) (t : Tm) : t.eval ρ = ev ρ t := by
  induction t with
  | ite c a b ihc iha ihb =>
    simp only [Tm.eval, ev, ihc, iha, ihb]
    cases (ev ρ c).B <;> rfl
  | _ => simp only [Tm.eval, ev, *]

theorem W_ev (ρ : Env) (t : Tm) : t.W ρ = (ev ρ t).W := by rw [Tm.W, eval_ev]
theorem B_ev (ρ : Env) (t : Tm) : t.B ρ = (ev ρ t).B := by rw [Tm.B, eval_ev]

theorem W_cond (c : Bool) (x y : V) : (bif c then x else y).W = bif c then x.W else y.W := by
  cases c <;> rfl
theorem B_cond (c : Bool) (x y : V) : (bif c then x else y).B = bif c then x.B else y.B := by
  cases c <;> rfl

/-! ## `Tm.eval` by the primitive recursor

The kernel unfolds a structurally recursive definition through `brecOn`, which on a deep
concrete term costs far more than evaluating it (the kernel check of a `dsimp`/`show` on the
requantization paths ran out of 8 GB). `evp` is the same evaluation written with `Tm.rec`, which
the kernel unfolds by iota reduction alone; it gives the word, Boolean and memory value of every
term at once (conditionals by `cond`). -/

abbrev Val3 := Word × Bool × Mem

noncomputable def evp (ρ : Env) (t : Tm) : Val3 :=
  Tm.rec (motive := fun _ => Val3)
    (var := fun i => (ρ.w i, false, fun _ => 0))
    (hv := fun s r => (ρ.h s r, false, fun _ => 0))
    (lit := fun x => (x, false, fun _ => 0))
    (rop := fun op _ _ a b => (evalR op a.1 b.1, false, fun _ => 0))
    (rwop := fun op _ _ a b => (evalRW op a.1 b.1, false, fun _ => 0))
    (uop := fun op _ a => (evalU op a.1, false, fun _ => 0))
    (sh := fun op _ n a => (evalSh op a.1 n, false, fun _ => 0))
    (shw := fun op _ n a => (evalShW op a.1 n, false, fun _ => 0))
    (ld := fun op _ _ m a => (loadVal op m.2.2 a.1, false, fun _ => 0))
    (uf := fun k _ _ _ a b c => (ρ.u k a.1 b.1 c.1, false, fun _ => 0))
    (b2w := fun _ c => (bool64 c.2.1, false, fun _ => 0))
    (blit := fun b => (0, b, fun _ => 0))
    (br := fun op _ _ a b => (0, evalBr op a.1 b.1, fun _ => 0))
    (bnot := fun _ c => (0, !c.2.1, fun _ => 0))
    (ite := fun _ _ _ c a b => (bif c.2.1 then a.1 else b.1, bif c.2.1 then a.2.1 else b.2.1,
      bif c.2.1 then a.2.2 else b.2.2))
    (mvar := fun j => (0, false, ρ.m j))
    (st := fun w _ _ _ m a v => (0, false, writeLE m.2.2 a.1 v.1.toNat w))
    t

section
variable (ρ : Env)
theorem evp_var (i : Nat) : evp ρ (.var i) = (ρ.w i, false, fun _ => 0) := rfl
theorem evp_hv (x : Bool) (r : Nat) : evp ρ (.hv x r) = (ρ.h x r, false, fun _ => 0) := rfl
theorem evp_lit (x : Word) : evp ρ (.lit x) = (x, false, fun _ => 0) := rfl
theorem evp_rop (op : ROp) (a b : Tm) :
    evp ρ (.rop op a b) = (evalR op (evp ρ a).1 (evp ρ b).1, false, fun _ => 0) := rfl
theorem evp_rwop (op : RWOp) (a b : Tm) :
    evp ρ (.rwop op a b) = (evalRW op (evp ρ a).1 (evp ρ b).1, false, fun _ => 0) := rfl
theorem evp_uop (op : UOp) (a : Tm) : evp ρ (.uop op a) = (evalU op (evp ρ a).1, false, fun _ => 0) := rfl
theorem evp_sh (op : ShOp) (a : Tm) (n : Nat) :
    evp ρ (.sh op a n) = (evalSh op (evp ρ a).1 n, false, fun _ => 0) := rfl
theorem evp_shw (op : ShWOp) (a : Tm) (n : Nat) :
    evp ρ (.shw op a n) = (evalShW op (evp ρ a).1 n, false, fun _ => 0) := rfl
theorem evp_ld (op : LdOp) (m a : Tm) :
    evp ρ (.ld op m a) = (loadVal op (evp ρ m).2.2 (evp ρ a).1, false, fun _ => 0) := rfl
theorem evp_b2w (c : Tm) : evp ρ (.b2w c) = (bool64 (evp ρ c).2.1, false, fun _ => 0) := rfl
theorem evp_blit (b : Bool) : evp ρ (.blit b) = (0, b, fun _ => 0) := rfl
theorem evp_br (op : BrOp) (a b : Tm) :
    evp ρ (.br op a b) = (0, evalBr op (evp ρ a).1 (evp ρ b).1, fun _ => 0) := rfl
theorem evp_bnot (c : Tm) : evp ρ (.bnot c) = (0, !(evp ρ c).2.1, fun _ => 0) := rfl
theorem evp_ite (c a b : Tm) : evp ρ (.ite c a b) =
    (bif (evp ρ c).2.1 then (evp ρ a).1 else (evp ρ b).1,
     bif (evp ρ c).2.1 then (evp ρ a).2.1 else (evp ρ b).2.1,
     bif (evp ρ c).2.1 then (evp ρ a).2.2 else (evp ρ b).2.2) := rfl
theorem evp_mvar (j : Nat) : evp ρ (.mvar j) = (0, false, ρ.m j) := rfl
theorem evp_st (w : Nat) (m a v : Tm) :
    evp ρ (.st w m a v) = (0, false, writeLE (evp ρ m).2.2 (evp ρ a).1 (evp ρ v).1.toNat w) := rfl
theorem evp_uf (k : Nat) (a b c : Tm) :
    evp ρ (.uf k a b c) = (ρ.u k (evp ρ a).1 (evp ρ b).1 (evp ρ c).1, false, fun _ => 0) := rfl
end

theorem evp_spec (ρ : Env) (t : Tm) :
    (t.eval ρ).W = (evp ρ t).1 ∧ (t.eval ρ).B = (evp ρ t).2.1 ∧ (t.eval ρ).M = (evp ρ t).2.2 := by
  induction t with
  | ite c a b ihc iha ihb =>
    simp only [Tm.eval, evp_ite]
    rw [ihc.2.1]
    cases (evp ρ c).2.1
    · simpa using ihb
    · simpa using iha
  | _ =>
    simp only [Tm.eval, evp_var, evp_hv, evp_lit, evp_rop, evp_rwop, evp_uop, evp_sh, evp_shw, evp_ld,
      evp_b2w, evp_blit, evp_br, evp_bnot, evp_mvar, evp_st, evp_uf] at *
    simp_all [V.W, V.B, V.M]

theorem W_evp (ρ : Env) (t : Tm) : t.W ρ = (evp ρ t).1 := (evp_spec ρ t).1
theorem B_evp (ρ : Env) (t : Tm) : t.B ρ = (evp ρ t).2.1 := (evp_spec ρ t).2.1

end NoCompiler.Rel.Bv
