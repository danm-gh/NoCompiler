import NoCompiler.Typed.Checker.Soundness
import NoCompiler.Tactic.Safe

/-!
# A checked function, then its functional correctness by hand

`sum` (clang, RV64) adds the `n` 64-bit words at `ρ`:

```
        li   a2, 0              # 0x1000
        beqz a1, done           # 0x1004
loop:   ld   a3, 0(a0)          # 0x1008
        add  a2, a3, a2         # 0x100c
        addi a1, a1, -1         # 0x1010
        addi a0, a0, 8          # 0x1014
        bnez a1, loop           # 0x1018
done:   mv   a0, a2             # 0x101c
        ret                     # 0x1020
```

* `sum_safe`: the type checker accepts it, so it meets its signature (`Meets`): every run from an
  entry the signature admits is memory safe, terminates, and returns with the callee-saved
  registers. The signature says nothing about the value returned.
* `sum_correct`: the value returned is the sum of the words, modulo 2^64. Proved by hand on top of
  `sum_safe`: the checker's result gives safety and termination (`Exec`), and an invariant carried
  along every step (`Reach.inv`) gives the value. The original program is not replaced by a
  specification: the theorem is about the machine code itself.
-/
open NoCompiler NoCompiler.Typed

namespace Examples.SumCorrect

/-! ## The function and its signature (as in `TypedTests/Sum.lean`) -/

def code : Code := ⟨0x1000#64, #[0x00000613#32, 0x00058c63#32, 0x00053683#32, 0x00c68633#32,
  0xfff58593#32, 0x00850513#32, 0xfe0598e3#32, 0x00060513#32, 0x00008067#32]⟩

-- variables: n = 0, ρ = 1, m = 2 (loop), result r = 26, entry values of the kept registers 10–25
def n : IExpr := .var 0
def ρ : IExpr := .var 1
def m : IExpr := .var 2
def regVar : List (Reg × Var) := keptRegs.zipIdx.map fun (r, i) => (r, 10 + i)
def kept : List (Reg × IExpr) := regVar.map fun (r, x) => (r, .var x)

def cap : HCap := ⟨0, ⟨.tt, .bytes ⟨ρ, n.smul 8, .ro, false, []⟩⟩, some 0⟩

/-- `sum(ρ, n)`: `ρ ↦ bytes[8n] ro`, `ρ` 8-aligned; returns some integer in `a0`. -/
def sig : Sig where
  params := [0, 1]
  inRegs := [(10, ρ), (11, n)]
  borrow := [{ cap := cap.cap, outFields := [] }]
  pre := .dvd 8 ρ
  outVars := [26]
  outRegs := [(10, .var 26)]

def entryTy : STy := { regs := kept ++ [(10, ρ), (11, n)], facts := [.dvd 8 ρ], caps := [cap] }
def headTy : STy :=
  ⟨⟨kept ++ [(10, (ρ.add (n.smul 8)).sub (m.smul 8)), (11, m)], [.dvd 8 ρ, .le (.lit 1) m, .le m n]⟩,
    [cap], [], 0, .search, []⟩

def fn : Fn where
  sig := sig
  entry := 0x1000#64
  size := 9
  regVar := regVar
  loops := [{ head := 2, last := 6, vars := [2], meas := m }]
  fresh := 30
  types := [
    (0, entryTy),
    (1, { entryTy with regs := (12, .lit 0) :: entryTy.regs }),
    (2, headTy), (3, headTy), (4, headTy),
    (5, { headTy with regs := kept ++ [(10, (ρ.add (n.smul 8)).sub (m.smul 8)), (11, m.sub (.lit 1))] }),
    (6, { headTy with regs := kept ++ [(10, ((ρ.add (n.smul 8)).sub (m.smul 8)).add (.lit 8)),
                                      (11, m.sub (.lit 1))] }),
    (7, { regs := kept, facts := [], caps := [cap] }),
    (8, { regs := kept ++ [(10, .var 27)], facts := [], caps := [cap] })]

/-- The code region of `sum`. -/
abbrev D : Dom := [(fn.entry, 4 * fn.size)]

/-! ## Safety and termination: from the checker -/

theorem fn_checked : fn.check code = true := by decide

/-- **`sum` meets its signature** (memory safety, termination, callee-saved registers), for every
    meaning of tokens. -/
theorem sum_safe (T : TokEnv) : Meets code D fn.entry T sig := by
  nocompiler_safe fn

/-! ## The value: by hand -/

/-- The sum of the first `k` words at `p` in memory `mem`, in 64-bit arithmetic (mod 2^64). -/
def sumTo (mem : Word → Byte) (p : Word) : Nat → Word
  | 0 => 0
  | k + 1 => read64 mem (p + BitVec.ofNat 64 (8 * k)) + sumTo mem p k

/-- `sumTo` is the sum of the words as numbers, modulo 2^64. -/
theorem sumTo_toNat (mem : Word → Byte) (p : Word) (k : Nat) :
    (sumTo mem p k).toNat =
      ((List.range k).map fun i => (read64 mem (p + BitVec.ofNat 64 (8 * i))).toNat).sum % 2 ^ 64 := by
  induction k with
  | zero => simp [sumTo]
  | succ k ih =>
    rw [sumTo, BitVec.toNat_add, ih, List.range_succ, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    omega

section
variable (s0 : State)

/-- The loop state after `k` words: `a0` at the next word, `a1` the words left, `a2` the sum. -/
def At (k : Nat) (u : State) : Prop :=
  u.reg 10 = s0.reg 10 + BitVec.ofNat 64 (8 * k) ∧ u.reg 11 = s0.reg 11 - BitVec.ofNat 64 k ∧
    u.reg 12 = sumTo s0.mem (s0.reg 10) k

/-- What holds at each instruction of a run from `s0`, and after the return. -/
def Inv (u : State) : Prop :=
  u.mem = s0.mem ∧ u.exit = none ∧ u.reg 1 = s0.reg 1 ∧
  ((u.pc = 0x1000#64 ∧ u.reg 10 = s0.reg 10 ∧ u.reg 11 = s0.reg 11) ∨
   (u.pc = 0x1004#64 ∧ At s0 0 u) ∨
   (∃ k, k < (s0.reg 11).toNat ∧ u.pc = 0x1008#64 ∧ At s0 k u) ∨
   (∃ k, k < (s0.reg 11).toNat ∧ u.pc = 0x100c#64 ∧ At s0 k u ∧
      u.reg 13 = read64 s0.mem (s0.reg 10 + BitVec.ofNat 64 (8 * k))) ∨
   (∃ k, k < (s0.reg 11).toNat ∧ u.pc = 0x1010#64 ∧
      u.reg 10 = s0.reg 10 + BitVec.ofNat 64 (8 * k) ∧ u.reg 11 = s0.reg 11 - BitVec.ofNat 64 k ∧
      u.reg 12 = sumTo s0.mem (s0.reg 10) (k + 1)) ∨
   (∃ k, k < (s0.reg 11).toNat ∧ u.pc = 0x1014#64 ∧
      u.reg 10 = s0.reg 10 + BitVec.ofNat 64 (8 * k) ∧
      u.reg 11 = s0.reg 11 - BitVec.ofNat 64 (k + 1) ∧
      u.reg 12 = sumTo s0.mem (s0.reg 10) (k + 1)) ∨
   (∃ k, k < (s0.reg 11).toNat ∧ u.pc = 0x1018#64 ∧ At s0 (k + 1) u) ∨
   (u.pc = 0x101c#64 ∧ u.reg 12 = sumTo s0.mem (s0.reg 10) (s0.reg 11).toNat) ∨
   (u.pc = 0x1020#64 ∧ u.reg 10 = sumTo s0.mem (s0.reg 10) (s0.reg 11).toNat) ∨
   (u.pc = s0.reg 1 ∧ u.reg 10 = sumTo s0.mem (s0.reg 10) (s0.reg 11).toNat))
end

/-- Outside the code region there is no instruction. -/
theorem instr_none {pc : Word} (h : ¬ D.mem pc) : code.instr pc = none := by
  simp only [Shared.Dom.mem, List.any_cons, List.any_nil, Bool.or_false,
    decide_eq_true_eq] at h
  have h' : 4 * fn.size ≤ (pc - fn.entry).toNat := Nat.le_of_not_lt h
  change 36 ≤ (pc - code.base).toNat at h'
  have hs : code.words.size = 9 := rfl
  unfold Code.instr Code.fetch
  by_cases hm : (pc - code.base).toNat % 4 = 0
  · simp only [hm, ↓reduceIte]
    rw [Array.getElem?_eq_none (by omega)]; rfl
  · simp only [hm, ↓reduceIte]; rfl

theorem i0 : code.instr 0x1000#64 = some (.iop .addi 12 0 0) := by decide
theorem i1 : code.instr 0x1004#64 = some (.branch .beq 11 0 0x0018#13) := by decide
theorem i2 : code.instr 0x1008#64 = some (.load .ld 13 10 0) := by decide
theorem i3 : code.instr 0x100c#64 = some (.rop .add 12 13 12) := by decide
theorem i4 : code.instr 0x1010#64 = some (.iop .addi 11 11 0xfff#12) := by decide
theorem i5 : code.instr 0x1014#64 = some (.iop .addi 10 10 0x008#12) := by decide
theorem i6 : code.instr 0x1018#64 = some (.branch .bne 11 0 0x1ff0#13) := by decide
theorem i7 : code.instr 0x101c#64 = some (.iop .addi 10 12 0) := by decide
theorem i8 : code.instr 0x1020#64 = some (.jalr 0 1 0) := by decide

/-- Every step from a state of the invariant ends in one. -/
theorem inv_step (s0 : State) (hra : ¬ D.mem (s0.reg 1)) (hal : aligned (s0.reg 1) 4)
    {P : Perm} {u u' : State} (hI : Inv s0 u) (hs : Step code P u u') : Inv s0 u' := by
  obtain ⟨hm, hx, hr1, hpc⟩ := hI
  cases hs with
  | sys _ hi _ _ =>
    exfalso
    rcases hpc with ⟨e, -⟩ | ⟨e, -⟩ | ⟨_, -, e, -⟩ | ⟨_, -, e, -⟩ | ⟨_, -, e, -⟩ | ⟨_, -, e, -⟩ |
      ⟨_, -, e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩
    · rw [e, i0] at hi; cases hi
    · rw [e, i1] at hi; cases hi
    · rw [e, i2] at hi; cases hi
    · rw [e, i3] at hi; cases hi
    · rw [e, i4] at hi; cases hi
    · rw [e, i5] at hi; cases hi
    · rw [e, i6] at hi; cases hi
    · rw [e, i7] at hi; cases hi
    · rw [e, i8] at hi; cases hi
    · rw [e, instr_none hra] at hi; cases hi
  | exec _ hi _ hex =>
    rcases hpc with h | h | h | h | h | h | h | h | h | h
    · -- li a2, 0
      obtain ⟨e, h10, h11⟩ := h
      rw [e, i0] at hi; obtain rfl := Option.some.inj hi
      simp only [exec, Option.some.injEq] at hex; subst hex
      refine ⟨by simp [hm], by simp [hx], by simp [hr1], ?_⟩
      right; left
      refine ⟨by simp [e], ?_, ?_, ?_⟩ <;> simp [evalI, h10, h11, sumTo]
    · -- beqz a1, done
      obtain ⟨e, a10, a11, a12⟩ := h
      rw [e, i1] at hi; obtain rfl := Option.some.inj hi
      simp only [Nat.mul_zero, BitVec.add_zero, BitVec.sub_zero] at a10 a11
      by_cases hz : s0.reg 11 = 0
      · simp [exec, evalBr, jumpTo, a11, hz, aligned] at hex
        obtain ⟨-, rfl⟩ := hex
        refine ⟨by simp [hm], by simp [hx], by simp [hr1], ?_⟩
        right; right; right; right; right; right; right; left
        refine ⟨by simp [e], ?_⟩
        simp [a12, hz, sumTo]
      · have hz' : ¬ s0.reg 11 = 0#64 := hz
        simp [exec, evalBr, a11, hz'] at hex
        subst hex
        refine ⟨by simp [hm], by simp [hx], by simp [hr1], ?_⟩
        right; right; left
        refine ⟨0, ?_, by simp [e], ?_⟩
        · have : (s0.reg 11).toNat ≠ 0 := fun h0 => hz (BitVec.eq_of_toNat_eq (by simp [h0]))
          omega
        · exact ⟨by simp [a10], by simp [a11], by simpa using a12⟩
    · -- ld a3, 0(a0)
      obtain ⟨k, hk, e, a10, a11, a12⟩ := h
      rw [e, i2] at hi; obtain rfl := Option.some.inj hi
      simp [exec, ea, loadVal] at hex
      obtain ⟨-, rfl⟩ := hex
      refine ⟨by simp [hm], by simp [hx], by simp [hr1], ?_⟩
      right; right; right; left
      exact ⟨k, hk, by simp [e], ⟨by simp [a10], by simp [a11], by simp [a12]⟩, by simp [a10, hm]⟩
    · -- add a2, a3, a2
      obtain ⟨k, hk, e, ⟨a10, a11, a12⟩, a13⟩ := h
      rw [e, i3] at hi; obtain rfl := Option.some.inj hi
      simp [exec, evalR] at hex; subst hex
      refine ⟨by simp [hm], by simp [hx], by simp [hr1], ?_⟩
      right; right; right; right; left
      exact ⟨k, hk, by simp [e], by simp [a10], by simp [a11], by simp [a12, a13, sumTo]⟩
    · -- addi a1, a1, -1
      obtain ⟨k, hk, e, a10, a11, a12⟩ := h
      rw [e, i4] at hi; obtain rfl := Option.some.inj hi
      simp [exec, evalI] at hex; subst hex
      refine ⟨by simp [hm], by simp [hx], by simp [hr1], ?_⟩
      right; right; right; right; right; left
      exact ⟨k, hk, by simp [e], by simp [a10], by simp [a11]; bv_omega, by simp [a12]⟩
    · -- addi a0, a0, 8
      obtain ⟨k, hk, e, a10, a11, a12⟩ := h
      rw [e, i5] at hi; obtain rfl := Option.some.inj hi
      simp [exec, evalI] at hex; subst hex
      refine ⟨by simp [hm], by simp [hx], by simp [hr1], ?_⟩
      right; right; right; right; right; right; left
      exact ⟨k, hk, by simp [e], by simp [a10]; bv_omega, by simp [a11], by simp [a12]⟩
    · -- bnez a1, loop
      obtain ⟨k, hk, e, a10, a11, a12⟩ := h
      rw [e, i6] at hi; obtain rfl := Option.some.inj hi
      by_cases hz : s0.reg 11 - BitVec.ofNat 64 (k + 1) = 0#64
      · have hb : evalBr .bne (u.reg 11) (u.reg 0) = false := by
          simp only [evalBr, a11, hz, State.reg_zero]; rfl
        simp only [exec, hb, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hex
        subst hex
        refine ⟨by simp [hm], by simp [hx], by simp [hr1], ?_⟩
        right; right; right; right; right; right; right; left
        have hn : k + 1 = (s0.reg 11).toNat := by
          have := congrArg BitVec.toNat hz
          rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
          omega
        refine ⟨by rw [State.setPc_pc, e]; rfl, ?_⟩
        rw [State.setPc_reg, a12, hn]
      · have hb : evalBr .bne (u.reg 11) (u.reg 0) = true := by
          simp only [evalBr, a11, State.reg_zero, bne_iff_ne, ne_eq]; exact hz
        have ht : u.pc + BitVec.signExtend 64 0x1ff0#13 = 0x1008#64 := by rw [e]; decide
        simp only [exec, hb, ↓reduceIte, jumpTo, ht] at hex
        simp only [show aligned 0x1008#64 4 from by decide, ↓reduceIte] at hex
        cases hex
        refine ⟨by simp [hm], by simp [hx], by simp [hr1], ?_⟩
        right; right; left
        have hk' : k + 1 < (s0.reg 11).toNat := by
          have hne : (s0.reg 11 - BitVec.ofNat 64 (k + 1)).toNat ≠ 0 :=
            fun h0 => hz (BitVec.eq_of_toNat_eq (by simpa using h0))
          rw [BitVec.toNat_sub, BitVec.toNat_ofNat] at hne
          omega
        exact ⟨k + 1, hk', rfl, by simp [a10], by simp [a11], by simp [a12]⟩
    · -- mv a0, a2
      obtain ⟨e, a12⟩ := h
      rw [e, i7] at hi; obtain rfl := Option.some.inj hi
      simp [exec, evalI] at hex; subst hex
      refine ⟨by simp [hm], by simp [hx], by simp [hr1], ?_⟩
      right; right; right; right; right; right; right; right; left
      exact ⟨by simp [e], by simp [a12]⟩
    · -- ret
      obtain ⟨e, a10⟩ := h
      rw [e, i8] at hi; obtain rfl := Option.some.inj hi
      simp [exec, jumpTo, hr1] at hex
      obtain ⟨-, rfl⟩ := hex
      refine ⟨by simp [hm], by simp [hx], by simp [hr1], ?_⟩
      right; right; right; right; right; right; right; right; right
      refine ⟨?_, by simp [a10]⟩
      simp only [State.setPc_pc]
      rw [show (18446744073709551614#64 : Word) = ~~~1#64 by decide]
      exact and_not_one_of_aligned _ hal
    · -- after the return: outside the code, no instruction
      obtain ⟨e, -⟩ := h
      rw [e, instr_none hra] at hi; cases hi

/-- Where a run stops, it has returned with the sum in `a0`. -/
theorem value_of_final {s0 u : State} (hf : Final D u) (hu : Inv s0 u) :
    u.reg 10 = sumTo s0.mem (s0.reg 10) (s0.reg 11).toNat := by
  obtain ⟨-, hx, -, hpc⟩ := hu
  rcases hf with hf | hf
  · rcases hpc with ⟨e, -⟩ | ⟨e, -⟩ | ⟨_, -, e, -⟩ | ⟨_, -, e, -⟩ | ⟨_, -, e, -⟩ | ⟨_, -, e, -⟩ |
      ⟨_, -, e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨-, h⟩
    all_goals first | exact h | exact absurd (by rw [e]; decide) hf
  · exact absurd hx hf

/-- **`sum` returns the sum of its `n` words, modulo 2^64**, on every run from an entry its
    signature admits; safety, termination and the rest of `Done` come from `sum_safe`. -/
theorem sum_correct (T : TokEnv) (a : Val × TokFp) (s0 : State) (he : Entry D fn.entry s0)
    (hpre : (sig.spec T).pre a s0) :
    Exec code ((sig.spec T).perm a s0) D
      (fun s => (sig.spec T).Done a s0 s ∧
        s.reg 10 = sumTo s0.mem (s0.reg 10) (s0.reg 11).toNat) s0 := by
  have h := sum_safe T a s0 he hpre
  have hI0 : Inv s0 s0 := ⟨rfl, he.live, rfl, Or.inl ⟨he.pc, rfl, rfl⟩⟩
  have h2 := Reach.inv (I := Inv s0) (fun _ _ hu hs => inv_step s0 he.ret he.retAligned hu hs) h hI0
  exact Reach.mono (fun u ⟨⟨hf, hd⟩, hu⟩ => ⟨hf, hd, value_of_final hf hu⟩) h2

/-- The same as a statement about numbers: `a0` is `Σ_{i<n} mem[ρ + 8i]` modulo 2^64. -/
theorem sum_correct_nat (T : TokEnv) (a : Val × TokFp) (s0 : State) (he : Entry D fn.entry s0)
    (hpre : (sig.spec T).pre a s0) :
    Exec code ((sig.spec T).perm a s0) D
      (fun s => (s.reg 10).toNat = ((List.range (s0.reg 11).toNat).map fun i =>
        (read64 s0.mem (s0.reg 10 + BitVec.ofNat 64 (8 * i))).toNat).sum % 2 ^ 64) s0 :=
  Exec.mono (fun _ h => by rw [h.2, sumTo_toNat]) (sum_correct T a s0 he hpre)

end Examples.SumCorrect
