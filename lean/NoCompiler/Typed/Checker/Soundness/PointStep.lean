import NoCompiler.Typed.Checker.Soundness

/-!
The per-point invariant of a checked function, from the typed soundness proof.

`Typed.Fn.check_sound` gives a whole-run statement (`Meets`). Composition (docs/implementation/replacement-notes.md
§4) needs to know the states the run passes through: at a shared `ret` the table must know that
`ra` is the caller's return address, which a typed function reloads from its frame. The soundness
proof already shows this point by point: `Fn.runStep` (generic over a `Runner`) proves the
invariant `Inv` at each next program point. Here a `Runner` records a single step instead of a
whole run (`Next`), which turns `runStep` into a closure property of `Fn.PtInv` (the typed
invariant at some program point). No change to Typed/Sound.

- `Next c P D K N s`: one step from `s` in `D`, allowed by `P`: an instruction, a system call, or
  a call whose whole callee run counts as one step (the callee satisfying `K`, e.g. `VerifiedImg`
  on a given domain); every outcome satisfies `N`.
- `Fn.pt_sound`: for a function the checker accepts, entered as `Meets` assumes, the entry state
  satisfies `PtInv`, and from `PtInv` the run either has finished (`Final` and the signature's
  `Done`) or takes a `Next` step to `PtInv` or finished.
- `Fn.keepsAt` / `PtInv.reg_eq`: a Bool fact of the record, "at point `k` register `r` holds its
  entry value", gives `s.reg r = s0.reg r`.
-/
namespace NoCompiler.Typed

/-- The callee judgment of a call step (`VerifiedImg`, possibly with more facts, e.g. which
    domain each callee was verified on). -/
abbrev CalleeJ := {α : Type} → Dom → Word → Spec α → Prop

/-- One step from `s`, inside `D` and allowed by `P`, every outcome of which satisfies `N`; a
    call's outcome is the callee's return (its whole run is one step), the callee satisfying `K`. -/
inductive Next (c : Code) (P : Perm) (D : Dom) (K : CalleeJ) (N : State → Prop) : State → Prop
  | exec {s s₁ : State} {i : Instr} : D.mem s.pc → s.exit = none → c.instr s.pc = some i →
      InstrOk P i s → NoCompiler.exec i s = some s₁ → N s₁ → Next c P D K N s
  | sys {s : State} : D.mem s.pc → s.exit = none → c.instr s.pc = some .ecall → SysOk P s →
      (∃ s', Sys s s') → (∀ s', Sys s s' → N s') → Next c P D K N s
  | call {α : Type} {Dg : Dom} {entry : Word} {sp : Spec α} {s s₁ : State} {i : Instr} (a : α) :
      D.mem s.pc → s.exit = none → c.instr s.pc = some i → i.IsCall → InstrOk P i s →
      NoCompiler.exec i s = some s₁ → K Dg entry sp → Entry Dg entry s₁ →
      sp.pre a s₁ → Dg.sub D → (sp.perm a s₁).le P →
      (∀ s', sp.Done a s₁ s' → (∀ x, ¬ (sp.perm a s₁).writable x → s'.mem x = s₁.mem x) → N s') →
      Next c P D K N s

/-- The runner of one step: `R s` is "finished, or one `Next` step to finished-or-`G`". -/
def Runner.oneStep (c : Code) (P : Perm) (D : Dom) (K : CalleeJ) (Q G : State → Prop) :
    Runner c P D Q where
  R := fun s => Q s ∨ Next c P D K (fun s => Q s ∨ G s) s
  next := fun s => Q s ∨ G s
  later := fun s => Q s ∨ G s
  callee := K
  later_next := fun _ h => h
  done := fun _ h => .inl h
  done_later := fun _ h => .inl h
  exec := fun hd hx hi hok hs h => .inr (.exec hd hx hi hok hs h)
  sys := fun hd hx hi hok hex h => .inr (.sys hd hx hi hok hex h)
  call := fun hd hx hi hc hok hs hg a he hpre hD hP k =>
    .inr (.call a hd hx hi hc hok hs hg he hpre hD hP k)

variable {f : Fn} {T : TokEnv}

/-- The typed invariant at some program point of `f`, for the run entered at `s0` with
    arguments `a`. -/
def Fn.PtInv (f : Fn) (T : TokEnv) (a : Val × TokFp) (s0 s : State) : Prop :=
  ∃ k ι F S, f.tyAt k = some S ∧ k < f.size ∧ s.pc = f.pcOf k ∧
    Inv f T ((f.sig.spec T).perm a s0) s0 (f.entryVal a.1 s0) S s ι F ∧ f.UnitFrame T a s0 F

/-- The run of `f` has finished: out of `D` (or exited) and the signature's `Done`. -/
def Fn.Finished (f : Fn) (T : TokEnv) (D : Dom) (a : Val × TokFp) (s0 s : State) : Prop :=
  Final D s ∧ (f.sig.spec T).Done a s0 s

/-- **The per-point invariant.** A function the checker accepts, on a domain holding its code
    and its callees (the hypotheses of `Fn.check_sound`, the callee judgment `K` chosen by the
    caller, e.g. `Meets` on a fixed domain), entered as
    `Meets` assumes: the entry state satisfies `PtInv`, and every `PtInv` state has finished or
    takes one `Next` step (a callee's whole run being one step) to `PtInv` or finished. -/
theorem Fn.pt_sound (f : Fn) (c : Code) (T : TokEnv) (h : f.check c = true) {D : Dom}
    (hDf : ∀ k < f.size, D.mem (f.pcOf k))
    (K : CalleeJ)
    (hcall : ∀ p ∈ f.callees, aligned p.1 4 ∧ ∃ Dg, K Dg p.1 (p.2.spec T) ∧ Dg.sub D ∧
      ∀ j < f.callSpan p.2, ¬ Dg.mem (f.pcOf j))
    {a : Val × TokFp} {s0 : State} (he : Entry D f.entry s0) (hpre : (f.sig.spec T).pre a s0) :
    f.PtInv T a s0 s0 ∧ ∀ s, f.PtInv T a s0 s →
      f.Finished T D a s0 s ∨
      Next c ((f.sig.spec T).perm a s0) D K (fun s => f.Finished T D a s0 s ∨ f.PtInv T a s0 s) s := by
  unfold Fn.check at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨hso, hentry⟩, hinstr⟩ := h
  have hst := Fn.structOk_spec hso
  have hι0r : ∀ r x, (r, x) ∈ f.regVar → f.entryVal a.1 s0 x = (s0.reg r).toNat :=
    fun _ _ h => f.entryVal_reg hst a.1 s0 h
  have hι0p : ∀ x ∈ f.sig.params, f.entryVal a.1 s0 x = a.1 x :=
    fun _ h => f.entryVal_param hst a.1 s0 h
  refine ⟨?_, ?_⟩
  · have hI0 := f.entry_inv (T := T) hst he hpre
    rcases Fn.edge_cases _ hentry with hentry | hentry
    · simp only [Bool.and_eq_true] at hentry
      exact absurd (hI0.ent hentry.2) (by simp [Constr.holds, Constr.eval])
    unfold Fn.edgeCore at hentry
    split at hentry
    · simp only [Bool.and_eq_true] at hentry
      exact absurd (hI0.ent hentry.2) (by simp [Constr.holds, Constr.eval])
    · rename_i S0 hS0
      obtain ⟨hk0, hI1, -⟩ :=
        f.edgeOk_sound hst hentry hI0 (ιpre := f.entryVal a.1 s0) (fun _ _ => rfl)
      exact ⟨0, _, a.2, S0, hS0, hk0, by simp [Fn.pcOf, he.pc], hI1, Fn.unitFrame_entry a s0⟩
  · rintro s ⟨k, ι, F, S, hS, hk, hpc, hI, hUF⟩
    exact f.runStep hst hinstr hDf he
      (Runner.oneStep c _ D K (f.Finished T D a s0) (f.PtInv T a s0)) hcall hι0r hι0p hS hk hpc hI hUF
      (fun F1 S1 s' ι1 k' hpc' hI1 hUF1 hag he' => by
        rcases Fn.edge_cases _ he' with he' | he'
        · simp only [Bool.and_eq_true] at he'
          exact absurd (hI1.ent he'.2) (by simp [Constr.holds, Constr.eval])
        unfold Fn.edgeCore at he'
        split at he'
        · simp only [Bool.and_eq_true] at he'
          exact absurd (hI1.ent he'.2) (by simp [Constr.holds, Constr.eval])
        · rename_i S2 hS2
          obtain ⟨hk', hI2, -⟩ := f.edgeOk_sound hst he' hI1 hag
          exact .inr ⟨k', _, F1, S2, hS2, hk', hpc', hI2, hUF1⟩)

/-! ## Registers holding their entry values -/

/-- At point `k` the record types register `r` as the entry value of `r` (a kept register's
    variable, never rebound). -/
def Fn.keepsAt (f : Fn) (k : Nat) (r : Reg) : Bool :=
  match f.tyAt k with
  | some S => f.regVar.any fun p => p.1 == r && S.regs.contains (r, IExpr.var p.2)
  | none => false

theorem Fn.PtInv.reg_eq (hst : f.StructSpec) {a : Val × TokFp} {s0 s : State}
    (h : f.PtInv T a s0 s) {k : Nat} (hpc : s.pc = f.pcOf k) (hkn : k < f.size)
    (hks : f.size ≤ 2 ^ 62) {r : Reg} (hk : f.keepsAt k r = true) : s.reg r = s0.reg r := by
  obtain ⟨k', ι, F, S, hS, hk', hpc', hI, -⟩ := h
  have hkk : k' = k := by
    have h0 : BitVec.ofNat 64 (4 * k') = BitVec.ofNat 64 (4 * k) := by
      have := hpc'.symm.trans hpc
      simpa [Fn.pcOf] using this
    have h1 := congrArg BitVec.toNat h0
    simp only [BitVec.toNat_ofNat] at h1
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1
    omega
  subst hkk
  unfold Fn.keepsAt at hk
  rw [hS] at hk
  simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hk
  obtain ⟨⟨r', x⟩, hmem, rfl, hreg⟩ := hk
  have h1 := hI.regs _ hreg
  have h2 := hI.prot x (by simp [Fn.protectedVars]; exact Or.inr ⟨_, hmem⟩)
  have h3 := f.entryVal_reg hst a.1 s0 hmem
  simp only [HasInt, Shared.HasIntW, IExpr.var, IExpr.eval, List.map, List.sum_cons, List.sum_nil] at h1
  rw [h2, h3] at h1
  apply BitVec.eq_of_toNat_eq
  have := (s.reg r').isLt
  have := (s0.reg r').isLt
  dsimp only
  omega

end NoCompiler.Typed
