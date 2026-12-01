import NoCompiler.A64.Sound.Step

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
  (gpr? base).isSome ∧ addr.baseReg = base ∧ HasInt ι (ea s addr) e ∧
  match wb, (evalAddrMode s addr).2 with
  | none, none => True
  | some e', some (b', nb) => b' = base ∧ HasInt ι nb e'
  | _, _ => False

theorem ldrAddr_sound {f : Fn} {E : Env} {S : Ty} {s : Arm64.State} {ι : Val}
    (h : Holds f E S s ι) {addr : AddrMode} {base : Arm64.Reg} {e : IExpr} {wb : Option IExpr}
    (ha : ldrAddr S addr = some (base, e, wb)) : AddrOk s ι addr base e wb := by
  have hreg : ∀ {b : Arm64.Reg} {e0 : IExpr}, (gpr? b).bind S.reg = some e0 →
      (gpr? b).isSome ∧ HasInt ι (s.readReg64 b) e0 := by
    intro b e0 hb
    cases hq : gpr? b with
    | none => rw [hq] at hb; cases hb
    | some q =>
      rw [hq, Option.bind_some] at hb
      exact ⟨rfl, by rw [readReg64_gpr? hq]; exact h.regs _ (lookup_mem hb)⟩
  cases addr with
  | Offset b off | UnscaledOffset b off =>
    simp only [ldrAddr] at ha
    obtain ⟨e0, he0, he⟩ := Option.map_eq_some_iff.1 ha
    cases he
    obtain ⟨hq, hv⟩ := hreg he0
    exact ⟨hq, rfl, hasInt_add hv (hasInt_toInt ι off), by simp [evalAddrMode]⟩
  | PreIndex b off =>
    simp only [ldrAddr] at ha
    obtain ⟨e0, he0, he⟩ := Option.map_eq_some_iff.1 ha
    cases he
    obtain ⟨hq, hv⟩ := hreg he0
    have := hasInt_add hv (hasInt_toInt ι off)
    exact ⟨hq, rfl, this, by simp [evalAddrMode]; exact this⟩
  | PostIndex b off =>
    simp only [ldrAddr] at ha
    obtain ⟨e0, he0, he⟩ := Option.map_eq_some_iff.1 ha
    cases he
    obtain ⟨hq, hv⟩ := hreg he0
    exact ⟨hq, rfl, hv, by simp [evalAddrMode]; exact hasInt_add hv (hasInt_toInt ι off)⟩
  | RegOffset b ix ext amt =>
    simp only [ldrAddr] at ha
    cases hb : (gpr? b).bind S.reg <;> cases hi : readTy S ix <;> simp only [hb, hi] at ha
    all_goals try cases ha
    rename_i e0 i0
    split at ha
    · rename_i hc
      cases ha
      obtain ⟨hq, hv⟩ := hreg hb
      have hiv := readTy_sound h hi
      have hx : extendVal .W64 (s.readReg64 ix) ext amt = s.readReg64 ix <<< amt := by
        rcases hc.1 with rfl | rfl <;> simp [extendVal]
      exact ⟨hq, rfl, by
        simp only [ea, evalAddrMode, hx]; exact hasInt_add hv (hasInt_shl hiv amt), by simp [evalAddrMode]⟩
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

theorem exec_ldr_eq {w : RegWidth} {sz : MemWidth} {signed : Bool} {rt : Arm64.Reg}
    {addr : AddrMode} {s : Arm64.State}
    (hb : checkAddrSPAligned s addr = true)
    (hr : s.mem.canRead (evalAddrMode s addr).1 sz.bytes = true) :
    exec (.ldr w sz signed rt addr) s =
      ((match (evalAddrMode s addr).2 with
        | some (b, nb) => s.writeReg64 b nb
        | none => s).writeReg64 rt
          (loadVal w (s.mem.readSized sz signed (evalAddrMode s addr).1))).advancePC := by
  rw [exec_ldr_gen]
  simp only [execLdr, hb, hr, Bool.not_true, Bool.false_eq_true, ↓reduceIte, State.writeReg]
  cases w <;> rfl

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

theorem ldr_sound {f : Fn} {E : Env} {P : Perm} {S : Ty} {s : Arm64.State} {ι : Val} {k : Nat}
    (C : RuleCtx f E P s ι) (h : Holds f E S s ι) (hpc : s.pc = f.pcOf k) {w : RegWidth}
    {sz : MemWidth} {signed : Bool} {rt : Arm64.Reg}
    {addr : AddrMode} {base : Arm64.Reg} {e : IExpr} {wb : Option IExpr} {outs : List (Nat × Ty)}
    (ha : ldrAddr S addr = some (base, e, wb)) (hc : f.capFor S e sz.bytes = true)
    (hs : (writeBelow (Fn.wbTy S base wb) rt (f.freshAt S) (loadBound sz signed)).map
      (fun S' => [(k + 1, S')]) = some outs) :
    InstrOk P (.ldr w sz signed rt addr) s ∧
      (exec (.ldr w sz signed rt addr) s).status = .Running ∧
      Lands f E (exec (.ldr w sz signed rt addr) s) ι outs := by
  obtain ⟨hq, hbase, hea, -⟩ := ldrAddr_sound h ha
  have hn : 0 < sz.bytes := by cases sz <;> decide
  obtain ⟨hP, hM⟩ := capFor_sound C h hn hea hc
  have hsp : checkAddrSPAligned s addr = true := by
    unfold checkAddrSPAligned checkRegSPAligned; rw [hbase]
    cases base with
    | gpr _ => rfl
    | sp => simp [gpr?] at hq
    | xzr => simp [gpr?] at hq
  rw [exec_ldr_eq hsp hM]
  refine ⟨hP, ?_, ?_⟩
  · simp only [State.advancePC, writeReg64_status]
    split <;> simp [writeReg64_status, h.run]
  · obtain ⟨S', hw', rfl⟩ := Option.map_eq_some_iff.1 hs
    have h' := C.fresh h (loadVal w (s.mem.readSized sz signed (evalAddrMode s addr).1)).toNat
    obtain ⟨-, -, -, hwb⟩ := ldrAddr_sound h' ha
    refine lands_next hpc ?_ ?_ (setVal_low (S := S) ι
      (loadVal w (s.mem.readSized sz signed (evalAddrMode s addr).1)).toNat)
    · simp [State.advancePC]; split <;> simp [State.writeReg64] <;> split <;> rfl
    · apply Holds.advancePC
      apply Holds.writeBelow _ hw' (by simp [setVal]) (loadVal_lt _ _ _ _ _)
      cases wb with
      | none =>
        revert hwb
        cases (evalAddrMode s addr).2 with
        | none => intro _; simpa [Fn.wbTy] using h'
        | some _ => intro hwb; exact hwb.elim
      | some e' =>
        revert hwb
        cases hev : (evalAddrMode s addr).2 with
        | none => intro hwb; exact hwb.elim
        | some p =>
          obtain ⟨b', nb⟩ := p
          rintro ⟨rfl, hnb⟩
          obtain ⟨q, hq'⟩ := Option.isSome_iff_exists.1 hq
          have hw1 : write S b' e' = some (S.setReg q e') := by
            cases b' with
            | gpr i => simp only [A64.write, hq', Option.map_some]
            | sp => simp [gpr?] at hq'
            | xzr => simp [gpr?] at hq'
          simp only [Fn.wbTy, hw1, Option.getD_some]
          exact h'.write hw1 hnb

end NoCompiler.A64
