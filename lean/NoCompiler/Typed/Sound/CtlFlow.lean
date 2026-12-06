import NoCompiler.Typed.Sound.Branch
import NoCompiler.Typed.Sound.MemLoad
import NoCompiler.Typed.Sound.FramePush
import NoCompiler.Typed.Sound.FramePop
import NoCompiler.Typed.Sound.FrameSlot
import NoCompiler.Typed.Sound.Edge
import NoCompiler.Typed.Sound.Runner

/-!
Soundness of the control transfers checked through the shared lowering
(`NoCompiler/Typed/CtlFlow.lean`): the abstract domain's transfers (`CtlFlow.sound`), then one
step of the checker (`Fn.ctl_step`), whose execution, permissions and successor come from
`Generic.Transfer.checkInstruction_sound` and the RV64 lowering's correspondence.
-/
namespace NoCompiler.Typed.CtlFlow

open NoCompiler.Shared

variable {f : Fn} {T : TokEnv} {P : Perm} {s0 : State} {ι0 : Val} {F : TokFp}

theorem brOf_eval {c : CExp 64 LReg} {op : BrOp} {a b : Reg} (h : brOf c = some (op, a, b))
    (s : State) : c.eval (RV64.Lower.view s) = evalBr op (s.reg a) (s.reg b) := by
  unfold brOf at h
  split at h <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h <;>
    obtain ⟨rfl, rfl, rfl⟩ := h <;>
    first
    | exact RV64.Lower.brCond_eval .beq s _ _ | exact RV64.Lower.brCond_eval .bne s _ _
    | exact RV64.Lower.brCond_eval .blt s _ _ | exact RV64.Lower.brCond_eval .bge s _ _
    | exact RV64.Lower.brCond_eval .bltu s _ _ | exact RV64.Lower.brCond_eval .bgeu s _ _

/-- The abstract state `q` describes the micro-operation state `m`: `m` is an RV64 state at
    `q.pc` of type `q.S`, under a valuation agreeing with `ι` below `f.fresh`. -/
def Holds (f : Fn) (T : TokEnv) (P : Perm) (s0 : State) (ι0 : Val) (F : TokFp) (ι : Val)
    (q : Q) (m : MState 64 LReg RV64.Lower.Aux) : Prop :=
  ∃ s ι', m = RV64.Lower.view s ∧ s.pc = q.pc ∧ Inv f T P s0 ι0 q.S s ι' F ∧
    ∀ y, y < f.fresh → ι' y = ι y

theorem affine_maxVar {q : Q} {e : VExp 64 LReg} {ie : IExpr} (h : affine q e = some ie) :
    ie.maxVar ≤ q.S.maxVar := by
  unfold affine at h
  induction e generalizing ie with
  | lit x => simp only [Generic.Affine.eval, Option.some.injEq] at h; subst h; simp [IExpr.maxVar, IExpr.lit]
  | reg r =>
    cases r with
    | none => simp [Generic.Affine.eval, regIE] at h
    | some r => exact STy.reg_maxVar h
  | pc => simp only [Generic.Affine.eval, Option.some.injEq] at h; subst h; simp [IExpr.maxVar, IExpr.lit]
  | bin op a b ia ib =>
    cases op
    case add =>
      cases ha : Generic.Affine.eval (fun x => .lit x.toInt) (regIE q.S) (.lit q.pc.toNat) a <;>
      cases hb : Generic.Affine.eval (fun x => .lit x.toInt) (regIE q.S) (.lit q.pc.toNat) b <;>
        simp [Generic.Affine.eval, ha, hb] at h
      subst h; exact (IExpr.maxVar_bin (ia ha) (ib hb)).1
    case sub =>
      cases ha : Generic.Affine.eval (fun x => .lit x.toInt) (regIE q.S) (.lit q.pc.toNat) a <;>
      cases hb : Generic.Affine.eval (fun x => .lit x.toInt) (regIE q.S) (.lit q.pc.toNat) b <;>
        simp [Generic.Affine.eval, ha, hb] at h
      subst h; exact (IExpr.maxVar_bin (ia ha) (ib hb)).2
    case shl =>
      cases b <;> simp [Generic.Affine.eval] at h
      case lit sh =>
        cases ha : Generic.Affine.eval (fun x => .lit x.toInt) (regIE q.S) (.lit q.pc.toNat) a <;>
          simp [ha] at h
        subst h; rw [IExpr.maxVar_smul']; exact ia ha
    all_goals simp [Generic.Affine.eval] at h
  | _ => simp [Generic.Affine.eval] at h

theorem affine_sound {q : Q} {s : State} {ι : Val} {S : STy} (hS : q.S = S)
    (hr : ∀ p ∈ S.regs, HasInt ι (s.reg p.1) p.2) (hpc : s.pc = q.pc)
    {e : VExp 64 LReg} {ie : IExpr} (h : affine q e = some ie) :
    HasInt ι (e.eval (RV64.Lower.view s)) ie := by
  subst hS
  exact Generic.Affine.eval_sound (fun x => Generic.Affine.signedLiteral_sound x)
    (fun r x hrx => by
      cases r with
      | none => cases hrx
      | some r => exact STy.reg_hasInt hr hrx)
    (by show ((s.pc.toNat : Int)) % 2 ^ 64 = (IExpr.lit (q.pc.toNat : Int)).eval ι % 2 ^ 64
        simp [IExpr.eval_lit, hpc]) h

theorem setPc_self_setReg (s : State) (rd : Reg) (v : Word) :
    (s.setReg rd v).setPc s.pc = s.setReg rd v := by
  rw [← RV64.Lower.State.setReg_pc s rd v]; rfl

/-- The instruction `instrOf` names performs the opaque write. -/
theorem instrOf_exec {x : RV64.Lower.Opaque} {rd : Reg} {srcs : List LReg} {i : Instr}
    (h : instrOf x rd srcs = some i) (s : State) :
    writesReg i = some rd ∧
      exec i s = some ((s.setReg rd (x.eval (srcs.map (RV64.Lower.view s).reg))).setPc (s.pc + 4)) := by
  match srcs, x, h with
  | [some a, some b], .r op, h => cases h; exact ⟨rfl, by simp [exec, RV64.Lower.Opaque.eval, RV64.Lower.view_reg]⟩
  | [some a, some b], .rw op, h => cases h; exact ⟨rfl, by simp [exec, RV64.Lower.Opaque.eval, RV64.Lower.view_reg]⟩
  | [some a], .u op, h => cases h; exact ⟨rfl, by simp [exec, RV64.Lower.Opaque.eval, RV64.Lower.view_reg]⟩
  | [some a], .i op imm, h =>
    simp only [instrOf] at h
    split at h
    · rename_i hi; cases h; refine ⟨rfl, ?_⟩; simp [exec, hi, RV64.Lower.Opaque.eval, RV64.Lower.view_reg]
    · cases h
  | [some a], .addiw imm, h =>
    simp only [instrOf] at h
    split at h
    · rename_i hi; cases h; refine ⟨rfl, ?_⟩; simp [exec, hi, RV64.Lower.Opaque.eval, RV64.Lower.view_reg]
    · cases h
  | [some a], .sh op n, h =>
    simp only [instrOf] at h
    split at h
    · rename_i hn; cases h; refine ⟨rfl, ?_⟩
      have : (BitVec.ofNat 6 n).toNat = n := by simp [BitVec.toNat_ofNat]; omega
      simp [exec, this, RV64.Lower.Opaque.eval, RV64.Lower.view_reg]
    · cases h
  | [some a], .shw op n, h =>
    simp only [instrOf] at h
    split at h
    · rename_i hn; cases h; refine ⟨rfl, ?_⟩
      have : (BitVec.ofNat 5 n).toNat = n := by simp [BitVec.toNat_ofNat]; omega
      simp [exec, this, RV64.Lower.Opaque.eval, RV64.Lower.view_reg]
    · cases h

theorem vbeq_eq : ∀ {a b : VExp 64 LReg}, vbeq a b = true → a = b
  | .lit a, .lit b, h => by simp [vbeq] at h; rw [h]
  | .reg a, .reg b, h => by simp [vbeq] at h; rw [h]
  | .pc, .pc, _ => rfl
  | .bin o a b, .bin o' a' b', h => by
    simp only [vbeq, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, h1⟩, h2⟩ := h
    rw [vbeq_eq h1, vbeq_eq h2]
  | .not a, .not b, h => by simp only [vbeq] at h; rw [vbeq_eq h]
  | .flag x, .flag y, h => by simp [vbeq] at h; rw [h]
  | .lit _, .reg _, h | .lit _, .pc, h | .lit _, .bin .., h | .lit _, .not _, h | .lit _, .flag _, h
  | .reg _, .lit _, h | .reg _, .pc, h | .reg _, .bin .., h | .reg _, .not _, h | .reg _, .flag _, h
  | .pc, .lit _, h | .pc, .reg _, h | .pc, .bin .., h | .pc, .not _, h | .pc, .flag _, h
  | .bin .., .lit _, h | .bin .., .reg _, h | .bin .., .pc, h | .bin .., .not _, h | .bin .., .flag _, h
  | .not _, .lit _, h | .not _, .reg _, h | .not _, .pc, h | .not _, .bin .., h | .not _, .flag _, h
  | .flag _, .lit _, h | .flag _, .reg _, h | .flag _, .pc, h | .flag _, .bin .., h | .flag _, .not _, h => by
    simp [vbeq] at h

theorem any_vbeq {o : Option (VExp 64 LReg)} {e : VExp 64 LReg} (h : o.any (vbeq · e) = true) :
    o = some e := by
  cases o with
  | none => simp at h
  | some e' => simp only [Option.any_some] at h; rw [vbeq_eq h]

/-- The instruction `instrOfExp` names writes the expression's value. -/
theorem instrOfExp_exec {rd : Reg} {e : VExp 64 LReg} {i : Instr} (h : instrOfExp rd e = some i)
    (s : State) :
    writesReg i = some rd ∧
      exec i s = some ((s.setReg rd (e.eval (RV64.Lower.view s))).setPc (s.pc + 4)) := by
  unfold instrOfExp at h
  split at h
  · rename_i a b _
    obtain ⟨op, hop, rfl⟩ := Option.map_eq_some_iff.1 h
    have hp := List.find?_some hop; have he := any_vbeq hp
    refine ⟨rfl, ?_⟩
    rw [RV64.Lower.rExp_eval s a b he]; simp [exec]
  · rename_i a _
    split at h
    · rename_i c _
      split at h
      · rename_i op hop
        cases h
        have hp := List.find?_some hop; have he := any_vbeq hp
        refine ⟨rfl, ?_⟩
        rw [RV64.Lower.iExp_eval s a _ he]; simp [exec]
      · obtain ⟨op, hop, rfl⟩ := Option.map_eq_some_iff.1 h
        have hp := List.find?_some hop; have he := any_vbeq hp
        refine ⟨rfl, ?_⟩
        rw [RV64.Lower.shExp_eval s a _ he]; simp [exec]
    · cases h
  · cases h

theorem setPc_self_setMem (s : State) (m : Word → Byte) : (s.setMem m).setPc s.pc = s.setMem m := rfl

theorem addrOf_eq {a : VExp 64 LReg} {rs : Reg} {off : BitVec 12} (h : addrOf a = some (rs, off)) :
    a = RV64.Lower.eaExp rs off := by
  match a, h with
  | .bin .add (.reg (some r)) (.lit c), h =>
    simp only [addrOf] at h
    split at h
    · rename_i hc
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [RV64.Lower.eaExp, RV64.Lower.readReg, RV64.Lower.imm64, hc]
    · cases h

theorem slotOf_some {R : Rules} {S : STy} {a : VExp 64 LReg} {j : Nat} (h : slotOf R S a = some j) :
    ∃ rs off, a = RV64.Lower.eaExp rs off ∧ R.slot S rs off = some j := by
  unfold slotOf at h
  cases hA : addrOf a with
  | none => simp [hA] at h
  | some p => exact ⟨p.1, p.2, addrOf_eq hA, by simpa [hA] using h⟩

theorem frameImm_eq {o : Option Instr} {imm : BitVec 12} (h : frameImm o = some imm) :
    o = some (.iop .addi 2 2 imm) := by
  match o, h with
  | some (.iop .addi rd rs i), h =>
    simp only [frameImm] at h
    split at h
    · rename_i hc; obtain ⟨rfl, rfl⟩ := hc; cases h; rfl
    · cases h

theorem exec_load_some {op : LdOp} {rd rs : Reg} {off : BitVec 12} {s s' : State}
    (h : exec (.load op rd rs off) s = some s') :
    aligned (ea s rs off) op.width ∧ s' = (s.setReg rd (loadVal op s.mem (ea s rs off))).setPc (s.pc + 4) := by
  simp only [exec] at h
  split at h
  · cases h; exact ⟨‹_›, rfl⟩
  · cases h

theorem exec_store_some {op : StOp} {rs1 rs2 : Reg} {off : BitVec 12} {s s' : State}
    (h : exec (.store op rs1 rs2 off) s = some s') :
    aligned (ea s rs1 off) op.width ∧
      s' = (s.setMem (writeLE s.mem (ea s rs1 off) (s.reg rs2).toNat op.width)).setPc (s.pc + 4) := by
  simp only [exec] at h
  split at h
  · cases h; exact ⟨‹_›, rfl⟩
  · cases h

theorem frameStep_sound (hst : f.StructSpec) {k : Nat} {S S' : STy} {s : State} {ι : Val} {Ft : TokFp}
    (hI : Inv f T P s0 ι0 S s ι Ft) {imm : BitVec 12} (h : f.frameStep k S imm = some S') :
    ∃ s', exec (.iop .addi 2 2 imm) s = some s' ∧ Inv f T P s0 ι0 S' s' ι Ft := by
  unfold Fn.frameStep at h
  split at h
  · rename_i Fr e hfr he
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hc
      obtain ⟨⟨hd0, hF0⟩, himm⟩ := hc
      split at h
      · rename_i hc2
        obtain ⟨hids, h1, h2⟩ := hc2
        cases h
        obtain ⟨s', hx, hI', -⟩ := f.framePush_sound (k := k) hst hI hfr hd0 hF0 he himm h1 h2 hids
        exact ⟨s', hx, hI'⟩
      · cases h
    · split at h
      · rename_i _ hc
        simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hc
        obtain ⟨⟨hd1, hF0⟩, himm⟩ := hc
        split at h
        · rename_i cs hcs
          split at h
          · cases h
            obtain ⟨s', hx, hI', -⟩ := f.framePop_sound hst hI hfr hd1 hF0 he himm hcs
            exact ⟨s', hx, hI'⟩
          · cases h
        · cases h
      · cases h
  · cases h

theorem sound (hst : f.StructSpec) (k : Nat) (ι : Val) :
    Generic.Transfer.Sound (transfer f (f.rules k)) RV64.Lower.sem P (Holds f T P s0 ι0 F ι) where
  step := by
    intro q q' op m hs hq
    obtain ⟨s, ι', rfl, hpc, hI, hag⟩ := hq
    cases op <;> simp only [transfer, step, reduceCtorEq] at hs
    case setReg d e =>
      cases d with
      | none => simp at hs
      | some rd =>
        simp only at hs
        split at hs
        · cases hs
        rename_i h0
        split at hs
        · -- `addi sp, sp, imm`: the frame rules
          rename_i h2; subst h2
          cases hf : frameImm (instrOfExp 2 e) with
          | none => simp [hf] at hs
          | some imm =>
          simp only [hf, Option.map_eq_some_iff] at hs
          obtain ⟨S', hfs, rfl⟩ := hs
          obtain ⟨-, hx⟩ := instrOfExp_exec (frameImm_eq hf) s
          obtain ⟨s', hx', hI'⟩ := frameStep_sound hst hI (hfs : f.frameStep k q.S imm = some S')
          rw [hx] at hx'; cases hx'
          have hI2 := hI'.setPc s.pc
          have e2 : ((s.setReg 2 (e.eval (RV64.Lower.view s))).setPc (s.pc + 4)).setPc s.pc =
              s.setReg 2 (e.eval (RV64.Lower.view s)) := setPc_self_setReg s 2 _
          rw [e2] at hI2
          refine ⟨_, [], ?_, ⟨_, ι', rfl, by simp [hpc], hI2, hag⟩, by simp⟩
          simp only [MOp.step]; rw [RV64.Lower.view_setReg s 2 _ (by decide)]
        rename_i h2
        have hm : MOp.step RV64.Lower.sem (RV64.Lower.view s) (.setReg (some rd) e) =
            (.ok (RV64.Lower.view (s.setReg rd (e.eval (RV64.Lower.view s)))), []) := by
          simp only [MOp.step]; rw [RV64.Lower.view_setReg s rd _ h0]
        have hpc0 : (s.setReg rd (e.eval (RV64.Lower.view s))).setPc s.pc =
            s.setReg rd (e.eval (RV64.Lower.view s)) := by
          rw [← RV64.Lower.State.setReg_pc s rd (e.eval (RV64.Lower.view s))]; rfl
        split at hs
        · rename_i ie hie
          cases hs
          refine ⟨_, [], hm, ?_, by simp⟩
          have hv : HasInt ι' (e.eval (RV64.Lower.view s)) ie := affine_sound rfl hI.regs hpc hie
          have hI' := hI.exact h2 hv s.pc
          rw [hpc0] at hI'
          exact ⟨_, ι', rfl, by simp [hpc], hI', hag⟩
        split at hs
        · rename_i i hi
          simp only [Option.map_eq_some_iff] at hs
          obtain ⟨S', ha, rfl⟩ := hs
          obtain ⟨hw, hx⟩ := instrOfExp_exec hi s
          obtain ⟨ι'', g, hI', -⟩ := f.arith_sound hst.protFresh hI hw h2 (ha : f.arith q.S i = some S') hx
          have hI2 := hI'.setPc s.pc
          have e2 : ((s.setReg rd (e.eval (RV64.Lower.view s))).setPc (s.pc + 4)).setPc s.pc =
              s.setReg rd (e.eval (RV64.Lower.view s)) := hpc0
          rw [e2] at hI2
          exact ⟨_, [], hm, ⟨_, ι'', rfl, by simp [hpc], hI2, fun y hy => (g y hy).trans (hag y hy)⟩, by simp⟩
        · cases hs
          refine ⟨_, [], hm, ?_, by simp⟩
          obtain ⟨ι'', g, hI'⟩ := hI.any hst.protFresh h2 (e.eval (RV64.Lower.view s)) s.pc
          rw [hpc0] at hI'
          exact ⟨_, ι'', rfl, by simp [hpc], hI', fun y hy => (g y hy).trans (hag y hy)⟩
    case «opaque» x ds srcs =>
      obtain ⟨rd, rfl⟩ : ∃ rd, ds = [some rd] := by
        rcases ds with _ | ⟨_ | rd, _ | ⟨_, _⟩⟩ <;> first | exact ⟨rd, rfl⟩ | simp at hs
      simp only at hs
      split at hs
      · cases hs
      rename_i hrd
      have h0 : rd ≠ 0 := fun h => hrd (Or.inl h)
      have h2 : rd ≠ 2 := fun h => hrd (Or.inr h)
      cases hi : instrOf x rd srcs with
      | none => simp [hi] at hs
      | some i =>
      simp only [hi, Option.map_eq_some_iff] at hs
      obtain ⟨S', ha, rfl⟩ := hs
      obtain ⟨hw, hx⟩ := instrOf_exec hi s
      obtain ⟨ι'', g, hI', -⟩ := f.arith_sound hst.protFresh hI hw h2 (ha : f.arith q.S i = some S') hx
      have hI2 := hI'.setPc s.pc
      have e : ((s.setReg rd (x.eval (srcs.map (RV64.Lower.view s).reg))).setPc (s.pc + 4)).setPc s.pc =
          s.setReg rd (x.eval (srcs.map (RV64.Lower.view s).reg)) := setPc_self_setReg s rd _
      rw [e] at hI2
      refine ⟨RV64.Lower.view (s.setReg rd (x.eval (srcs.map (RV64.Lower.view s).reg))), [], ?_,
        ⟨_, ι'', rfl, by simp [hpc], hI2, fun y hy => (g y hy).trans (hag y hy)⟩, by simp⟩
      simp only [MOp.step, RV64.Lower.sem, MState.setRegs]
      rw [RV64.Lower.view_setReg s rd _ h0]
      first | rfl | simp [RV64.Lower.view, State.setReg, State.upd, h0, Ne.symm h0]
    case load d acc a =>
      cases d with
      | none => simp at hs
      | some rd =>
        simp only at hs
        split at hs
        · cases hs
        rename_i hrd
        have h0 : rd ≠ 0 := fun h => hrd (Or.inl h)
        have h2 : rd ≠ 2 := fun h => hrd (Or.inr h)
        cases hop : ldOf acc with
        | none => simp [hop] at hs
        | some op =>
        simp only [hop] at hs
        split at hs
        · -- a doubleword frame slot
          rename_i j hj
          cases hs
          split at hj
          · rename_i hld
            subst hld
            obtain ⟨rs, off, rfl, hslot⟩ := slotOf_some hj
            have hacc : acc = RV64.Lower.acc LdOp.ld.width (RV64.Lower.ldSigned .ld) := by
              have := List.find?_some hop; simpa using this
            subst hacc
            obtain ⟨hok, s', hx, hI', -⟩ := f.slotLoad_sound hst hI h2 (hslot : f.slotAt q.S rs off = some j)
            obtain ⟨hal, rfl⟩ := exec_load_some hx
            have hI2 := hI'.setPc s.pc
            rw [show ((s.setReg rd (loadVal .ld s.mem (ea s rs off))).setPc (s.pc + 4)).setPc s.pc =
              s.setReg rd (loadVal .ld s.mem (ea s rs off)) from setPc_self_setReg s rd _] at hI2
            refine ⟨RV64.Lower.view (s.setReg rd (loadVal .ld s.mem (ea s rs off))),
              [.rd (ea s rs off) LdOp.ld.width], ?_, ⟨_, ι', rfl, by simp [hpc], hI2, hag⟩, ?_⟩
            · simp only [MOp.step, RV64.Lower.sem_accessOk, Bool.true_and, decide_eq_true_eq]
              split
              · rw [RV64.Lower.loadVal_acc, RV64.Lower.view_setReg s rd _ h0]
                rfl
              · rename_i h; exact absurd hal h
            · intro e he
              simp only [List.mem_cons, List.not_mem_nil, or_false] at he
              subst he
              exact hok
          · cases hj
        cases ha : affine q a with
        | none => simp [hop, ha] at hs
        | some a0 =>
        simp only [hop, ha, Option.map_eq_some_iff] at hs
        obtain ⟨S', hl, rfl⟩ := hs
        have hacc : acc = RV64.Lower.acc op.width (RV64.Lower.ldSigned op) := by
          have := List.find?_some hop
          simpa using this
        subst hacc
        have hA := affine_sound rfl hI.regs hpc ha
        obtain ⟨hal, hok, ι'', g, hI'⟩ :=
          f.loadE_sound hst.protFresh hI hA (affine_maxVar ha) (hl : f.loadE q.S op rd a0 = some S') h2 s.pc
        rw [setPc_self_setReg] at hI'
        refine ⟨RV64.Lower.view (s.setReg rd (loadVal op s.mem (a.eval (RV64.Lower.view s)))),
          [.rd (a.eval (RV64.Lower.view s)) op.width], ?_,
          ⟨_, ι'', rfl, by simp [hpc], hI', fun y hy => (g y hy).trans (hag y hy)⟩, ?_⟩
        · simp only [MOp.step, RV64.Lower.sem_accessOk, Bool.true_and, decide_eq_true_eq]
          split
          · rw [RV64.Lower.loadVal_acc, RV64.Lower.view_setReg s rd _ h0]
            rfl
          · rename_i h; exact absurd hal h
        · intro e he
          simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          subst he
          exact hok
    case store acc a v =>
      obtain ⟨r, rfl⟩ : ∃ r, v = .reg (some r) := by
        cases v with
        | reg rr =>
          cases rr with
          | none => simp [step] at hs
          | some r => exact ⟨r, rfl⟩
        | _ => simp [step] at hs
      simp only [step] at hs
      split at hs
      · -- a doubleword frame slot
        rename_i j hj
        cases hs
        split at hj
        · rename_i hacc
          subst hacc
          obtain ⟨rs, off, rfl, hslot⟩ := slotOf_some hj
          obtain ⟨hok, s', hx, hI', -⟩ := f.slotStore_sound (rs2 := r) hst hI (hslot : f.slotAt q.S rs off = some j)
          obtain ⟨hal, rfl⟩ := exec_store_some hx
          have hI2 := hI'.setPc s.pc
          rw [show ((s.setMem (writeLE s.mem (ea s rs off) (s.reg r).toNat StOp.sd.width)).setPc (s.pc + 4)).setPc s.pc =
            s.setMem (writeLE s.mem (ea s rs off) (s.reg r).toNat StOp.sd.width) from rfl] at hI2
          refine ⟨RV64.Lower.view (s.setMem (writeLE s.mem (ea s rs off) (s.reg r).toNat 8)),
            [.wr (ea s rs off) 8], ?_, ⟨_, ι', rfl, by simp [hpc, State.setMem], hI2, hag⟩, ?_⟩
          · simp only [MOp.step, RV64.Lower.sem_accessOk, Bool.true_and, decide_eq_true_eq]
            split
            · rfl
            · rename_i h; exact absurd hal h
          · intro e he
            simp only [List.mem_cons, List.not_mem_nil, or_false] at he
            subst he
            exact hok
        · cases hj
      cases ha : affine q a with
      | none => simp [ha] at hs
      | some a0 =>
      simp only [ha] at hs
      split at hs
      · rename_i hc
        obtain ⟨hacc, hw⟩ := hc
        simp only [Option.map_eq_some_iff] at hs
        obtain ⟨S', hl, rfl⟩ := hs
        obtain ⟨w, rfl, hw'⟩ : ∃ w, acc = RV64.Lower.acc w false ∧ 0 < w := ⟨_, hacc, hw⟩
        have hA := affine_sound rfl hI.regs hpc ha
        obtain ⟨hal, hok, ι'', g, hI'⟩ :=
          f.storeE_sound hst.protFresh hI hA (affine_maxVar ha) hw' (hl : f.storeE q.S w (q.S.reg r) a0 = some S') s.pc
        refine ⟨RV64.Lower.view (s.setMem (writeLE s.mem (a.eval (RV64.Lower.view s)) (s.reg r).toNat w)),
          [.wr (a.eval (RV64.Lower.view s)) w], ?_,
          ⟨_, ι'', rfl, by simp [hpc, State.setMem], hI', fun y hy => (g y hy).trans (hag y hy)⟩, ?_⟩
        · simp only [MOp.step, RV64.Lower.sem_accessOk, Bool.true_and, decide_eq_true_eq]
          split
          · rfl
          · rename_i h; exact absurd hal h
        · intro e he
          simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          subst he
          exact hok
      · cases hs
    case guard c =>
      split at hs
      · rename_i hk
        cases hs
        have hc : c.eval (RV64.Lower.view s) = true :=
          Generic.Known.cond_sound (fun _ _ h => by cases h) (by simp [hpc])
            (fun _ _ h => by cases h) hk
        exact ⟨RV64.Lower.view s, [], by simp [MOp.step, hc], ⟨s, ι', rfl, hpc, hI, hag⟩, by simp⟩
      · cases hs
    case setPc e =>
      cases he : Generic.Known.eval (fun _ => none) q.pc (fun _ => none) e with
      | none => rw [he] at hs; cases hs
      | some v =>
        rw [he] at hs
        cases hs
        have hv : e.eval (RV64.Lower.view s) = v :=
          Generic.Known.eval_sound (fun _ _ h => by cases h) (by simp [hpc])
            (fun _ _ h => by cases h) he
        refine ⟨RV64.Lower.view (s.setPc v), [], by simp [MOp.step, hv]; rfl,
          ⟨s.setPc v, ι', rfl, rfl, hI.setPc v, hag⟩, by simp⟩
  assume := by
    intro q c m hq
    obtain ⟨s, ι', rfl, hpc, hI, hag⟩ := hq
    simp only [transfer, assume, Fn.rules]
    cases hb : brOf c with
    | none => exact ⟨q, rfl, s, ι', rfl, hpc, hI, hag⟩
    | some t =>
      obtain ⟨op, r1, r2⟩ := t
      dsimp only
      cases h1 : q.S.reg r1 with
      | none => exact ⟨q, rfl, s, ι', rfl, hpc, hI, hag⟩
      | some e1 =>
        cases h2 : q.S.reg r2 with
        | none => exact ⟨q, rfl, s, ι', rfl, hpc, hI, hag⟩
        | some e2 =>
          obtain ⟨ι'', g1, g2, gt, gf⟩ := f.branch_sound hst.protFresh hI h1 h2 op
          have hI2 := hI.congr g2 (fun y hy => g1 y (hst.protFresh y hy))
          refine ⟨_, rfl, s, ι'', rfl, hpc, ?_, fun y hy => (g1 y hy).trans (hag y hy)⟩
          rw [brOf_eval hb s]
          cases hev : evalBr op (s.reg r1) (s.reg r2)
          · simpa using hI2.addFacts (gf hev)
          · simpa using hI2.addFacts (gt hev)

/-- An instruction the checker accepted through the lowering, as one step of a run. -/
theorem Fn.flow_step (hst : f.StructSpec) {c : Code} {D : Dom} {Qf : State → Prop}
    (rn : Runner c P D Qf) {k : Nat} {S : STy} {s : State} {ι : Val} {i : Instr}
    (cont : ∀ (S1 : STy) (s' : State) (ι1 : Val) (k' : Nat), s'.pc = f.pcOf k' →
      Inv f T P s0 ι0 S1 s' ι1 F → (∀ y : Nat, y < f.fresh → ι1 y = ι y) →
      f.edge (some k) S1 k' = true → rn.later s')
    (hd : D.mem s.pc) (hI : Inv f T P s0 ι0 S s ι F) (hi : c.instr s.pc = some i)
    (hpc : s.pc = f.pcOf k) (hk : Fn.flowOk f (f.rules k) k S i = true) : rn.R s := by
  obtain ⟨s', q', hok, hx, hq', hpost⟩ :=
    Generic.Transfer.checkInstruction_sound RV64.Lower.isa (transfer f (f.rules k))
      (sound (T := T) (P := P) (s0 := s0) (ι0 := ι0) (F := F) hst k ι)
      (s := s) (q := ⟨S, f.pcOf k⟩) ⟨s, ι, rfl, hpc, hI, fun _ _ => rfl⟩ hk
  obtain ⟨s'', ι', hv, hpc', hI', hag⟩ := hq'
  have key : ∀ a b : State, RV64.Lower.view a = RV64.Lower.view b → a = b := fun a b h => by
    rw [← RV64.Lower.unview_view a, h, RV64.Lower.unview_view]
  have hs := key s' s'' hv
  subst hs
  simp only [Bool.and_eq_true, beq_iff_eq] at hpost
  have hx' : exec i s = some s' := hx
  exact rn.exec hd hI.live hi hok hx' <| rn.later_next _ (cont q'.S s' ι' _ (by rw [hpc', hpost.1]) hI' hag hpost.2)

end NoCompiler.Typed.CtlFlow
