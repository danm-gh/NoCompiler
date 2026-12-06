import NoCompiler.ISA.AArch64.Rel.SoundInstr

/-!
Add/subtract with carry (`adc`, `adcs`, `sbc`, `sbcs`) and `extr`: the symbolic step's result
against upstream's evaluator (`execAddSubCarry`, `exec`'s `extr` case).
-/
namespace NoCompiler.A64.Rel
open NoCompiler.Rel Arm64

/-! ## AddWithCarry with a carry in -/

/-- The carry in as a word. -/
def cinW (c : Bool) : Word := if c then 1 else 0

theorem awc64_res (x y : Word) (c : Bool) : (AddWithCarry64 x y c).1 = x + y + cinW c := by
  simp only [AddWithCarry64, cinW]
  apply BitVec.eq_of_toNat_eq
  cases c <;> simp [BitVec.toNat_setWidth, BitVec.toNat_add] <;> omega

/-- The carry out: with a carry in, the sum wraps exactly when it is at most `x`; without, when
    it is below `x`. -/
theorem awc64_c (x y : Word) (c : Bool) :
    (AddWithCarry64 x y c).2.c =
      (if c then !(x.ult (x + y + cinW c)) else (x + y + cinW c).ult x) := by
  simp only [AddWithCarry64, BitVec.msb_eq_decide, cinW]
  have : x.toNat < 18446744073709551616 := x.isLt
  have : y.toNat < 18446744073709551616 := y.isLt
  cases c <;> simp [BitVec.ult, BitVec.toNat_add, BitVec.toNat_setWidth] <;>
    (try rw [Bool.eq_iff_iff]) <;>
    (try simp only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]) <;> omega

def cin32 (c : Bool) : BitVec 32 := if c then 1 else 0

theorem awc32_res (x y : BitVec 32) (c : Bool) : (AddWithCarry32 x y c).1 = x + y + cin32 c := by
  simp only [AddWithCarry32, cin32]
  apply BitVec.eq_of_toNat_eq
  cases c <;> simp [BitVec.toNat_setWidth, BitVec.toNat_add] <;> omega

theorem awc32_c (x y : BitVec 32) (c : Bool) :
    (AddWithCarry32 x y c).2.c =
      (if c then !(x.ult (x + y + cin32 c)) else (x + y + cin32 c).ult x) := by
  simp only [AddWithCarry32, BitVec.msb_eq_decide, cin32]
  have : x.toNat < 4294967296 := x.isLt
  have : y.toNat < 4294967296 := y.isLt
  cases c <;> simp [BitVec.ult, BitVec.toNat_add, BitVec.toNat_setWidth] <;>
    (try rw [Bool.eq_iff_iff]) <;>
    (try simp only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]) <;> omega

/-! ## The terms -/

theorem b2w_W (ρ : Env) (c : Tm) : (Tm.b2w c).W ρ = cinW (c.B ρ) := by
  simp only [Tm.W, Tm.eval, cinW]
  show (V.w (bool64 (c.B ρ))).W = _
  cases c.B ρ <;> rfl

/-- The second operand as upstream adds it (`~~~y` for the subtractions). -/
def carryY (op : AddSubOp) (y : Word) : Word :=
  match op with
  | .ADD | .ADDS => y
  | .SUB | .SUBS => ~~~y

theorem carryB_W (ρ : Env) (op : AddSubOp) (b : Tm) : (carryB op b).W ρ = carryY op (b.W ρ) := by
  have e : ∀ u : Word, u ^^^ 18446744073709551615#64 = ~~~u := fun u => by rw [← xor_m1]; rfl
  cases op <;> simp [carryB, carryY, nf_W, evalR, e]

theorem carryT_W (ρ : Env) (op : AddSubOp) (a b c : Tm) :
    (carryT op a b c).W ρ = a.W ρ + carryY op (b.W ρ) + cinW (c.B ρ) := by
  simp only [carryT, nf_W, Tm.W_rop, evalR, b2w_W, carryB_W]

theorem evalAddSub_carry64 (op : AddSubOp) (x y : Word) (c : Bool) :
    evalAddSub .W64 op x y (some c) =
      ((AddWithCarry64 x (carryY op y) c).1,
        match op with
        | .ADD | .SUB => none
        | .ADDS | .SUBS => some (AddWithCarry64 x (carryY op y) c).2) := by
  cases op <;> rfl

theorem evalAddSub_carry32 (op : AddSubOp) (x y : Word) (c : Bool) :
    evalAddSub .W32 op x y (some c) =
      (((AddWithCarry32 (x.truncate 32) ((carryY op y).truncate 32) c).1).zeroExtend 64,
        match op with
        | .ADD | .SUB => none
        | .ADDS | .SUBS => some (AddWithCarry32 (x.truncate 32) ((carryY op y).truncate 32) c).2) := by
  cases op <;> simp only [evalAddSub, carryY, BitVec.truncate_eq_setWidth] <;>
    simp [BitVec.setWidth_not]

theorem setWidth32_carry (a b : Word) (c : Bool) :
    (a + b + cinW c).setWidth 32 = a.setWidth 32 + b.setWidth 32 + cin32 c := by
  apply BitVec.eq_of_toNat_eq
  cases c <;> simp [cinW, cin32, BitVec.toNat_setWidth, BitVec.toNat_add] <;> omega

theorem sw32_not (y : Word) : (~~~y).setWidth 32 = ~~~(y.setWidth 32) := by
  simp [BitVec.setWidth_not]

theorem carryY_weq32 (op : AddSubOp) {u v : Word} (h : u.setWidth 32 = v.setWidth 32) :
    (carryY op u).setWidth 32 = (carryY op v).setWidth 32 := by
  cases op <;> simp only [carryY, h, sw32_not]

/-! ## The state after the instruction -/

/-- What upstream's add/subtract with carry does with its operands `x`, `y` and carry `c`. -/
def acState (w : Width) (op : AddSubOp) (rd : Arm64.Reg) (x y : Word) (c : Bool)
    (s : Arm64.State) : Arm64.State :=
  let r := evalAddSub w op x y (some c)
  (match r.2 with
   | some ps => (s.writeReg w rd r.1).setPState ps
   | none => s.writeReg w rd r.1).advancePC

theorem exec_addSubCarry (w : Width) (op : AddSubOp) (rd rn rm : Arm64.Reg) (s : Arm64.State) :
    exec (.addSubCarry w op rd rn rm) s =
      acState w op rd (s.readReg w rn) (s.readReg w rm) s.pstate.c s := by
  simp only [A64.exec, execInstWithSvc, execAddSubCarry, acState]; rfl

theorem carry_fst (ρ : Env) (w : Width) (op : AddSubOp) {a b c : Tm} {x y : Word} {cin : Bool}
    (ha : WEq w (a.W ρ) x) (hb : WEq w (b.W ρ) y) (hc : c.B ρ = cin) :
    WEq w ((carryT op a b c).W ρ) (evalAddSub w op x y (some cin)).1 := by
  rw [carryT_W, hc]
  cases w
  · simp only [WEq] at ha hb ⊢
    rw [evalAddSub_carry32, awc32_res]
    simp only [BitVec.truncate_eq_setWidth, setWidth32_zext, setWidth32_carry, ha,
      carryY_weq32 op hb]
  · simp only [WEq] at ha hb ⊢
    subst ha hb
    rw [evalAddSub_carry64, awc64_res]

theorem rep_carryFlags64 {ρ : Env} {σ : Side} {s : Arm64.State} (h : Rep ρ σ s) {a r c : Tm}
    {x y : Word} {cin : Bool} (ha : a.W ρ = x) (hr : r.W ρ = x + y + cinW cin)
    (hc : c.B ρ = cin) :
    Rep ρ (carryFlags σ .W64 a r c) (s.setPState (AddWithCarry64 x y cin).2) := by
  have hn := awc64_n x y cin
  have hz := awc64_z x y cin
  have hcc := awc64_c x y cin
  simp only [awc64_res] at hn hz
  simp only [carryFlags]
  apply rep_setFl h <;> intro hb' <;>
    simp only [B_nfBr, B_nfNot, B_andB, B_asB, B_nfIte, evalBr, Tm.W_lit, ha, hr, hc, slt_zero,
      unk_isB] at hb' ⊢
  all_goals first
    | exact hn.symm | exact hz.symm | exact hcc.symm | cases hb' | (rw [hcc, hz]; rfl)

theorem rep_carryFlags32 {ρ : Env} {σ : Side} {s : Arm64.State} (h : Rep ρ σ s) {a r c : Tm}
    {X Y : BitVec 32} {cin : Bool} (ha : (a.W ρ).setWidth 32 = X)
    (hr : (r.W ρ).setWidth 32 = X + Y + cin32 cin) (hc : c.B ρ = cin) :
    Rep ρ (carryFlags σ .W32 a r c) (s.setPState (AddWithCarry32 X Y cin).2) := by
  have hn := awc32_n X Y cin
  have hz := awc32_z X Y cin
  have hcc := awc32_c X Y cin
  simp only [awc32_res] at hn hz
  have zxr : (zx32T r).W ρ = (X + Y + cin32 cin).setWidth 64 := by rw [zx32T_W, hr]
  have sxr : (sx32T r).W ρ = (X + Y + cin32 cin).signExtend 64 := by rw [sx32T_W, hr]
  have zxa : (zx32T a).W ρ = X.setWidth 64 := by rw [zx32T_W, ha]
  have ult32 : ∀ u v : BitVec 32, (u.setWidth 64).ult (v.setWidth 64) = u.ult v := by
    intro u v; simp [BitVec.ult, BitVec.toNat_setWidth]; omega
  have hz' : ((X + Y + cin32 cin).setWidth 64 == 0) = (AddWithCarry32 X Y cin).2.z := by
    rw [hz]; exact zext32_beq _ 0
  simp only [carryFlags]
  apply rep_setFl h <;> intro hb' <;>
    simp only [B_nfBr, B_nfNot, B_andB, B_asB, B_nfIte, evalBr, Tm.W_lit, zxr, sxr, zxa, hc, ult32,
      slt_zero32, unk_isB] at hb' ⊢
  all_goals first
    | exact hn.symm | exact hz' | exact hcc.symm | cases hb' | (rw [hcc, hz']; rfl) | rw [hcc, hz']

theorem rep_acState {ρ : Env} {σ : Side} {s : Arm64.State} (h : Rep ρ σ s) {p : Word}
    (hp : s.pc = p) (w : Width) (op : AddSubOp) (rd : Arm64.Reg) {a b c : Tm} {x y : Word}
    {cin : Bool} (ha : WEq w (a.W ρ) x) (hb : WEq w (b.W ρ) y) (hc : c.B ρ = cin) :
    Rep ρ { carryRes σ w op rd a b c with pc := some (p + 4) } (acState w op rd x y cin s) := by
  have h1 := rep_wrW h w rd (carry_fst ρ w op ha hb hc)
  have hp1 : (s.writeReg w rd (evalAddSub w op x y (some cin)).1).pc = p := by
    rw [← hp]; cases rd <;> rfl
  unfold acState carryRes
  cases w
  · rw [evalAddSub_carry32] at h1 hp1 ⊢
    simp only [WEq] at ha hb
    have hr : ((carryT op a b c).W ρ).setWidth 32 =
        x.truncate 32 + (carryY op y).truncate 32 + cin32 cin := by
      rw [carryT_W, hc, setWidth32_carry, ha, carryY_weq32 op hb]
    cases op <;> simp only
    · exact rep_advance h1 hp1
    · exact rep_advance (rep_carryFlags32 h1 (by rw [ha]) hr hc) hp1
    · exact rep_advance h1 hp1
    · exact rep_advance (rep_carryFlags32 h1 (by rw [ha]) hr hc) hp1
  · rw [evalAddSub_carry64] at h1 hp1 ⊢
    simp only [WEq] at ha hb
    have hr : (carryT op a b c).W ρ = x + carryY op y + cinW cin := by
      rw [carryT_W, hc, ha, hb]
    cases op <;> simp only
    · exact rep_advance h1 hp1
    · exact rep_advance (rep_carryFlags64 h1 ha hr hc) hp1
    · exact rep_advance h1 hp1
    · exact rep_advance (rep_carryFlags64 h1 ha hr hc) hp1

/-! ## extr -/

theorem extr64_or (n m : BitVec 64) (k : Nat) (hk0 : 0 < k) (hk : k < 64) :
    ((n ++ m) >>> k).truncate 64 = (m >>> k) ||| (n <<< (64 - k)) := by
  ext i hi
  simp only [BitVec.truncate_eq_setWidth, BitVec.getElem_setWidth, BitVec.getElem_or,
    BitVec.getElem_ushiftRight, BitVec.getLsbD_ushiftRight, BitVec.getElem_shiftLeft,
    BitVec.getLsbD_append]
  by_cases h : k + i < 64
  · have h2 : i < 64 - k := by omega
    simp [h, h2]
  · have h2 : ¬ i < 64 - k := by omega
    have e : k + i - 64 = i - (64 - k) := by omega
    simp [h, h2, e, BitVec.getLsbD_of_ge m (k + i) (by omega),
      BitVec.getLsbD_eq_getElem (show i - (64 - k) < 64 by omega)]

theorem extr64_zero (n m : BitVec 64) : ((n ++ m) >>> 0).truncate 64 = m := by
  ext i hi
  simp only [BitVec.ushiftRight_zero, BitVec.truncate_eq_setWidth, BitVec.getElem_setWidth]
  rw [BitVec.getLsbD_append]; simp [hi, BitVec.getLsbD_eq_getElem hi]

theorem exec_extr64 (rd rn rm : Arm64.Reg) (lsb : Nat) (s : Arm64.State) :
    exec (.extr .W64 rd rn rm lsb) s =
      (s.writeReg .W64 rd (((s.readReg64 rn ++ s.readReg64 rm) >>> (lsb % 64)).truncate 64)).advancePC := by
  simp only [A64.exec, execInstWithSvc]

theorem extrT_W {ρ : Env} {σ : Side} {s : Arm64.State} (h : Rep ρ σ s) (rn rm : Arm64.Reg)
    (lsb : Nat) {t : Tm} (ht : extrT σ .W64 rn rm lsb = some t) :
    t.W ρ = ((s.readReg64 rn ++ s.readReg64 rm) >>> (lsb % 64)).truncate 64 := by
  simp only [extrT] at ht
  have hk : lsb % 64 < 64 := Nat.mod_lt _ (by decide)
  split at ht
  · rename_i h0
    cases ht; rw [h0, extr64_zero, rd64_W h]
  · rename_i h0
    have hk0 : 0 < lsb % 64 := Nat.pos_of_ne_zero h0
    rw [extr64_or _ _ _ hk0 hk]
    split at ht
    · rename_i e
      cases ht; subst e
      simp only [W_nfSh, evalSh, rd64_W h, BitVec.rotateRight_def, Nat.mod_eq_of_lt hk]
    · cases ht
      simp only [nf_W, Tm.W_rop, evalR, W_nfSh, evalSh, rd64_W h]

/-! ## Coverage -/

section
variable {ld : LdOp → Tm → Tm → Tm} {ρ : Env} {σ : Side} {s : Arm64.State} {p : Word}

theorem cov_addSubCarry (C : Ctx ld ρ σ s p) (w : Width) (op : AddSubOp) (rd rn rm : Arm64.Reg) :
    Cov ρ (exec (.addSubCarry w op rd rn rm) s) (step1 ld p (.addSubCarry w op rd rn rm) σ) := by
  rw [exec_addSubCarry]
  show Cov ρ _ (match flagT σ slotC with
    | some c => Res.next { carryRes σ w op rd (rd64 σ rn) (rd64 σ rm) c with pc := some (p + 4) }
    | none => .stuck)
  cases hc : flagT σ slotC with
  | none => trivial
  | some c =>
    have hcB : c.B ρ = s.pstate.c := flagT_sound C.rep (j := 2) (by decide) hc
    exact rep_acState C.rep C.pc w op rd (rd64_weq C.rep w rn) (rd64_weq C.rep w rm) hcB

theorem cov_extr (C : Ctx ld ρ σ s p) (w : Width) (rd rn rm : Arm64.Reg) (lsb : Nat) :
    Cov ρ (exec (.extr w rd rn rm lsb) s) (step1 ld p (.extr w rd rn rm lsb) σ) := by
  show Cov ρ _ (match extrT σ w rn rm lsb with
    | some t => Res.next { wrW σ w rd t with pc := some (p + 4) }
    | none => .stuck)
  cases w with
  | W32 => trivial
  | W64 =>
    cases ht : extrT σ .W64 rn rm lsb with
    | none => trivial
    | some t =>
      rw [exec_extr64]
      exact rep_wr1 C.rep C.pc .W64 rd (WEq.of_eq (extrT_W C.rep rn rm lsb ht))

end

end NoCompiler.A64.Rel
