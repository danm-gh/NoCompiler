import NoCompiler.Armv7em.Lower.LoadBlock
import NoCompiler.Armv7em.Lower.Move
import NoCompiler.Armv7em.Lower.Fields
import NoCompiler.Armv7em.Lower.Memory

namespace NoCompiler.Armv7em

open Shared

namespace Lower

def lower : Instr → Option (List Op)
  | .nop width => some (fallthrough width)
  | .it firstCond mask => some (enterIT firstCond mask)
  | .b imm width => some (branch imm width)
  | .bCond cond imm width => some (conditionalBranch cond imm width)
  | .cbz nz rn imm => some (compareBranch nz rn imm)
  | .bl imm => some (branchLink imm)
  | .bx rm => some (branchExchange rm)
  | .blx rm => some (branchLinkExchange rm)
  | .movReg rd rm sf width => some (registerMove rd rm sf width)
  | .movt rd imm => some (moveTop rd imm)
  | .movImm rd value sf sup carry width => some (moveImmediate rd value sf sup carry width)
  | .mvnImm rd value sf carry => some (moveImmediate rd (~~~value) sf false carry 4)
  | .addImm rd rn imm sf sup width =>
    some (arithmeticImmediate rd (readReg rn) (.lit imm) false true sf sup width)
  | .subImm rd rn imm sf sup width =>
    some (arithmeticImmediate rd (readReg rn) (.lit (~~~imm)) true true sf sup width)
  | .rsbImm rd rn imm sf sup width =>
    some (arithmeticImmediate rd (.not (readReg rn)) (.lit imm) true false sf sup width)
  | .shiftImm st rd rm amt sf sup width => some (shiftedWrite st rd rm amt sf sup width)
  | .mvnReg rd rm st amt sf sup width => some (shiftedNot rd rm st amt sf sup width)
  | .logReg op rd rn rm st amt sf sup width => some (shiftedLog op rd rn rm st amt sf sup width)
  | .bfc rd lsb msb => some (clearBits rd lsb msb)
  | .bfi rd rn lsb msb => some (insertBits rd rn lsb msb)
  | .bfx signed rd rn lsb wm1 => some (extractBits signed rd rn lsb wm1)
  | .adcReg rd rn rm st amt sf sup width => some (shiftedCarry false rd rn rm st amt sf sup width)
  | .sbcReg rd rn rm st amt sf sup width => some (shiftedCarry true rd rn rm st amt sf sup width)
  | .addReg rd rn rm st amt sf sup width => some (shiftedAdd rd rn rm st amt sf sup width)
  | .subReg rd rn rm st amt sf sup width => some (shiftedSub rd rn rm st amt sf sup width)
  | .rsbReg rd rn rm st amt sf => some (shiftedRsb rd rn rm st amt sf)
  | .cmpReg rn rm st amt width => some (compareShifted true rn rm st amt width)
  | .cmnReg rn rm st amt width => some (compareShifted false rn rm st amt width)
  | .tstReg rn rm st amt width => some (testShifted rn rm st amt width)
  | .logImm op rd rn imm sf carry =>
    some (writeValue rd (logExpression op (readReg rn) (.lit imm)) sf false carry 4)
  | .mul rd rn rm sf sup width =>
    some (writeValue rd (.bin .mul (readReg rn) (readReg rm)) sf sup none width)
  | .mla rd rn rm ra =>
    some (writeValue rd (.bin .add (.bin .mul (readReg rn) (readReg rm)) (readReg ra)) false false none 4)
  | .mls rd rn rm ra =>
    some (writeValue rd (.bin .sub (readReg ra) (.bin .mul (readReg rn) (readReg rm))) false false none 4)
  | .cmpImm rn imm width => some (compareImmediate rn (~~~imm) true width)
  | .cmnImm rn imm => some (compareImmediate rn imm false 4)
  | .tstImm rn imm carry => some (testImmediate rn imm carry)
  | .adr rd imm width => some (adr rd imm width)
  | .ldrLit size signed rt imm width =>
    if rt = Reg4.pc ∨ rt = Reg4.sp then none else some (loadLiteral size signed rt imm width)
  | .ldr size signed rt rn mode width =>
    if rt = Reg4.pc ∨ rt = Reg4.sp then none else some (loadReg size signed rt rn mode width)
  | .str size rt rn mode width => some (store size rt rn mode width)
  | .pop rl width => some (pop rl width)
  | .ldm rn rl wb width => some (ldm rn rl wb width)
  | .push rl width => some (push rl width)
  | .stm rn rl wb width => some (stm rn rl wb width)
  | .strd rt rt2 rn mode => some (storeDual rt rt2 rn mode)
  | .ldrd rt rt2 rn mode => some (loadDual rt rt2 rn mode)
  | _ => none

private theorem outcome (prof : Profile) (i : Instr) (ops : List Op) (s : State)
    (hl : lower i = some ops) :
    (MOp.run sem ops (view s)).1 = (exec prof i s).elim .fault (fun s' => .ok (view s')) := by
  cases i <;> simp [lower] at hl
  case nop width => subst ops; rw [nop_run, nop_exec]; rfl
  case it firstCond mask => subst ops; rw [enterIT_run prof]
  case b imm width => subst ops; rw [branch_run prof]
  case bCond cond imm width => subst ops; rw [conditionalBranch_run prof]
  case cbz nz rn imm => subst ops; rw [compareBranch_run prof]
  case bl imm => subst ops; rw [branchLink_run prof]
  case bx rm => subst ops; rw [branchExchange_run prof]
  case blx rm => subst ops; rw [branchLinkExchange_run prof]
  case movImm rd value sf sup carry width =>
    subst ops
    rw [moveImmediate_run, movImm_exec]
  case mvnImm rd value sf carry =>
    subst ops
    rw [moveImmediate_run, mvnImm_exec]
  case addImm rd rn imm sf sup width =>
    subst ops
    rw [addImm_exec]
    exact congrArg Prod.fst (arithmetic_run rd rn false imm false true sf sup width s)
  case subImm rd rn imm sf sup width =>
    subst ops
    rw [subImm_exec]
    exact congrArg Prod.fst (arithmetic_run rd rn false (~~~imm) true true sf sup width s)
  case rsbImm rd rn imm sf sup width =>
    subst ops
    rw [rsbImm_exec]
    exact congrArg Prod.fst (arithmetic_run rd rn true imm true false sf sup width s)
  case movReg rd rm sf width => subst ops; rw [registerMove_run prof]
  case movt rd imm => subst ops; rw [moveTop_run prof]
  case shiftImm st rd rm amt sf sup width => subst ops; rw [shiftedWrite_run prof]
  case mvnReg rd rm st amt sf sup width => subst ops; rw [shiftedNot_run prof]
  case logReg op rd rn rm st amt sf sup width => subst ops; rw [shiftedLog_run prof]
  case bfc rd lsb msb => subst ops; rw [clearBits_run prof]
  case bfi rd rn lsb msb => subst ops; rw [insertBits_run prof]
  case bfx signed rd rn lsb wm1 => subst ops; rw [extractBits_run prof]
  case adcReg rd rn rm st amt sf sup width => subst ops; rw [shiftedAdc_run prof]
  case sbcReg rd rn rm st amt sf sup width => subst ops; rw [shiftedSbc_run prof]
  case addReg rd rn rm st amt sf sup width => subst ops; rw [shiftedAdd_run prof]
  case subReg rd rn rm st amt sf sup width => subst ops; rw [shiftedSub_run prof]
  case rsbReg rd rn rm st amt sf => subst ops; rw [shiftedRsb_run prof]
  case cmpReg rn rm st amt width => subst ops; rw [cmpShifted_run prof]
  case cmnReg rn rm st amt width => subst ops; rw [cmnShifted_run prof]
  case tstReg rn rm st amt width => subst ops; rw [tstShifted_run prof]
  case logImm op rd rn imm sf carry => subst ops; rw [logImmediate_run prof]
  case mul rd rn rm sf sup width => subst ops; rw [multiply_run prof]
  case mla rd rn rm ra => subst ops; rw [multiplyAdd_run prof]
  case mls rd rn rm ra => subst ops; rw [multiplySub_run prof]
  case cmpImm rn imm width => subst ops; rw [cmpImmediate_run prof]
  case cmnImm rn imm => subst ops; rw [cmnImmediate_run prof]
  case tstImm rn imm carry => subst ops; rw [tstImmediate_run prof]
  case adr rd imm width => subst ops; rw [adr_run prof]
  case ldrLit size signed rt imm width =>
    obtain ⟨⟨hpc, hsp⟩, rfl⟩ := hl
    rw [loadLiteral_run prof _ _ _ _ _ _ hpc hsp]
  case ldr size signed rt rn mode width =>
    obtain ⟨⟨hpc, hsp⟩, rfl⟩ := hl
    rw [loadReg_run prof _ _ _ _ _ _ _ hpc hsp]
  case str size rt rn mode width => subst ops; rw [store_run prof]
  case pop rl width => subst ops; rw [pop_run prof]
  case ldm rn rl wb width => subst ops; rw [ldm_run prof]
  case push rl width => subst ops; rw [push_run prof]
  case stm rn rl wb width => subst ops; rw [stm_run prof]
  case strd rt rt2 rn mode => subst ops; rw [storeDual_run prof]
  case ldrd rt rt2 rn mode => subst ops; rw [loadDual_run prof]

/-- Shared lowering for the opcode classes with an established exact correspondence. -/
def isa (prof : Profile) : IsaLowering 32 where
  State := State
  Instr := Instr
  R := Reg
  X := Opaque
  A := Aux
  I := sem
  view := view
  unview := unview
  unview_view := unview_view
  exec := exec prof
  InstrOk := InstrOk prof
  handoff := fun _ _ => none
  handoffOk := fun _ _ => True
  lower := lower
  lower_exact := by
    intro i ops s hl
    rw [outcome prof i ops s hl]
    cases exec prof i s <;> rfl
  lower_access := by
    intro i ops s P hl hnf
    simp only [implies_true, and_true]
    cases i <;> simp [lower] at hl
    case nop width =>
      subst ops
      rw [nop_run]
      simp [nop_ok]
    case b imm width =>
      subst ops
      rw [branch_run prof] at hnf ⊢
      have hex : exec prof (.b imm width) s ≠ none := by
        intro he
        exact hnf (by rw [he]; rfl)
      simp [branch_ok prof P imm width s hex]
    case bCond cond imm width =>
      subst ops
      rw [conditionalBranch_run prof] at hnf ⊢
      have hex : exec prof (.bCond cond imm width) s ≠ none := by
        intro he
        exact hnf (by rw [he]; rfl)
      simp [conditionalBranch_ok prof P cond imm width s hex]
    case cbz nz rn imm =>
      subst ops
      rw [compareBranch_run prof] at hnf ⊢
      have hex : exec prof (.cbz nz rn imm) s ≠ none := by
        intro he
        exact hnf (by rw [he]; rfl)
      simp [compareBranch_ok prof P nz rn imm s hex]
    case bl imm =>
      subst ops
      rw [branchLink_run prof] at hnf ⊢
      have hex : exec prof (.bl imm) s ≠ none := by
        intro he
        exact hnf (by rw [he]; rfl)
      simp [linkBranches_ok prof P (.bl imm) s rfl hex]
    case bx rm =>
      subst ops
      rw [branchExchange_run prof] at hnf ⊢
      have hex : exec prof (.bx rm) s ≠ none := by
        intro he
        exact hnf (by rw [he]; rfl)
      simp [linkBranches_ok prof P (.bx rm) s rfl hex]
    case blx rm =>
      subst ops
      rw [branchLinkExchange_run prof] at hnf ⊢
      have hex : exec prof (.blx rm) s ≠ none := by
        intro he
        exact hnf (by rw [he]; rfl)
      simp [linkBranches_ok prof P (.blx rm) s rfl hex]
    case it firstCond mask =>
      subst ops
      rw [enterIT_run prof] at hnf ⊢
      have hex : exec prof (.it firstCond mask) s ≠ none := by
        intro he
        exact hnf (by rw [he]; rfl)
      simp [enterIT_ok prof P firstCond mask s hex]
    case movImm rd value sf sup carry width =>
      subst ops
      rw [moveImmediate_run]
      simp [InstrOk, access, Instr.feature, Instr.isBranch, Profile.allowsFeature]
    case mvnImm rd value sf carry =>
      subst ops
      rw [moveImmediate_run]
      simp [InstrOk, access, Instr.feature, Instr.isBranch, Profile.allowsFeature]
    case addImm rd rn imm sf sup width =>
      subst ops
      rw [show MOp.run sem (arithmeticImmediate rd (readReg rn) (.lit imm) false true sf sup width) (view s) =
        _ from arithmetic_run rd rn false imm false true sf sup width s]
      simp [InstrOk, access, Instr.feature, Instr.isBranch, Profile.allowsFeature]
    case subImm rd rn imm sf sup width =>
      subst ops
      rw [show MOp.run sem (arithmeticImmediate rd (readReg rn) (.lit (~~~imm)) true true sf sup width) (view s) =
        _ from arithmetic_run rd rn false (~~~imm) true true sf sup width s]
      simp [InstrOk, access, Instr.feature, Instr.isBranch, Profile.allowsFeature]
    case rsbImm rd rn imm sf sup width =>
      subst ops
      rw [show MOp.run sem (arithmeticImmediate rd (.not (readReg rn)) (.lit imm) true false sf sup width) (view s) =
        _ from arithmetic_run rd rn true imm true false sf sup width s]
      simp [InstrOk, access, Instr.feature, Instr.isBranch, Profile.allowsFeature]
    case movReg rd rm sf width =>
      subst ops
      rw [registerMove_run prof] at hnf ⊢
      have hex : exec prof (.movReg rd rm sf width) s ≠ none := by
        intro he
        exact hnf (by rw [he]; rfl)
      simp [registerMove_ok prof P rd rm sf width s hex]
    case movt rd imm =>
      subst ops
      rw [moveTop_run prof]
      simp [InstrOk, access, Instr.feature, Instr.isBranch, Profile.allowsFeature]
    case shiftImm st rd rm amt sf sup width =>
      subst ops
      rw [shiftedWrite_run prof]
      simp [InstrOk, access, Instr.feature, Instr.isBranch, Profile.allowsFeature]
    case mvnReg rd rm st amt sf sup width =>
      subst ops
      rw [shiftedNot_run prof]
      simp [InstrOk, access, Instr.feature, Instr.isBranch, Profile.allowsFeature]
    case logReg op rd rn rm st amt sf sup width =>
      subst ops
      rw [shiftedLog_run prof]
      simp [InstrOk, access, Instr.feature, Instr.isBranch, Profile.allowsFeature]
    case bfc rd lsb msb =>
      subst ops
      rw [clearBits_run prof]
      simp [InstrOk, access, Instr.feature, Instr.isBranch, Profile.allowsFeature]
    case bfi rd rn lsb msb =>
      subst ops
      rw [insertBits_run prof]
      simp [InstrOk, access, Instr.feature, Instr.isBranch, Profile.allowsFeature]
    case bfx signed rd rn lsb wm1 =>
      subst ops
      rw [extractBits_run prof]
      simp [InstrOk, access, Instr.feature, Instr.isBranch, Profile.allowsFeature]
    case adcReg rd rn rm st amt sf sup width =>
      subst ops
      rw [shiftedAdc_run prof]
      simp [InstrOk, access, Instr.feature, Instr.isBranch, Profile.allowsFeature]
    case sbcReg rd rn rm st amt sf sup width =>
      subst ops
      rw [shiftedSbc_run prof]
      simp [InstrOk, access, Instr.feature, Instr.isBranch, Profile.allowsFeature]
    case addReg rd rn rm st amt sf sup width =>
      subst ops
      rw [shiftedAdd_run prof]
      simp [InstrOk, access, Instr.feature, Instr.isBranch, Profile.allowsFeature]
    case subReg rd rn rm st amt sf sup width =>
      subst ops
      rw [shiftedSub_run prof]
      simp [InstrOk, access, Instr.feature, Instr.isBranch, Profile.allowsFeature]
    case rsbReg rd rn rm st amt sf =>
      subst ops
      rw [shiftedRsb_run prof]
      simp [InstrOk, access, Instr.feature, Instr.isBranch, Profile.allowsFeature]
    case cmpReg rn rm st amt width =>
      subst ops
      rw [cmpShifted_run prof]
      simp [InstrOk, access, Instr.feature, Instr.isBranch, Profile.allowsFeature]
    case cmnReg rn rm st amt width =>
      subst ops
      rw [cmnShifted_run prof]
      simp [InstrOk, access, Instr.feature, Instr.isBranch, Profile.allowsFeature]
    case tstReg rn rm st amt width =>
      subst ops
      rw [tstShifted_run prof]
      simp [InstrOk, access, Instr.feature, Instr.isBranch, Profile.allowsFeature]
    case logImm op rd rn imm sf carry =>
      subst ops
      rw [logImmediate_run prof]
      simp [InstrOk, access, Instr.feature, Instr.isBranch, Profile.allowsFeature]
    case mul rd rn rm sf sup width =>
      subst ops
      rw [multiply_run prof]
      simp [InstrOk, access, Instr.feature, Instr.isBranch, Profile.allowsFeature]
    case mla rd rn rm ra =>
      subst ops
      rw [multiplyAdd_run prof]
      simp [InstrOk, access, Instr.feature, Instr.isBranch, Profile.allowsFeature]
    case mls rd rn rm ra =>
      subst ops
      rw [multiplySub_run prof]
      simp [InstrOk, access, Instr.feature, Instr.isBranch, Profile.allowsFeature]
    case cmpImm rn imm width =>
      subst ops
      rw [cmpImmediate_run prof]
      simp [InstrOk, access, Instr.feature, Instr.isBranch, Profile.allowsFeature]
    case cmnImm rn imm =>
      subst ops
      rw [cmnImmediate_run prof]
      simp [InstrOk, access, Instr.feature, Instr.isBranch, Profile.allowsFeature]
    case tstImm rn imm carry =>
      subst ops
      rw [tstImmediate_run prof]
      simp [InstrOk, access, Instr.feature, Instr.isBranch, Profile.allowsFeature]
    case adr rd imm width =>
      subst ops
      rw [adr_run prof]
      simp [adr_ok]
    case ldrLit size signed rt imm width =>
      obtain ⟨⟨hpc, hsp⟩, rfl⟩ := hl
      rw [loadLiteral_run prof _ _ _ _ _ _ hpc hsp] at hnf ⊢
      cases hex : exec prof (.ldrLit size signed rt imm width) s with
      | none => simp [hex] at hnf
      | some _ => simpa [hex] using loadLiteral_ok prof P size signed rt imm width s hpc
    case ldr size signed rt rn mode width =>
      obtain ⟨⟨hpc, hsp⟩, rfl⟩ := hl
      rw [loadReg_run prof _ _ _ _ _ _ _ hpc hsp] at hnf ⊢
      cases hex : exec prof (.ldr size signed rt rn mode width) s with
      | none => simp [hex] at hnf
      | some _ => simpa [hex] using loadReg_ok prof P size signed rt rn mode width s hpc
    case str size rt rn mode width =>
      subst ops
      rw [store_run prof] at hnf ⊢
      cases hex : exec prof (.str size rt rn mode width) s with
      | none => simp [hex] at hnf
      | some _ => simpa [hex] using store_ok prof P size rt rn mode width s
    case pop rl width =>
      subst ops
      rw [pop_run prof] at hnf ⊢
      have hex : exec prof (.pop rl width) s ≠ none := by
        intro he
        exact hnf (by rw [he]; rfl)
      exact pop_access prof P rl width s hex
    case ldm rn rl wb width =>
      subst ops
      rw [ldm_run prof] at hnf ⊢
      have hex : exec prof (.ldm rn rl wb width) s ≠ none := by
        intro he
        exact hnf (by rw [he]; rfl)
      exact ldm_access prof P rn rl wb width s hex
    case push rl width =>
      subst ops
      rw [push_run prof] at hnf ⊢
      have hex : exec prof (.push rl width) s ≠ none := by
        intro he
        exact hnf (by rw [he]; rfl)
      exact push_access prof P rl width s hex
    case stm rn rl wb width =>
      subst ops
      rw [stm_run prof] at hnf ⊢
      have hex : exec prof (.stm rn rl wb width) s ≠ none := by
        intro he
        exact hnf (by rw [he]; rfl)
      exact stm_access prof P rn rl wb width s hex
    case strd rt rt2 rn mode =>
      subst ops
      rw [storeDual_run prof] at hnf ⊢
      cases hex : exec prof (.strd rt rt2 rn mode) s with
      | none => simp [hex] at hnf
      | some _ => simpa [hex] using storeDual_ok prof P rt rt2 rn mode s
    case ldrd rt rt2 rn mode =>
      subst ops
      rw [loadDual_run prof] at hnf ⊢
      cases hex : exec prof (.ldrd rt rt2 rn mode) s with
      | none => simp [hex] at hnf
      | some _ => simpa [hex] using loadDual_ok prof P rt rt2 rn mode s
  lower_sys := by
    intro i ops s hl
    rw [outcome prof i ops s hl]
    cases exec prof i s <;> rfl

end Lower
end NoCompiler.Armv7em
