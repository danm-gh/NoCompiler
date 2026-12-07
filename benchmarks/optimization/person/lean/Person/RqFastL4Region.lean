import Person.RqFastL4Tab
import Person.RqFastL4Rel
import Person.RqGoals
import NoCompiler.Rel.Replacement.Mixed.DeadHand

/-!
# person requant, fast candidate at 0x8dbf4: the region theorem

`region_equiv`: the region's equivalence on the fixed-width machine (`RegionEqV`), from states
equal but for memory and meeting the original's signature (the ranges, the input precondition
H-pre at the call), observing every register but a1–a7. It is `regionEqV_typed` with the path
check `checkVH` (the table and the 12 goals by `bv_decide`, `Person.RqGoals`), through
`regionEqV_typedH` (Rel/Replacement/Mixed/DeadHand). Axioms: the standard ones, `bv_decide`'s native axioms
(the 12 goals) and `native_decide`'s (the checks here, `rel_ok`, `tab_ok`: `nocompiler.native`;
guarded by `Person.NativeGuard`).
-/

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option nocompiler.native true

namespace Person.RqFastL4
open NoCompiler NoCompiler.Rel NoCompiler.Rel.ReplaceCtxRV64 NoCompiler.Rel.ReplaceMixed

theorem hg_slow_1_ok : HandGoal hg_slow_1 := @Person.RqGoals.slow_1
theorem hg_goal_2_ok : HandGoal hg_goal_2 := @Person.RqGoals.goal_2
theorem hg_goal_3_ok : HandGoal hg_goal_3 := @Person.RqGoals.goal_3
theorem hg_goal_4_ok : HandGoal hg_goal_4 := @Person.RqGoals.goal_4
theorem hg_goal_5_ok : HandGoal hg_goal_5 := @Person.RqGoals.goal_5
theorem hg_goal_6_ok : HandGoal hg_goal_6 := @Person.RqGoals.goal_6
theorem hg_goal_7_ok : HandGoal hg_goal_7 := @Person.RqGoals.goal_7
theorem hg_goal_8_ok : HandGoal hg_goal_8 := @Person.RqGoals.goal_8
theorem hg_goal_9_ok : HandGoal hg_goal_9 := @Person.RqGoals.goal_9
theorem hg_goal_10_ok : HandGoal hg_goal_10 := @Person.RqGoals.goal_10
theorem hg_goal_11_ok : HandGoal hg_goal_11 := @Person.RqGoals.goal_11
theorem hg_goal_12_ok : HandGoal hg_goal_12 := @Person.RqGoals.goal_12
theorem hand_ok : HandOk hand := (HandOk.cons hg_slow_1_ok (HandOk.cons hg_goal_2_ok (HandOk.cons hg_goal_3_ok (HandOk.cons hg_goal_4_ok (HandOk.cons hg_goal_5_ok (HandOk.cons hg_goal_6_ok (HandOk.cons hg_goal_7_ok (HandOk.cons hg_goal_8_ok (HandOk.cons hg_goal_9_ok (HandOk.cons hg_goal_10_ok (HandOk.cons hg_goal_11_ok (HandOk.cons hg_goal_12_ok HandOk.nil))))))))))))

theorem chkL : fnL.check codeL = true := by nocompiler_check
theorem chkR : fnR.check codeR = true := by nocompiler_check
theorem pre_ok : sigPreOk2 fnL.sig fnR.sig cert.pre = true := by native_decide
theorem uni_ok : cert.uniOkWith fnL fnR = true := by native_decide
theorem weaker_ok : sigWeaker fnL.sig fnR.sig = true := by native_decide
theorem memFree_ok : fnR.sig.memFree = true := by native_decide
theorem zone_ok : cert.zone = 0 := by native_decide
theorem calleesL : fnL.callees = [] := by native_decide
theorem calleesR : fnR.callees = [] := by native_decide
theorem totalL : fnL.sig.isPartial = false := by native_decide
theorem dom_ok : regionDR fnR [] = regionDL fnL [] := by native_decide
theorem entry_ok : fnR.entry = fnL.entry := by native_decide
theorem noEcall_ok : noEcallDomB codeR (regionDR fnR []) = true := by native_decide

theorem progR : Typed.Prog.check codeR [] [fnR] = true := by
  simp only [Typed.Prog.check, Generic.Typed.checkProgram, chkR, Bool.true_and, Bool.and_true]
  native_decide

theorem rel_ok' :
    checkVH codeL (regionDL fnL []) fnL.entry codeR (regionDR fnR []) fnR.entry cert hand = true := by
  show checkVH codeL (regionDR fnL []) fnL.entry codeR (regionDR fnR []) fnR.entry cert hand = true
  rw [regionDR_leaf [] calleesL, regionDR_leaf [] calleesR]
  exact rel_ok

/-- The registers the region's certificate observes: all but a1–a7. -/
def obsV : RV64MixedLower.Reg → Bool :=
  obsOf [10, 1, 2, 3, 4, 5, 6, 7, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31]

theorem obsV_eq : outsV cert = obsV := by rw [outsV_eq]; rfl

/-- **The region equivalence of person's requant and the fast candidate**, at 0x8dbf4, observing
    every register but a1–a7, from the original's signature (its ranges). -/
theorem region_equiv (T : Typed.TokEnv) :
    RegionEqV codeL codeR (regionDL fnL []) fnL.entry (sigPreRdV fnL fnR T) obsV := by
  rw [← obsV_eq]
  exact regionEqV_typedH T hand_ok chkL calleesL totalL (.inr ⟨calleesR, uni_ok⟩) progR rel_ok'
    tab_ok pre_ok weaker_ok memFree_ok zone_ok (noEcallDom_sound noEcall_ok) dom_ok entry_ok

end Person.RqFastL4

#print axioms Person.RqFastL4.region_equiv
