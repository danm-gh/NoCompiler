import RelTests.PersonRqFastTab
import RelTests.PersonRqFastRel
import RelTests.PersonRqGoals
import RelTests.PersonRqGoals2
import RelTests.PersonRqGoal3
import RelTests.PersonRqSlow1

/-!
# person requant, fast candidate: the region theorem

GCC's requant (`MultiplyByQuantizedMultiplier`, person-orig 0x8dbf4) against the fast 76-byte
candidate: `total_equiv_left` (both finish, meet their signatures and agree on `a0`, on every
input of the original's signature). The path checker's goals are proved by hand
(`PersonRqGoals*`, `PersonRqGoal3*`, `PersonRqSlow1*`); standard axioms only.
-/

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace RelTests.PersonRqFast
open NoCompiler NoCompiler.Rel

theorem hg_slow_1_ok : HandGoal hg_slow_1 := @RelTests.PersonRqGoals.slow_1
theorem hg_goal_2_ok : HandGoal hg_goal_2 := @RelTests.PersonRqGoals.goal_2
theorem hg_goal_3_ok : HandGoal hg_goal_3 := @RelTests.PersonRqGoals.goal_3
theorem hg_goal_4_ok : HandGoal hg_goal_4 := @RelTests.PersonRqGoals.goal_4
theorem hg_goal_5_ok : HandGoal hg_goal_5 := @RelTests.PersonRqGoals.goal_5
theorem hg_goal_6_ok : HandGoal hg_goal_6 := @RelTests.PersonRqGoals.goal_6
theorem hg_goal_7_ok : HandGoal hg_goal_7 := @RelTests.PersonRqGoals.goal_7
theorem hg_goal_8_ok : HandGoal hg_goal_8 := @RelTests.PersonRqGoals.goal_8
theorem hg_goal_9_ok : HandGoal hg_goal_9 := @RelTests.PersonRqGoals.goal_9
theorem hg_goal_10_ok : HandGoal hg_goal_10 := @RelTests.PersonRqGoals.goal_10
theorem hg_goal_11_ok : HandGoal hg_goal_11 := @RelTests.PersonRqGoals.goal_11
theorem hg_goal_12_ok : HandGoal hg_goal_12 := @RelTests.PersonRqGoals.goal_12
theorem hand_ok : HandOk hand := (HandOk.cons hg_slow_1_ok (HandOk.cons hg_goal_2_ok (HandOk.cons hg_goal_3_ok (HandOk.cons hg_goal_4_ok (HandOk.cons hg_goal_5_ok (HandOk.cons hg_goal_6_ok (HandOk.cons hg_goal_7_ok (HandOk.cons hg_goal_8_ok (HandOk.cons hg_goal_9_ok (HandOk.cons hg_goal_10_ok (HandOk.cons hg_goal_11_ok (HandOk.cons hg_goal_12_ok HandOk.nil))))))))))))
    theorem rel_equiv : PartialEquiv codeL DL eL codeR DR eR
        (fun s => cert.Pre s ∧ cert.Uni codeL DL codeR DR eR s) cert.obs := checkVH_soundU rel_ok tab_ok hand_ok
    
    theorem chkL : fnL.check codeL = true := by nocompiler_check
    theorem chkR : fnR.check codeR = true := by nocompiler_check
    theorem pre_ok : sigPreOk2 fnL.sig fnR.sig cert.pre = true := by decide +kernel
    theorem uni_ok : cert.uniOkWith fnL fnR = true := by decide +kernel
    

    /-- Both functions finish, meet their signatures, and agree on what the caller observes. -/
    theorem total_equiv (T : Typed.TokEnv) (s : State) (a b : Typed.Val × Typed.TokFp)
        (heL : Entry DL eL s) (hpL : fnL.sig.Pre T a.1 a.2 s)
        (heR : Entry DR eR (s.setPc eR)) (hpR : fnR.sig.Pre T b.1 b.2 (s.setPc eR)) :
        (∃ sL sR, Run codeL DL s sL ∧ Run codeR DR (s.setPc eR) sR) ∧
        (∀ sL, Run codeL DL s sL → (fnL.sig.spec T).Done a s sL) ∧
        (∀ sR, Run codeR DR (s.setPc eR) sR → (fnR.sig.spec T).Done b (s.setPc eR) sR) ∧
        (∀ sL sR, Run codeL DL s sL → Run codeR DR (s.setPc eR) sR → cert.obs.Eq s sL sR) :=
      equiv_of_typed chkL chkR rfl rfl (by decide) (by decide) rel_equiv pre_ok uni_ok s a b heL hpL heR hpR
    
    theorem weaker_ok : sigWeaker fnL.sig fnR.sig = true := by decide +kernel

    /-- On every input of the left function: the right one asks no more. -/
    theorem total_equiv_left (T : Typed.TokEnv) (s : State) (a : Typed.Val × Typed.TokFp)
        (heL : Entry DL eL s) (hpL : fnL.sig.Pre T a.1 a.2 s) (heR : Entry DR eR (s.setPc eR)) :
        (∃ sL sR, Run codeL DL s sL ∧ Run codeR DR (s.setPc eR) sR) ∧
        (∀ sL, Run codeL DL s sL → (fnL.sig.spec T).Done a s sL) ∧
        (∀ sR, Run codeR DR (s.setPc eR) sR → (fnR.sig.spec T).Done a (s.setPc eR) sR) ∧
        (∀ sL sR, Run codeL DL s sL → Run codeR DR (s.setPc eR) sR → cert.obs.Eq s sL sR) :=
      equiv_of_typed_left chkL chkR rfl rfl (by decide) (by decide) rel_equiv pre_ok uni_ok weaker_ok s a
        heL hpL heR
    

end RelTests.PersonRqFast


#print axioms RelTests.PersonRqFast.total_equiv_left
#print axioms RelTests.PersonRqFast.total_equiv
