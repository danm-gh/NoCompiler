import RelTests.ThumbBootPrefix
import NoCompiler.Deployment.ThumbReplacement

namespace RelTests.ThumbTypedReplacement

open NoCompiler NoCompiler.Deployment NoCompiler.Armv7em
open NoCompiler.Deployment.ThumbBootPrefix.Fixture
open NoCompiler.Rel NoCompiler.Generic.Rel

set_option maxRecDepth 32000

def profile : Profile := .base

def input (right : Bool) : ByteArray := if right then candidateBytes else bytes

/-- For this leaf pair, propose its unmodified ABI entry type at every PC.
The closed program checker validates the proposal against both ELF bodies. -/
def leaf : Fn :=
  let template : Fn :=
    { sig := { params := [], inRegs := [] }
      entry := 0x0800001a
      offsets := [0, 2, 4]
      regVar := (Reg4.lr :: preservedRegs).zipIdx
      fresh := 16
      types := [] }
  { template with types := (List.range template.size).map fun i => (i, template.entryTy) }

def launch (right : Bool) : ThumbFlash.LaunchCertificate Profile.base (input right) where
  board := board
  image := (variant right).1
  code := (variant right).2
  base := 0x08000008
  bootDom := bootBody
  bootPerm := perm
  fuel := 7
  program := [leaf]
  callee := leaf.entry
  sig := leaf.sig
  body := leafBody
  parsed := by cases right <;> rfl
  boardOk := by cases right <;> decide +kernel
  bound := by cases right <;> decide +kernel
  address := by cases right <;> rfl
  bootProtected := by cases right <;> exact protectedCode _
  typed := by cases right <;> decide +kernel
  registered := by decide +kernel

def bootR0 : Tm := .br .beq (.var 0) (.lit 0x08000028)

def relation : Cert :=
  { outs := [0], zone := 0, entryMemR := 1, fuel := 8, pre := [bootR0] }

def certificate : ThumbFlash.ReplacementCertificate profile (input false) (input true) where
  original := launch false
  candidate := launch true
  sameBoard := rfl
  slotLo := 0x0800001a
  slotHi := 0x0800001c
  sameFlash := by decide +kernel
  cert := relation
  shared := [0, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14]
  checked := by
    change checkRelated (Armv7em.Rel.isa .base)
      (decArithWith (refutesT relation.table relation.search)) Armv7em.Rel.keepRegs
      (codeOf 0xbf00) leafBody 0x0800001a (codeOf 0x4600) leafBody 0x0800001a
      relation [0, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14] = true
    decide +kernel

def replayToLeaf (right : Bool) : Option Armv7em.State :=
  ThumbBootPrefix.run Profile.base (launch right).code perm bootBody 7 (completeBoot right)

def arrived (right : Bool) : Armv7em.State := (replayToLeaf right).getD (completeBoot right)

def args : Typed.Val × TokFp32 := (fun _ => 0, fun _ => [])

theorem ready (T : TokEnv32) (right : Bool) : (launch right).Ready T args seed (arrived right) := by
  constructor
  · change replayToLeaf right = some (arrived right)
    have accepted : (replayToLeaf right).isSome = true := by cases right <;> decide +kernel
    unfold arrived
    cases h : replayToLeaf right with
    | none => simp [h] at accepted
    | some _ => rfl
  · change Armv7em.Entry leafBody 0x0800001a (arrived right)
    cases right <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · change Sig32.Pre leaf.sig T args.1 args.2 (arrived right)
    simp [Sig32.Pre, Sig32.RegsHave, leaf, Typed.Sig.entryCaps, Shared.CapW.Separated,
      Typed.Constr.holds, Typed.Constr.eval]
  · intro x writable
    have noWrites : ((Sig32.spec leaf.sig T).perm args (arrived right)).wr =
        [Armv7em.Spec.stackRegion (arrived right) 0] := rfl
    obtain ⟨r, member, hx⟩ := writable
    change r ∈ ((Sig32.spec leaf.sig T).perm args (arrived right)).wr at member
    rw [noWrites] at member
    have eq := List.mem_singleton.mp member
    subst r
    simp [Armv7em.Spec.stackRegion, Shared.Region.mem] at hx

private theorem entryRelation (T : TokEnv32) :
    RelatedEntry (M := Armv7em.Rel.mach Profile.base) certificate.cert certificate.shared
      (leaf.entry.zeroExtend 64) (arrived false) (arrived true) := by
  constructor
  · decide +kernel
  · exact (ready T true).entry.live
  · exact (ready T true).entry.itClear
  · intro reg mem
    have eqs : certificate.shared.all (fun r => decide
      (NoCompiler.Rel.Gen.regN (M := Armv7em.Rel.mach Profile.base) (arrived true) r =
        NoCompiler.Rel.Gen.regN (M := Armv7em.Rel.mach Profile.base) (arrived false) r)) = true :=
      by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp eqs reg mem)
  · intro common
    change (1 : Nat) = 0 at common
    contradiction

/-- The two concrete firmware inputs reach the certified typed body entries.
Every finished candidate hardware execution satisfies the checked observations
against a finished original execution. -/
theorem typed_l4 (T : TokEnv32) :
    Armv7em.HwRun Profile.base bootBody (completeBoot false) (arrived false) ∧
    Armv7em.HwRun Profile.base bootBody (completeBoot true) (arrived true) ∧
    (∃ r, Armv7em.HwRun Profile.base leafBody (arrived true) r ∧ ¬ Armv7em.InD leafBody r) ∧
    ∀ r, Armv7em.HwRun Profile.base leafBody (arrived true) r → ¬ Armv7em.InD leafBody r →
      ∃ l, Armv7em.HwRun Profile.base leafBody (arrived false) l ∧ ¬ Armv7em.InD leafBody l ∧
        NoCompiler.Rel.Gen.FinalFrom (M := Armv7em.Rel.mach Profile.base) Armv7em.Rel.keepRegs
          (Armv7em.Rel.isa Profile.base) relation.outs relation.zone (arrived false) l r
          ((Armv7em.Rel.mach Profile.base).mem (arrived true)) :=
  certificate.sound (ready T false) (ready T true) (entryRelation T) (by
    intro ⟨_, h⟩
    have outside : ¬ leafBody.mem 0x08000018 := by decide
    exact outside h)
    (by
      intro fact h
      have eq : fact = bootR0 := List.mem_singleton.mp h
      subst fact
      decide +kernel)

#print axioms typed_l4

end RelTests.ThumbTypedReplacement
