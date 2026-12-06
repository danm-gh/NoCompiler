import NoCompiler.Deployment.LinuxTypedA64
import NoCompiler.ISA.AArch64.Typed.Checker.Soundness.Prog
import NoCompiler.Rel.Replacement.Context.AArch64

namespace NoCompiler.Deployment.LinuxA64
open NoCompiler Core Shared Rel Replace

/-- Typed L3 evidence and its ELF bindings, indexed by the original file bytes. -/
structure ReplacementCertificate (left right : ByteArray) where
  imageL : Elf
  imageR : Elf
  parsesL : parseElfWith pageRules machine left = some imageL
  parsesR : parseElfWith pageRules machine right = some imageR
  codeL : Code
  codeR : Code
  domL : Dom
  domR : Dom
  entry : Word
  lo : Nat
  hi : Nat
  sig : Typed.Sig
  total : sig.isPartial = false
  programL : List A64.Fn
  programR : List A64.Fn
  checkedL : A64.Prog.check codeL [] programL = true
  checkedR : A64.Prog.check codeR [] programR = true
  registeredL : (entry, sig, domL) ∈ A64.Prog.lib [] programL
  registeredR : (entry, sig, domR) ∈ A64.Prog.lib [] programR
  args : Typed.Val × Typed.TokFp
  observes : Arm64.State → Arm64.State → Prop
  bindingL : codeCheck imageL codeL = true
  bindingR : codeCheck imageR codeR = true
  same : imageL.sameOutside imageR lo hi = true
  entryAddress : imageL.entry = entry
  zeroOutsideL : ¬ domL.mem 0
  zeroOutsideR : ¬ domR.mem 0
  replace : ∀ (T : Typed.TokEnv) {s t : Arm64.State},
    A64.Entry domL entry s → A64.Entry domR entry t →
    MAgree (fun _ => true) (fun _ => true) (fun p => lo ≤ p.toNat ∧ p.toNat < hi)
      (A64.Lower.view s) (A64.Lower.view t) →
    TotalRefine (A64.Step codeL (Shared.Perm.top 64)) (A64.Step codeR (Shared.Perm.top 64))
      (A64.InD domL) (A64.InD domR) observes s t ∧
    Safe.SafeS (A64.Step codeR (Shared.Perm.top 64))
      (A64.Step codeR ((A64.Sig.spec sig T).perm args t)) (A64.InD domR) t ∧
    Safe.FaultFreeS (A64.Step codeR (Shared.Perm.top 64)) (A64.InD domR) t ∧
    Core.Exec (A64.Step codeR (Shared.Perm.top 64)) (A64.InD domR) ((A64.Sig.spec sig T).Done args t) t

def ReplacementCertificate.Result {left right : ByteArray}
    (cert : ReplacementCertificate left right) : Prop :=
  ∀ (T : Typed.TokEnv) {inL inR : Linux.Input} {l r : Choice} {policy : Linux.Policy},
    Linux.CoupledA64 inL inR l r → l.auxiliary = r.auxiliary →
    (target policy cert.imageL).legal inL l → (target policy cert.imageR).legal inR r →
    let s := initial cert.imageL inL l
    let t := initial cert.imageR inR r
    cert.codeL.LoadedA s.mem ∧ cert.codeR.LoadedA t.mem ∧
    TotalRefine (A64.Step cert.codeL (Shared.Perm.top 64)) (A64.Step cert.codeR (Shared.Perm.top 64))
      (A64.InD cert.domL) (A64.InD cert.domR) cert.observes s t ∧
    Safe.SafeS (A64.Step cert.codeR (Shared.Perm.top 64))
      (A64.Step cert.codeR ((A64.Sig.spec cert.sig T).perm cert.args t)) (A64.InD cert.domR) t ∧
    Safe.FaultFreeS (A64.Step cert.codeR (Shared.Perm.top 64)) (A64.InD cert.domR) t ∧
    Core.Exec (A64.Step cert.codeR (Shared.Perm.top 64)) (A64.InD cert.domR)
      ((A64.Sig.spec cert.sig T).Done cert.args t) t

theorem ReplacementCertificate.sound {left right : ByteArray}
    (cert : ReplacementCertificate left right) : cert.Result := by
  intro T inL inR l r policy coupled aux legalL legalR
  exact composeInPlace legalL legalR coupled aux cert.same cert.entryAddress cert.zeroOutsideL cert.zeroOutsideR
    cert.bindingL cert.bindingR (cert.replace T)

/-- The candidate hardware statement keeps its SVC and application contracts explicit. -/
def ReplacementCertificate.HardwareResult {left right : ByteArray}
    (cert : ReplacementCertificate left right) : Prop :=
  ∀ (T : Typed.TokEnv) (input : Linux.Input) (choice : Choice) {policy : Linux.Policy}
    (_legal : (target policy cert.imageR).legal input choice)
    {svc : Arm64.State → Arm64.State} (_handler : A64.Adequacy.HandlerOk svc),
    let s := initial cert.imageR input choice
    let spec := A64.Sig.spec cert.sig T
    spec.pre cert.args s →
    A64.Mapped (spec.perm cert.args s) s.mem →
    A64.Protected cert.codeR (spec.perm cert.args s) →
    (∀ t, A64.HwRun svc cert.domR s t → A64.InD cert.domR t →
      (∃ t', A64.HwStep svc t t') ∧
      ∀ t', A64.HwStep svc t t' → A64.Step cert.codeR (spec.perm cert.args s) t t') ∧
    (∀ t, A64.HwRun svc cert.domR s t → ¬ A64.InD cert.domR t → spec.Done cert.args s t) ∧
    ¬ ∃ seq : Nat → Arm64.State, seq 0 = s ∧
      ∀ n, A64.InD cert.domR (seq n) ∧ A64.HwStep svc (seq n) (seq (n + 1))

theorem ReplacementCertificate.hardware {left right : ByteArray}
    (cert : ReplacementCertificate left right) : cert.HardwareResult := by
  intro T input choice policy legal svc handler
  dsimp only
  intro pre mapped protect
  have typed := (A64.Prog.check_sound cert.codeR T [] cert.programR cert.checkedR
    (A64.Lib.ok_nil cert.codeR T) _ cert.registeredR).total cert.total
  have address := (Elf.sameOutside_sound cert.same).1.symm.trans cert.entryAddress
  exact checkedHardware legal address cert.zeroOutsideR cert.bindingR typed.meets
    handler pre mapped protect

/-- **Process refinement (L4, AArch64 Linux)** = `ReplacementCertificate.sound`: from the two
    ELF files, every legal coupled launch of the original process is matched by the candidate's,
    and the candidate process is safe, fault free, and meets its signature. -/
theorem ReplacementCertificate.processRefinement {left right : ByteArray}
    (cert : ReplacementCertificate left right) : cert.Result := cert.sound

end NoCompiler.Deployment.LinuxA64
