import NoCompiler.Deployment.LinuxReplacementA64
import NoCompiler.Deployment.L2
import RelTests.ReplaceMainA64

/-!
AArch64 in-place whole-program replacement between two separately loaded Linux ELFs.
The two images are built from `examples/rel/a64/replace_main_{l,r}.s` with
`clang --target=aarch64-linux-gnu -c` and
`ld.lld -m aarch64elf -z max-page-size=4096 --no-relax -e main -T examples/deploy/layout-main-a64.ld`.
The changed word is the first instruction of `bump`; both versions tail-call `helper`.
-/
namespace RelTests.L4MainA64
open NoCompiler Shared Core Deployment Rel Replace ReplaceCtxA64
open RelTests.ReplaceMainA64

set_option maxRecDepth 100000
set_option maxHeartbeats 300000

def bytes (b : Bool) : ByteArray :=
  if b then elf_file "../../examples/deploy/a64-main_r.elf" else elf_file "../../examples/deploy/a64-main_l.elf"

def image (b : Bool) : Elf :=
  (parseElf 183 (bytes b)).getD ⟨ByteArray.empty, linux4K, 0, 0, 0, 0, []⟩

theorem parses (b : Bool) : parseElf 183 (bytes b) = some (image b) := by
  cases b <;> exact Image.eq_some_getD (by decide +kernel)

theorem binding (b : Bool) : codeCheck (image b) (code b) = true := by
  cases b <;> decide +kernel

theorem same : (image false).sameOutside (image true) 0x210130 0x210134 = true := by decide +kernel

example : (image false).sameOutside (image true) 0x210134 0x210138 = false := by decide +kernel

private theorem entryAddress (b : Bool) : (image b).entry = 0x210120 := by
  cases b <;> decide +kernel

private theorem zeroOutside : ¬ D.mem 0 := by decide +kernel

def certificate : LinuxA64.ReplacementCertificate (bytes false) (bytes true) where
  imageL := image false
  imageR := image true
  parsesL := parses false
  parsesR := parses true
  codeL := code false
  codeR := code true
  domL := D
  domR := D
  entry := 0x210120
  lo := 0x210130
  hi := 0x210134
  sig := (main true).sig
  programL := program false
  programR := program true
  checkedL := prog false
  checkedR := prog true
  registeredL := by decide +kernel
  registeredR := by decide +kernel
  args := mainArgs
  observes := Obs
  bindingL := binding false
  bindingR := binding true
  same := same
  entryAddress := entryAddress false
  zeroOutsideL := zeroOutside
  zeroOutsideR := zeroOutside
  replace := replaceSafe

/-- From their distinct checked Linux handoffs, the ELF candidate is safe, fault free and total
    and every final outcome is matched by the original. -/
theorem l4 (T : Typed.TokEnv) {inL inR : Linux.Input} {l r : LinuxA64.Choice} {policy : Linux.Policy}
    (coupled : Linux.CoupledA64 inL inR l r) (aux : l.auxiliary = r.auxiliary)
    (legalL : (LinuxA64.target policy (image false)).legal inL l)
    (legalR : (LinuxA64.target policy (image true)).legal inR r) :
    let s := LinuxA64.initial (image false) inL l
    let t := LinuxA64.initial (image true) inR r
    (code false).LoadedA s.mem ∧ (code true).LoadedA t.mem ∧
    TotalRefine (A64.Step (code false) top) (A64.Step (code true) top)
      (A64.InD D) (A64.InD D) Obs s t ∧
    Safe.SafeS (A64.Step (code true) top)
      (A64.Step (code true) ((A64.Sig.spec (main true).sig T).perm mainArgs t)) (A64.InD D) t ∧
    Safe.FaultFreeS (A64.Step (code true) top) (A64.InD D) t ∧
    Core.Exec (A64.Step (code true) top) (A64.InD D)
      ((A64.Sig.spec (main true).sig T).Done mainArgs t) t :=
  certificate.sound T coupled aux legalL legalR

/-- With a contract-respecting syscall handler, the candidate ELF is memory-safe and
    every hardware execution terminates with the checked postcondition. -/
theorem candidateHw (T : Typed.TokEnv) (input : Linux.Input) (choice : LinuxA64.Choice)
    {policy : Linux.Policy} (legal : (LinuxA64.target policy (image true)).legal input choice)
    {svc : Arm64.State → Arm64.State} (handler : A64.Adequacy.HandlerOk svc) :
    let s := LinuxA64.initial (image true) input choice
    let spec := A64.Sig.spec (main true).sig T
    (∀ t, A64.HwRun svc D s t → A64.InD D t →
      (∃ t', A64.HwStep svc t t') ∧
      ∀ t', A64.HwStep svc t t' → A64.Step (code true) (spec.perm mainArgs s) t t') ∧
    (∀ t, A64.HwRun svc D s t → ¬ A64.InD D t → spec.Done mainArgs s t) ∧
    ¬ ∃ f : Nat → Arm64.State, f 0 = s ∧ ∀ n, A64.InD D (f n) ∧ A64.HwStep svc (f n) (f (n + 1)) := by
  let s := LinuxA64.initial (image true) input choice
  have limits := noFootprint (σ := (main true).sig) rfl rfl T mainArgs s (code true)
  exact LinuxA64.checkedHardware legal (entryAddress true) zeroOutside (binding true)
    (mainMeets true T) handler (mainPre true T s) limits.1 limits.2

#print axioms l4
#print axioms candidateHw

end RelTests.L4MainA64
