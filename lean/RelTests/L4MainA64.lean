import NoCompiler.A64.Adequacy
import NoCompiler.Deployment.InPlace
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

theorem bound (b : Bool) (input : Linux.Input) (layout : Linux.Layout) :
    (code b).LoadedA (LinuxA64.memory (image b) input layout) :=
  LinuxA64.loaded (by cases b <;> decide +kernel) input layout

theorem same : (image false).sameOutside (image true) 0x210130 0x210134 = true := by decide +kernel

example : (image false).sameOutside (image true) 0x210134 0x210138 = false := by decide +kernel

private theorem segmentAt_eq (p : Word) : (image false).segmentAt p = (image true).segmentAt p := by
  have keys : (image false).segments.map Segment.key = (image true).segments.map Segment.key := by
    decide +kernel
  have segments := Segment.map_key_inj keys
  have left := parseElfWith_page (page := linux4K) (parses false)
  have right := parseElfWith_page (page := linux4K) (parses true)
  have page := left.trans right.symm
  simp only [Elf.segmentAt, segments, page]

private theorem erased {inL inR : Linux.Input} {l r : LinuxA64.Choice}
    (coupled : Linux.CoupledA64 inL inR l r) :
    A64.Lower.eraseBytes (LinuxA64.initial (image false) inL l).mem =
      A64.Lower.eraseBytes (LinuxA64.initial (image true) inR r).mem := by
  simp only [LinuxA64.initial, LinuxA64.memory, A64.Lower.eraseBytes, Arm64.Memory.ofFn]
  congr 1
  funext p
  have hp := Linux.bytePerm_coupled (elfL := image false) (elfR := image true) coupled.toLayoutCoupled (x := p)
    (by simp [Elf.readable, segmentAt_eq p]) (by simp [Elf.writable, segmentAt_eq p])
    (by simp [Elf.executable, segmentAt_eq p])
  change some (LinuxA64.bytePerm (image false) l.toLayout p, (0 : BitVec 8)) =
    some (LinuxA64.bytePerm (image true) r.toLayout p, 0)
  rw [hp]

theorem initialAgreement {inL inR : Linux.Input} {l r : LinuxA64.Choice}
    (coupled : Linux.CoupledA64 inL inR l r) (aux : l.auxiliary = r.auxiliary) :
    MainAgreement (LinuxA64.initial (image false) inL l) (LinuxA64.initial (image true) inR r) := by
  let s := LinuxA64.initial (image false) inL l
  let t := LinuxA64.initial (image true) inR r
  obtain ⟨nonmem, memory⟩ := Linux.coupled_inplace_a64 coupled same aux
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x _
    change (A64.Lower.view s).reg x = (A64.Lower.view t).reg x
    cases x with
    | sp => exact coupled.sp
    | _ => rfl
  · intro f _
    change (A64.Lower.view s).flags.get f = (A64.Lower.view t).flags.get f
    rfl
  · intro x hx
    change s.mem.read8 x = t.mem.read8 x
    exact (memory x (decide_eq_false hx)).1
  · change (image false).entry = (image true).entry
    exact (Elf.sameOutside_sound same).1
  · let reset (q : Arm64.State) : Arm64.State :=
      { q with regs := Arm64.RegFile.empty, sp := 0, pstate := {}, pc := 0 }
    change reset { s with mem := A64.Lower.eraseBytes s.mem } =
      reset { t with mem := A64.Lower.eraseBytes t.mem }
    have bytesErased : A64.Lower.eraseBytes s.mem = A64.Lower.eraseBytes t.mem := erased coupled
    exact (congrArg (fun m => reset { s with mem := m }) bytesErased).trans
      (congrArg reset (nonmem (A64.Lower.eraseBytes t.mem)))

private theorem initialEntry (b : Bool) (input : Linux.Input) (choice : LinuxA64.Choice)
    {policy : Linux.Policy} (legal : (LinuxA64.target policy (image b)).legal input choice) :
    A64.Entry D 0x210120 (LinuxA64.initial (image b) input choice) := by
  refine ⟨?_, rfl, ?_, ?_, legal.2.spAligned⟩
  · change (image b).entry = 0x210120
    cases b <;> decide +kernel
  · change ¬ D.mem 0; decide +kernel
  · change aligned (0 : Word) 4; decide +kernel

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
  ⟨bound false inL l.toLayout, bound true inR r.toLayout,
    replaceSafe T (initialEntry false inL l legalL) (initialEntry true inR r legalR)
      (initialAgreement coupled aux)⟩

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
  exact A64.VerifiedImg.hw (mainMeets true T) svc handler (initialEntry true input choice legal)
    (mainPre true T s) limits.1 limits.2 (bound true input choice.toLayout)

#print axioms l4
#print axioms candidateHw

end RelTests.L4MainA64
