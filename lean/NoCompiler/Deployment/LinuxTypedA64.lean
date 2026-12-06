import NoCompiler.Deployment.InPlace
import NoCompiler.ISA.AArch64.Lower.Base
import NoCompiler.ISA.AArch64.Adequacy
import NoCompiler.Rel.Replacement.Composition.Congr

/-! Bring checked AArch64 typed replacement evidence to the separate entry states
constructed by the Linux loader. The replacement theorem supplies the
application's safety, termination and observation claims. -/
namespace NoCompiler.Deployment.LinuxA64

open NoCompiler Shared Rel Replace

/-- The Linux process starts with zero LR. The checked program's domain must
exclude it even when the program terminates by SVC instead of returning. -/
theorem entry_of_legal {elf : Elf} {input : Linux.Input} {choice : Choice}
    {policy : Linux.Policy} {D : Dom} {entry : Word}
    (legal : (target policy elf).legal input choice)
    (pc : elf.entry = entry) (retOutside : ¬ D.mem 0) :
    A64.Entry D entry (initial elf input choice) := by
  refine ⟨pc, rfl, retOutside, ?_, legal.2.spAligned⟩
  change aligned (0 : Word) 4
  decide

/-- Coupled in-place launches agree on the entire proof state outside the
replacement slot. The erased native memories carry the same permissions
also inside the slot. -/
theorem inPlaceAgreement {elfL elfR : Elf} {inL inR : Linux.Input} {l r : Choice}
    {lo hi : Nat} (same : elfL.sameOutside elfR lo hi = true)
    (coupled : Linux.CoupledA64 inL inR l r) (aux : l.auxiliary = r.auxiliary) :
    MAgree (fun _ => true) (fun _ => true) (fun p => lo ≤ p.toNat ∧ p.toNat < hi)
      (A64.Lower.view (initial elfL inL l)) (A64.Lower.view (initial elfR inR r)) := by
  let s := initial elfL inL l
  let t := initial elfR inR r
  obtain ⟨nonmem, memory⟩ := Linux.coupled_inplace_a64 coupled same aux
  obtain ⟨page, segments⟩ := Elf.sameOutside_layout same
  have segmentAt (p : Word) : elfL.segmentAt p = elfR.segmentAt p := by
    simp only [Elf.segmentAt, page, segments]
  have erased : A64.Lower.eraseBytes s.mem = A64.Lower.eraseBytes t.mem := by
    simp only [s, t, initial, LinuxA64.memory, A64.Lower.eraseBytes, Arm64.Memory.ofFn]
    congr 1
    funext p
    have hp := Linux.bytePerm_coupled (elfL := elfL) (elfR := elfR) coupled.toLayoutCoupled (x := p)
      (by simp [Elf.readable, segmentAt p]) (by simp [Elf.writable, segmentAt p])
      (by simp [Elf.executable, segmentAt p])
    change some (bytePerm elfL l.toLayout p, (0 : BitVec 8)) =
      some (bytePerm elfR r.toLayout p, 0)
    rw [hp]
  refine ⟨?_, ?_, ?_, (Elf.sameOutside_sound same).1, ?_⟩
  · intro reg _
    cases reg with
    | sp => exact coupled.sp
    | _ => rfl
  · intro flag _
    rfl
  · intro p outside
    exact (memory p (decide_eq_false outside)).1
  · let reset (q : Arm64.State) : Arm64.State :=
      { q with regs := Arm64.RegFile.empty, sp := 0, pstate := {}, pc := 0 }
    change reset { s with mem := A64.Lower.eraseBytes s.mem } =
      reset { t with mem := A64.Lower.eraseBytes t.mem }
    exact (congrArg (fun m => reset { s with mem := m }) erased).trans
      (congrArg reset (nonmem (A64.Lower.eraseBytes t.mem)))

/-- Assemble a Linux-startup certificate from two code bindings and the
already-checked L3 replacement result. The outcome retains the original
typed safety, termination and refinement predicates on the two states. -/
theorem composeInPlace {elfL elfR : Elf} {cL cR : Code} {DL DR : Dom} {entry : Word}
    {lo hi : Nat} {inL inR : Linux.Input} {l r : Choice} {policy : Linux.Policy}
    {outcome : Arm64.State → Arm64.State → Prop}
    (legalL : (target policy elfL).legal inL l) (legalR : (target policy elfR).legal inR r)
    (coupled : Linux.CoupledA64 inL inR l r) (aux : l.auxiliary = r.auxiliary)
    (same : elfL.sameOutside elfR lo hi = true) (pc : elfL.entry = entry)
    (retL : ¬ DL.mem 0) (retR : ¬ DR.mem 0)
    (boundL : codeCheck elfL cL = true) (boundR : codeCheck elfR cR = true)
    (replace : ∀ {s t}, A64.Entry DL entry s → A64.Entry DR entry t →
      MAgree (fun _ => true) (fun _ => true) (fun p => lo ≤ p.toNat ∧ p.toNat < hi)
        (A64.Lower.view s) (A64.Lower.view t) → outcome s t) :
    let s := initial elfL inL l
    let t := initial elfR inR r
    cL.LoadedA s.mem ∧ cR.LoadedA t.mem ∧ outcome s t :=
  ⟨loaded boundL inL l.toLayout, loaded boundR inR r.toLayout,
    replace (entry_of_legal legalL pc retL)
      (entry_of_legal legalR ((Elf.sameOutside_sound same).1.symm.trans pc) retR)
      (inPlaceAgreement same coupled aux)⟩

/-- Lift a checked typed program launched by Linux to hardware execution.
The SVC handler contract remains explicit in the generated theorem. -/
theorem checkedHardware {α : Type} {elf : Elf} {input : Linux.Input} {choice : Choice}
    {policy : Linux.Policy} {c : Code} {D : Dom} {entry : Word} {sp : A64.Spec α} {a : α}
    {svc : Arm64.State → Arm64.State}
    (legal : (target policy elf).legal input choice) (pc : elf.entry = entry)
    (retOutside : ¬ D.mem 0) (bound : codeCheck elf c = true)
    (verified : A64.VerifiedImg c D entry sp) (handler : A64.Adequacy.HandlerOk svc)
    (pre : sp.pre a (initial elf input choice))
    (mapped : A64.Mapped (sp.perm a (initial elf input choice)) (initial elf input choice).mem)
    (protectCode : A64.Protected c (sp.perm a (initial elf input choice))) :
    let s := initial elf input choice
    (∀ t, A64.HwRun svc D s t → A64.InD D t →
      (∃ t', A64.HwStep svc t t') ∧ ∀ t', A64.HwStep svc t t' → A64.Step c (sp.perm a s) t t') ∧
    (∀ t, A64.HwRun svc D s t → ¬ A64.InD D t → sp.Done a s t) ∧
    ¬ ∃ f : Nat → Arm64.State, f 0 = s ∧ ∀ n, A64.InD D (f n) ∧ A64.HwStep svc (f n) (f (n + 1)) :=
  A64.VerifiedImg.hw verified svc handler (entry_of_legal legal pc retOutside) pre mapped
    protectCode (loaded bound input choice.toLayout)

end NoCompiler.Deployment.LinuxA64
