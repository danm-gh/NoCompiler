import NoCompiler.Rel.Composition

/-! Check the concrete register and permission contract at an AArch64 call boundary.
The actual transfer remains a `Reach` proof, including the loads for a PLT route.
Resource checks and call composition delegate directly to the shared `Core.CallProof`
and `Rel.CallProof` abstractions. -/
namespace NoCompiler.A64.Rel

structure CallEntry where
  target : Word
  arguments : List (BitVec 5 × Word)
  stackBytes : Nat
  loans : Perm

def CallEntry.checkResources (c : CallEntry) (parent : Perm) (sp : Word) : Bool :=
  decide (aligned sp 16) &&
    NoCompiler.Rel.checkStack parent sp c.stackBytes &&
    NoCompiler.Rel.checkLoans c.loans parent

def CallEntry.check (c : CallEntry) (parent : Perm) (s : Arm64.State) : Bool :=
  (s.pc == c.target) && decide (s.status = .Running) &&
    c.arguments.all (fun (r, v) => s.readReg64 (.gpr r) == v) &&
    c.checkResources parent s.sp

structure CallEntry.Holds (c : CallEntry) (parent : Perm) (s : Arm64.State) : Prop where
  target : s.pc = c.target
  live : s.status = .Running
  arguments : ∀ (r : BitVec 5) (v : Word), (r, v) ∈ c.arguments → s.readReg64 (.gpr r) = v
  stackAligned : aligned s.sp 16
  stack : parent.canWrite (s.sp - BitVec.ofNat 64 c.stackBytes) c.stackBytes
  loans : c.loans.le parent

theorem CallEntry.sound {c : CallEntry} {P : Perm} {s : Arm64.State}
    (h : c.check P s = true) : c.Holds P s := by
  simp only [check, checkResources, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨target, live⟩, args⟩, ⟨⟨align, stk⟩, loans⟩⟩ := h
  refine ⟨target, live, ?_, align, NoCompiler.Rel.checkStack_sound stk,
    NoCompiler.Rel.checkLoans_sound loans⟩
  intro r v member
  exact eq_of_beq (List.all_eq_true.1 args (r, v) member)

/-- Apply a verified callee only after the executed call reaches a state that
passes the concrete contract. A caller may use a direct BL proof or a proof
through the actual PLT/GOT instructions for `transfer`. -/
theorem CallEntry.call {image : Code} {P : Perm} {caller callee : Dom}
    {c : CallEntry} {returned post : Arm64.State → Prop} {s : Arm64.State}
    (transfer : Reach image P caller (fun u => c.check P u = true) s)
    (inside : callee.sub caller)
    (body : ∀ u, c.Holds P u → Exec image c.loans callee returned u)
    (resume : ∀ u, ¬ InD callee u → returned u → Reach image P caller post u) :
    Reach image P caller post s :=
  transfer.trans fun _ hu =>
    let holds := sound hu
    a64Target.call (.done holds) inside holds.loans body resume

end NoCompiler.A64.Rel
