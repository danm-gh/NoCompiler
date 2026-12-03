import NoCompiler.Rel.Compose
import NoCompiler.Lemmas

/-! Check the concrete register and permission contract at an AArch64 call boundary.
The actual transfer remains a `Reach` proof, including the loads for a PLT route. -/
namespace NoCompiler.A64.Rel

structure CallEntry where
  target : Word
  arguments : List (BitVec 5 × Word)
  stackBytes : Nat
  loans : Perm

private def covers (available : List Region) (need : Region) : Bool :=
  available.any fun r => decide ((need.base - r.base).toNat + need.size ≤ r.size)

def CallEntry.checkResources (c : CallEntry) (parent : Perm) (sp : Word) : Bool :=
  decide (aligned sp 16) &&
    (c.stackBytes == 0 || covers parent.wr ⟨sp - BitVec.ofNat 64 c.stackBytes, c.stackBytes⟩) &&
    c.loans.rd.all (covers (parent.rd ++ parent.wr)) &&
    c.loans.wr.all (covers parent.wr)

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
  obtain ⟨⟨⟨target, live⟩, args⟩, ⟨⟨⟨align, stk⟩, rd⟩, wr⟩⟩ := h
  have writable (q : Region) (covered : covers P.wr q = true) :
      ∃ r ∈ P.wr, r.covers q.base q.size := by
    simpa only [covers, Region.covers, List.any_eq_true, decide_eq_true_eq] using covered
  have readLoan {x : Word} {q : Region} (m : q.mem x)
      (covered : covers (P.rd ++ P.wr) q = true) : P.readable x := by
    obtain ⟨r, hr, hq⟩ := List.any_eq_true.1 covered
    have inside : (q.base - r.base).toNat + q.size ≤ r.size := of_decide_eq_true hq
    exact ⟨r, hr, Region.covers_mem inside m⟩
  have writeLoan {x : Word} {q : Region} (m : q.mem x)
      (covered : covers P.wr q = true) : P.writable x := by
    obtain ⟨r, hr, hq⟩ := writable q covered
    exact ⟨r, hr, Region.covers_mem hq m⟩
  refine ⟨target, live, ?_, align, ?_, ⟨?_, ?_⟩⟩
  · intro r v member
    exact eq_of_beq (List.all_eq_true.1 args (r, v) member)
  · rcases Bool.or_eq_true _ _ ▸ stk with empty | covered
    · rw [eq_of_beq empty]
      exact Perm.canWrite_zero _ _
    · obtain ⟨r, hr, hc⟩ := writable _ covered
      exact Perm.canWrite_of_covers hr hc
  · rintro x ⟨r, hr, hm⟩
    rcases List.mem_append.1 hr with fromRead | fromWrite
    · exact readLoan hm (List.all_eq_true.1 rd r fromRead)
    · exact Perm.readable_of_writable (writeLoan hm (List.all_eq_true.1 wr r fromWrite))
  · rintro x ⟨r, hr, hm⟩
    exact writeLoan hm (List.all_eq_true.1 wr r hr)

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
  transfer.trans fun u hu => (Reach.lift (body u (sound hu)) (sound hu).loans inside).trans
    fun v ⟨outside, result⟩ => resume v outside result

end NoCompiler.A64.Rel
