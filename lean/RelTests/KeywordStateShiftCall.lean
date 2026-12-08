import RelTests.Elf.KeywordStateShiftBl
import RelTests.Elf.KeywordMemmovePlt
import NoCompiler.Rel.Composition
import NoCompiler.ISA.AArch64.Typed.Checker.Soundness.Values

/-! The first measured Keyword INT8 SVDF state-shift call on AArch64, through the shared
`Core.CallContract` interface.

ELF: `keyword-base.elf` (the measured original Clang -O3 build, 242.938 ms),
SHA-256 `64fc16fe924051f46a5a985d89c78d9e66ccd4fd260e2832c6d26cb4a52f3f78`.
`RelTests/Elf/*.lean` were generated unchanged by
  `nocompiler typed image-proof keyword-base.elf --start 0x25444c --end 0x254450 --namespace KeywordStateShiftBl`
  `nocompiler typed image-proof keyword-base.elf --start 0x2b5f50 --end 0x2b5f60 --namespace KeywordMemmovePlt`
Exact ranges: the BL at `0x25444c` in `EvalIntegerSvdfReference<int8>` and the four-word
`.iplt` stub at `0x2b5f50` (ADRP, LDR from the GOT slot `0x2dc628`, ADD, BR x17).

Checked here: BL and the PLT/GOT route are replayed from the bound ELF words, the resulting
entry state passes `contract.check` (target `__memmove_sve` at `0x29bf80`, link `0x254450`
outside the callee, arguments, SP alignment, delegated state-buffer loan), and the callee's
exit at the link is handed to the caller continuation with its entry state.

Residual entry hypotheses (explicit parameters of `stateShiftCall`): the linked image binds
both ranges; entry pc and liveness; the argument values x0–x2 of the first measured layout;
16-byte SP alignment; the GOT slot is mapped, readable under `P`, and resolved to `0x29bf80`
(the IRELATIVE result observed in the measured run); `P` covers the state-buffer loan; and
the callee proof `body` for `__memcpy_sve`/`__memmove_sve` under that loan alone. -/
namespace RelTests.KeywordStateShiftCall
open NoCompiler NoCompiler.A64 NoCompiler.A64.Rel Arm64

set_option maxRecDepth 8192

/-- `__memcpy_sve` and `__memmove_sve`: the forward path of memmove branches into memcpy. -/
def calleeDom : Dom := [(0x29be80, 0x1c0)]
def callerDom : Dom := KeywordStateShiftBl.domain ++ KeywordMemmovePlt.domain ++ calleeDom
def loans : NoCompiler.Perm := ⟨[], [⟨0x2e0940, 512⟩]⟩

def contract : Core.CallContract a64Target where
  target := 0x29bf80
  returnAddr := some 0x254450
  callee := calleeDom
  arguments := [(0, 0x2e0940), (1, 0x2e0941), (2, 511)]
  stackBytes := 0
  loans := loans

private theorem bl : KeywordStateShiftBl.instruction_0 = .inl (.bl (0x2b5f50#64 - 0x25444c#64)) := by
  decide +kernel
private theorem adrp : KeywordMemmovePlt.instruction_0 = .inl (.adr true (.gpr 16#5) 0x27000) := by
  decide +kernel
private theorem pull : KeywordMemmovePlt.instruction_1 =
    .inl (.ldr .W64 .X64 false (.gpr 17#5) (.Offset (.gpr 16#5) 1576#64)) := by decide +kernel
private theorem addGot : KeywordMemmovePlt.instruction_2 =
    .inl (.addSubImm .W64 .ADD (.gpr 16#5) (.gpr 16#5) 1576#12 false) := by decide +kernel
private theorem br : KeywordMemmovePlt.instruction_3 = .inl (.br (.gpr 17#5)) := by decide +kernel

/-- Rewrite a generated `step_N` result to the state computed for its decoded instruction. -/
private theorem toState {c : Code} {P : NoCompiler.Perm} {D : Dom} {s t : Arm64.State}
    {i : Arm64.Instr ⊕ Ext.Instr} {j : Arm64.Instr}
    (h : Reach c P D (· = A64.Rel.ImageStep.run i s) s) (hi : i = .inl j) (e : A64.exec j s = t) :
    Reach c P D (· = t) s := by
  subst hi e
  exact h

private theorem runLive {s t : Arm64.State} {i : Arm64.Instr ⊕ Ext.Instr} {j : Arm64.Instr}
    (hi : i = .inl j) (e : A64.exec j s = t) (live : t.status = .Running) :
    (A64.Rel.ImageStep.run i s).status = .Running := by
  subst hi e
  exact live

private def x (s : Arm64.State) (i : BitVec 5) : Word := s.readReg64 (.gpr i)

/-- The state after BL and the resolved PLT route. -/
def atCallee (s : Arm64.State) : Arm64.State :=
  let a := (s.writeReg64 (.gpr 30#5) 0x254450#64).setPC 0x2b5f50
  let b := (a.writeReg64 (.gpr 16#5) 0x2dc000).advancePC
  let c := (b.writeReg64 (.gpr 17#5) 0x29bf80).advancePC
  ((c.writeReg64 (.gpr 16#5) 0x2dc628).advancePC).setPC 0x29bf80

/-- Actual transfer: BL, then the four PLT words with the GOT load, under the caller permission. -/
theorem transfer (image : Code) (P : NoCompiler.Perm) (s : Arm64.State)
    (site : KeywordStateShiftBl.binds image) (plt : KeywordMemmovePlt.binds image)
    (pc : s.pc = 0x25444c) (live : s.status = .Running)
    (gotMapped : s.mem.canRead 0x2dc628 8 = true) (gotLoan : P.canRead 0x2dc628 8)
    (resolved : s.mem.read64 0x2dc628 = 0x29bf80) :
    Reach image P callerDom (· = atCallee s) s := by
  let a := (s.writeReg64 (.gpr 30#5) 0x254450#64).setPC 0x2b5f50
  let b := (a.writeReg64 (.gpr 16#5) 0x2dc000).advancePC
  let c := (b.writeReg64 (.gpr 17#5) 0x29bf80).advancePC
  let d := (c.writeReg64 (.gpr 16#5) 0x2dc628).advancePC
  have e0 : A64.exec (.bl (0x2b5f50#64 - 0x25444c#64)) s = a := by
    rw [exec_bl, pc]; rfl
  have e1 : A64.exec (.adr true (.gpr 16#5) 0x27000) a = b := by
    simp [A64.exec, execInstWithSvc, State.writeReg64, State.advancePC, a, b, State.setPC]
  have e2 : A64.exec (.ldr .W64 .X64 false (.gpr 17#5) (.Offset (.gpr 16#5) 1576#64)) b = c := by
    have rb : b.readReg64 (.gpr 16#5) = 0x2dc000 := rfl
    have hw : b.mem.canRead 0x2dc628#64 8 = true := gotMapped
    have hr : b.mem.read64 0x2dc628#64 = 0x29bf80 := resolved
    simp [A64.exec, execInstWithSvc, evalAddrMode, checkAddrSPAligned, checkRegSPAligned,
      AddrMode.baseReg, rb, MemWidth.bytes, Memory.readSized, State.writeReg]
    simp only [hw, hr]
    rfl
  have e3 : A64.exec (.addSubImm .W64 .ADD (.gpr 16#5) (.gpr 16#5) 1576#12 false) c = d := by
    simp [A64.exec, execInstWithSvc, execAddSubImm, evalAddSub, awc_add, State.readReg,
      State.readReg64, State.writeReg, State.writeReg64, State.advancePC, RegFile.read,
      RegFile.write, c, b, a, d]
  have e4 : A64.exec (.br (.gpr 17#5)) d = atCallee s := rfl
  have apc : a.pc = 0x2b5f50 := rfl
  have bpc : b.pc = 0x2b5f54 := rfl
  have cpc : c.pc = 0x2b5f58 := rfl
  have dpc : d.pc = 0x2b5f5c := rfl
  have h0 := toState (KeywordStateShiftBl.step_0 (P := P) (D := callerDom)
    (KeywordStateShiftBl.bound_0 site) pc (by decide) live (by rw [bl]; trivial)
    (runLive bl e0 live)).1 bl e0
  have h1 := toState (KeywordMemmovePlt.step_0 (P := P) (D := callerDom)
    (KeywordMemmovePlt.bound_0 plt) apc (by decide) live (by rw [adrp]; trivial)
    (runLive adrp e1 live)).1 adrp e1
  have h2 := toState (KeywordMemmovePlt.step_1 (P := P) (D := callerDom)
    (KeywordMemmovePlt.bound_1 plt) bpc (by decide) live (by rw [pull]; exact gotLoan)
    (runLive pull e2 live)).1 pull e2
  have h3 := toState (KeywordMemmovePlt.step_2 (P := P) (D := callerDom)
    (KeywordMemmovePlt.bound_2 plt) cpc (by decide) live (by rw [addGot]; trivial)
    (runLive addGot e3 live)).1 addGot e3
  have h4 := toState (KeywordMemmovePlt.step_3 (P := P) (D := callerDom)
    (KeywordMemmovePlt.bound_3 plt) dpc (by decide) live (by rw [br]; trivial)
    (runLive br e4 live)).1 br e4
  exact h0.trans fun _ h => h ▸ h1.trans fun _ h => h ▸ h2.trans fun _ h => h ▸
    h3.trans fun _ h => h ▸ h4

/-- The entry state passes the shared contract check. -/
theorem entryChecked (P : NoCompiler.Perm) (s : Arm64.State) (live : s.status = .Running)
    (x0 : x s 0 = 0x2e0940) (x1 : x s 1 = 0x2e0941) (x2 : x s 2 = 511)
    (spAligned : aligned s.sp 16) (delegated : NoCompiler.Rel.checkLoans loans P = true) :
    contract.check P (atCallee s) = true := by
  have u0 : (atCallee s).readReg64 (.gpr 0) = 0x2e0940 := x0
  have u1 : (atCallee s).readReg64 (.gpr 1) = 0x2e0941 := x1
  have u2 : (atCallee s).readReg64 (.gpr 2) = 511 := x2
  have lr : (atCallee s).readReg64 (.gpr 30#5) = 0x254450 := rfl
  have upc : (atCallee s).pc = 0x29bf80 := rfl
  have ulive : (atCallee s).status = .Running := live
  have usp : aligned (atCallee s).sp 16 := spAligned
  simp only [Core.CallContract.check, contract, a64Target, a64Abi_checkEntry_eq, NoCompiler.Rel.abi64Ok_eq,
    NoCompiler.Rel.checkStack, Core.Abi.checkStack,
    List.all_cons, List.all_nil, u0, u1, u2, lr, upc, ulive, usp, delegated, beq_self_eq_true,
    Bool.true_or]
  decide +kernel

/-- Transfer, checked entry, delegated callee and return composed on the linked image. -/
theorem stateShiftCall (image : Code) (P : NoCompiler.Perm) (s : Arm64.State)
    {returned : Arm64.State → Arm64.State → Prop}
    (site : KeywordStateShiftBl.binds image) (plt : KeywordMemmovePlt.binds image)
    (pc : s.pc = 0x25444c) (live : s.status = .Running)
    (x0 : x s 0 = 0x2e0940) (x1 : x s 1 = 0x2e0941) (x2 : x s 2 = 511)
    (spAligned : aligned s.sp 16)
    (gotMapped : s.mem.canRead 0x2dc628 8 = true) (gotLoan : P.canRead 0x2dc628 8)
    (resolved : s.mem.read64 0x2dc628 = 0x29bf80)
    (delegated : NoCompiler.Rel.checkLoans loans P = true)
    (body : ∀ u, contract.Holds P u → u.mem = s.mem →
      Exec image contract.loans contract.callee (fun v => v.pc = 0x254450 ∧ returned u v) u) :
    Reach image P callerDom (fun v => v.pc = 0x254450 ∧
      ∃ u, contract.Holds P u ∧ u.mem = s.mem ∧ returned u v) s :=
  checkedCallReturn (ra := 0x254450) (extra := (·.mem = s.mem)) rfl
    ((transfer image P s site plt pc live gotMapped gotLoan resolved).mono fun _ h =>
      h ▸ ⟨entryChecked P s live x0 x1 x2 spAligned delegated, rfl⟩)
    (Shared.Dom.sub_of_ranges (by decide)) body
    fun u _ holds mem _ hpc hret => .done ⟨hpc, u, holds, mem, hret⟩

#print axioms stateShiftCall

/-- The bridge's hand-written `liftLinked` (slice proof → linked image) is now an instance of
    the shared `liftImage`; this pins the signature it replaces. -/
example {slice image : Code} {D big : Dom} {P : NoCompiler.Perm} {Q : Arm64.State → Prop}
    {s : Arm64.State} (incl : D.sub big) (fetch : ∀ pc, D.mem pc → slice.fetch pc = image.fetch pc)
    (run : Reach slice P D Q s) : Reach image P big Q s :=
  liftImage incl fetch run

/-- The generated PLT slice, lifted into any linked image that agrees with it on its domain. -/
example (image : Code) (P : NoCompiler.Perm) (s : Arm64.State) {Q : Arm64.State → Prop}
    (fetch : ∀ pc, KeywordMemmovePlt.domain.mem pc → KeywordMemmovePlt.image.fetch pc = image.fetch pc)
    (run : Reach KeywordMemmovePlt.image P KeywordMemmovePlt.domain Q s) :
    Reach image P callerDom Q s :=
  liftImage (Shared.Dom.sub_of_ranges (by decide)) fetch run

end RelTests.KeywordStateShiftCall
