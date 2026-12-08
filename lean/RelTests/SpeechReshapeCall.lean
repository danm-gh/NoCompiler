import RelTests.Elf.SpeechReshapeMemcpy
import NoCompiler.ISA.RV64.Mixed

/-! A measured RV64 Micro Speech memcpy call through the shared `Core.CallContract` interface,
in the mixed-width model (memcpy uses RV64C; the caller is fixed width).

ELF: `speech-orig.elf` (the measured original Clang 15 -O3 baseline, 43.124 ms),
SHA-256 `a22541b725729e802bdb8dd3a1a388131ba1c51337c9144a6548463940c7f7c8`.
`RelTests/Elf/SpeechReshapeMemcpy.lean` was generated unchanged by
  `nocompiler typed image-proof speech-orig.elf --start 0x78978 --end 0x78984 --namespace SpeechReshapeMemcpy`
Exact range: `auipc ra,68; jalr -752(ra)` in `tflite::micro::EvalReshapeReference` (executed
by every Micro Speech inference) and the continuation `mv a0,s1` at the return `0x78980`.
The callee domain is the linked `memcpy` (0xbc688, 0x94 bytes) and the two `_wordcopy_*`
helpers it calls (0xbd648, 0xe6; 0xbd72e, 0xfa), as listed by `llvm-nm -S`.

Checked here: both call words execute from the bound ELF bytes in the mixed model, the
entry passes `contract.check` (target, link `0x78980` outside the callee, halfword link
alignment of the mixed profile, arguments a0–a2, SP alignment, 48-byte callee frame, loans),
the callee exits at the link, and the caller continuation executes `mv a0,s1`.

Residual entry hypotheses (explicit parameters of `reshapeCall`): the linked image binds the
three call-site words; entry pc and liveness; the runtime copy arguments `dst src n` in
a0–a2 (the reshape tensors are runtime values); 16-byte SP alignment; `P` covers the
48-byte frame below SP and the `src`/`dst` loans of `n` bytes; and the memcpy proof `body`
under those loans alone. -/
namespace RelTests.SpeechReshapeCall
open NoCompiler NoCompiler.Rel NoCompiler.Rel.RV64Mixed

set_option maxRecDepth 8192

def siteEntries : List (Word × (Width × BitVec 32)) :=
  [(0x78978, (.ordinary, SpeechReshapeMemcpy.word_0)),
   (0x7897c, (.ordinary, SpeechReshapeMemcpy.word_1)),
   (0x78980, (.ordinary, SpeechReshapeMemcpy.word_2))]

def calleeDom : Dom := [(0xbc688, 0x94), (0xbd648, 0xe6), (0xbd72e, 0xfa)]
def callerDom : Dom := SpeechReshapeMemcpy.domain ++ calleeDom

def loans (dst src n : Word) : Perm := ⟨[⟨src, n.toNat⟩], [⟨dst, n.toNat⟩]⟩

def contract (dst src n : Word) : Core.CallContract rv64MixedTarget where
  target := 0xbc688
  returnAddr := some 0x78980
  callee := calleeDom
  arguments := [(10, dst), (11, src), (12, n)]
  stackBytes := 48
  loans := loans dst src n

private theorem i0 : SpeechReshapeMemcpy.instruction_0 = .auipc Reg.ra 68 := by decide +kernel
private theorem i1 : SpeechReshapeMemcpy.instruction_1 = .jalr Reg.ra Reg.ra 0xd10 := by
  decide +kernel
private theorem i2 : SpeechReshapeMemcpy.instruction_2 = .iop .addi 10 9 0 := by decide +kernel
private theorem d0 : decodeOrdinary SpeechReshapeMemcpy.word_0 = some (.integer (.auipc Reg.ra 68)) := by
  decide +kernel
private theorem d1 :
    decodeOrdinary SpeechReshapeMemcpy.word_1 = some (.integer (.jalr Reg.ra Reg.ra 0xd10)) := by
  decide +kernel
private theorem d2 : decodeOrdinary SpeechReshapeMemcpy.word_2 = some (.integer (.iop .addi 10 9 0)) := by
  decide +kernel

private theorem f0 {image : Image} (site : image.Binds siteEntries) :
    image.fetch 0x78978 = some (.ordinary, SpeechReshapeMemcpy.word_0) := site.fetch (by decide)
private theorem f1 {image : Image} (site : image.Binds siteEntries) :
    image.fetch 0x7897c = some (.ordinary, SpeechReshapeMemcpy.word_1) := site.fetch (by decide)
private theorem f2 {image : Image} (site : image.Binds siteEntries) :
    image.fetch 0x78980 = some (.ordinary, SpeechReshapeMemcpy.word_2) := site.fetch (by decide)

/-- Integer state at the memcpy entry. -/
def atCallee (s : NoCompiler.State) : NoCompiler.State :=
  (((s.setReg Reg.ra 0xbc978).setPc 0x7897c).setReg Reg.ra 0x78980).setPc 0xbc688


theorem transfer (image : Image) (P : Perm) (s : NoCompiler.State) (fp : Reg → Word)
    (site : image.Binds siteEntries) (pc : s.pc = 0x78978) (live : s.exit = none) :
    Reach image P callerDom (· = { integer := atCallee s, fp := fp }) { integer := s, fp := fp } := by
  let a := (s.setReg Reg.ra 0xbc978).setPc 0x7897c
  have e0 : NoCompiler.exec (.auipc Reg.ra 68) s = some a := by
    simp [NoCompiler.exec, pc, a]
  have e1 : NoCompiler.exec (.jalr Reg.ra Reg.ra 0xd10) a = some (atCallee s) := by
    simp [NoCompiler.exec, jumpTo, aligned, a, atCallee]
  have h0 := ordinaryStep (D := callerDom) (P := P) (v := { integer := s, fp := fp })
    (by rw [pc]; exact f0 site) d0 (by rw [pc]; decide) live trivial e0
  have h1 := ordinaryStep (D := callerDom) (P := P) (v := { integer := a, fp := fp })
    (f1 site) d1 (show callerDom.mem 0x7897c by decide) live trivial e1
  exact h0.trans fun _ h => h ▸ h1

/-- Caller continuation at the return address: `mv a0, s1`. -/
theorem continuation (image : Image) (P : Perm) (v : RV64Mixed.State)
    (site : image.Binds siteEntries) (pc : v.integer.pc = 0x78980) (live : v.integer.exit = none) :
    Reach image P callerDom (fun w => w.integer.pc = 0x78984 ∧
      w.integer.reg 10 = v.integer.reg 9 ∧ w.integer.mem = v.integer.mem) v := by
  have run : NoCompiler.exec (.iop .addi 10 9 0) v.integer =
      some ((v.integer.setReg 10 (v.integer.reg 9)).setPc 0x78984) := by
    simp [NoCompiler.exec, evalI, pc]
  exact (ordinaryStep (D := callerDom) (P := P) (v := v) (by rw [pc]; exact f2 site) d2
    (by rw [pc]; decide) live trivial run).mono fun _ h => h ▸ ⟨rfl, by simp, rfl⟩

theorem entryChecked (P : Perm) (s : NoCompiler.State) (fp : Reg → Word) (dst src n : Word)
    (live : s.exit = none) (a0 : s.reg 10 = dst) (a1 : s.reg 11 = src) (a2 : s.reg 12 = n)
    (spAligned : aligned (s.reg Reg.sp) 16) (frame : checkStack P (s.reg Reg.sp) 48 = true)
    (delegated : checkLoans (loans dst src n) P = true) :
    (contract dst src n).check P { integer := atCallee s, fp := fp } = true := by
  have u0 : (atCallee s).reg 10 = dst := by simp +decide [atCallee, a0]
  have u1 : (atCallee s).reg 11 = src := by simp +decide [atCallee, a1]
  have u2 : (atCallee s).reg 12 = n := by simp +decide [atCallee, a2]
  have usp : (atCallee s).reg Reg.sp = s.reg Reg.sp := by
    simp +decide [atCallee]
  have ura : (atCallee s).reg Reg.ra = 0x78980 := by simp [atCallee]
  have upc : (atCallee s).pc = 0xbc688 := rfl
  have ulive : (atCallee s).exit = none := live
  simp only [Core.CallContract.check, contract, rv64MixedTarget, abi64Ok_eq, List.all_cons,
    List.all_nil, u0, u1, u2, usp, ura, upc, ulive, spAligned, frame, delegated]
  decide +kernel

/-- Transfer, checked entry, delegated memcpy, return and caller continuation. -/
theorem reshapeCall (image : Image) (P : Perm) (s : NoCompiler.State) (fp : Reg → Word)
    (dst src n : Word) {returned : RV64Mixed.State → RV64Mixed.State → Prop}
    (site : image.Binds siteEntries) (pc : s.pc = 0x78978) (live : s.exit = none)
    (a0 : s.reg 10 = dst) (a1 : s.reg 11 = src) (a2 : s.reg 12 = n)
    (spAligned : aligned (s.reg Reg.sp) 16) (frame : checkStack P (s.reg Reg.sp) 48 = true)
    (delegated : checkLoans (loans dst src n) P = true)
    (body : ∀ u, (contract dst src n).Holds P u →
      Core.Exec (Step image (loans dst src n)) (fun v => calleeDom.mem v.integer.pc)
        (fun v => v.integer.pc = 0x78980 ∧ v.integer.exit = none ∧ returned u v) u) :
    Reach image P callerDom (fun w => w.integer.pc = 0x78984 ∧
      ∃ u v, (contract dst src n).Holds P u ∧ returned u v ∧
        w.integer.reg 10 = v.integer.reg 9 ∧ w.integer.mem = v.integer.mem) { integer := s, fp := fp } :=
  checkedCallReturn (ra := 0x78980) (extra := fun _ => True)
    (returned := fun u v => v.integer.exit = none ∧ returned u v) rfl
    ((transfer image P s fp site pc live).mono fun _ h =>
      h ▸ ⟨entryChecked P s fp dst src n live a0 a1 a2 spAligned frame delegated, trivial⟩)
    (Shared.Dom.sub_of_ranges (show calleeDom.all (callerDom.contains ·) = true by decide))
    (fun u holds _ => body u holds)
    fun u v holds _ _ hpc ⟨vlive, hret⟩ =>
      (continuation image P v site hpc vlive).mono fun _ ⟨wpc, wa0, wmem⟩ =>
        ⟨wpc, u, v, holds, hret, wa0, wmem⟩

#print axioms reshapeCall

end RelTests.SpeechReshapeCall
