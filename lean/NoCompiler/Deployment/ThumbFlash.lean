import NoCompiler.Deployment.ThumbReset

/-!
The cold-reset Flash view uses ELF load addresses. SRAM contents come from the
power-on state until the firmware initializes them.
-/
namespace NoCompiler.Deployment.ThumbFlash

open Armv7em
open Image (Phdr)

structure Board where
  reset : ThumbReset.Board
  flashLo : Nat
  flashHi : Nat
  sramLo : Nat
  sramHi : Nat
  stackBudget : Nat

def payloads (img : Image.Image) : List Phdr :=
  img.loads.filter (fun p => p.filesz > 0)

def lmaContains (p : Phdr) (a : Nat) : Bool :=
  decide (p.paddr ≤ a ∧ a < p.paddr + p.filesz)

def disjoint (p q : Phdr) : Bool :=
  decide (p.paddr + p.filesz ≤ q.paddr ∨ q.paddr + q.filesz ≤ p.paddr)

def disjointPayloads : List Phdr → Bool
  | [] => true
  | p :: ps => ps.all (disjoint p) && disjointPayloads ps

def flashByte (img : Image.Image) (a : Nat) : Option UInt8 :=
  ((payloads img).find? (fun p => lmaContains p a)).map
    (fun p => img.bytes.data[p.offset + (a - p.paddr)]?.getD 0)

def memory (img : Image.Image) (outside : Addr32 → Byte) (a : Addr32) : Byte :=
  (flashByte img a.toNat).map UInt8.toBitVec |>.getD (outside a)

def xip (p : Phdr) : Bool :=
  decide (p.paddr = p.vaddr ∧ p.filesz = p.memsz) && !p.writable

def stackOk (board : Board) (img : Image.Image) (sp : Addr32) : Bool :=
  ThumbReset.stackOk board.reset sp &&
    decide (board.sramLo + board.stackBudget ≤ sp.toNat ∧ sp.toNat ≤ board.sramHi) &&
    img.loads.all (fun p =>
      !p.writable || decide (p.vaddr + p.memsz ≤ sp.toNat - board.stackBudget ∨ sp.toNat ≤ p.vaddr))

def vectors (board : Board) (img : Image.Image) : Addr32 × Addr32 :=
  let mem := memory img (fun _ => 0)
  (read32 mem board.reset.vectors, read32 mem (board.reset.vectors + 4))

def windowsOk (board : Board) : Bool :=
  decide (board.flashLo < board.flashHi ∧ board.flashHi ≤ 2 ^ 32 ∧
    board.sramLo < board.sramHi ∧ board.sramHi ≤ 2 ^ 32 ∧
    (board.flashHi ≤ board.sramLo ∨ board.sramHi ≤ board.flashLo))

def layoutOk (board : Board) (img : Image.Image) : Bool :=
  windowsOk board &&
    (payloads img).all (fun p =>
      decide (board.flashLo ≤ p.paddr ∧ p.paddr + p.filesz ≤ board.flashHi)) &&
    disjointPayloads (payloads img) &&
    img.loads.all (fun p =>
      (!p.executable || xip p) &&
      (!p.writable || decide (board.sramLo ≤ p.vaddr ∧ p.vaddr + p.memsz ≤ board.sramHi)))

def vectorsOk (board : Board) (img : Image.Image) : Bool :=
  decide (board.reset.vectors.toNat % 128 = 0 ∧ board.reset.vectors.toNat + 8 ≤ 2 ^ 32) &&
    (List.range 8).all (fun i => (flashByte img (board.reset.vectors.toNat + i)).isSome)

def resetPcOk (img : Image.Image) (rawPC : Addr32) : Bool :=
  let pc := rawPC &&& ~~~1
  rawPC.getLsbD 0 && decide (rawPC.toNat < 0xF0000000) &&
    img.executable pc.toNat && img.executable (pc.toNat + 1)

def check (board : Board) (img : Image.Image) : Bool :=
  let (sp, rawPC) := vectors board img
  ThumbReset.imageOk img && layoutOk board img && vectorsOk board img &&
    stackOk board img sp && resetPcOk img rawPC

/-- The modeled architectural state immediately after cold reset. -/
def initial (board : Board) (img : Image.Image) (seed : State) : State :=
  let (sp, rawPC) := vectors board img
  { seed with
    regs := fun r => if r = Reg4.sp then sp else if r = Reg4.lr then 0xFFFFFFFF else seed.regs r
    pc := rawPC &&& ~~~1
    itState := 0
    mem := memory img seed.mem
    halted := false }

def target (board : Board) (img : Image.Image) : Target ByteArray State State :=
  ⟨fun bytes _ => Image.parse bytes = some img ∧ check board img = true,
    fun _ seed => initial board img seed⟩

theorem layout_of_check {board : Board} {img : Image.Image}
    (checked : check board img = true) : layoutOk board img = true := by
  simp only [check, Bool.and_eq_true] at checked
  exact checked.1.1.1.2

theorem stack_aligned {board : Board} {img : Image.Image} {seed : State}
    (checked : check board img = true) : aligned32 ((initial board img seed).reg Reg4.sp) 8 := by
  simp only [check, stackOk, ThumbReset.stackOk, Bool.and_eq_true] at checked
  change aligned32 (vectors board img).1 8
  exact of_decide_eq_true checked.1.2.1.1.1.1

theorem vectors_loaded {board : Board} {img : Image.Image} {seed : State}
    (checked : check board img = true) :
    read32 (initial board img seed).mem board.reset.vectors = (vectors board img).1 ∧
    read32 (initial board img seed).mem (board.reset.vectors + 4) = (vectors board img).2 := by
  have hv : vectorsOk board img = true := by
    simp only [check, Bool.and_eq_true] at checked
    exact checked.1.1.2
  simp only [vectorsOk, Bool.and_eq_true, decide_eq_true_eq] at hv
  have read {n : Nat} (fits : n + 4 ≤ 8) :=
    ThumbReset.readMappedVector (flashByte img) board.reset.vectors hv.1.2
      (fun i hi => List.all_eq_true.mp hv.2 i (List.mem_range.mpr hi)) seed.mem fits
  refine ⟨?_, read (n := 4) (by decide)⟩
  have first := read (n := 0) (by decide)
  simp only [BitVec.add_zero] at first
  exact first

/-- Non-Flash bytes, including the entire SRAM window, retain their power-on value. -/
theorem memory_outside_flash {board : Board} {img : Image.Image}
    (layout : layoutOk board img = true) (outside : Addr32 → Byte) {a : Addr32}
    (notFlash : a.toNat < board.flashLo ∨ board.flashHi ≤ a.toNat) :
    memory img outside a = outside a := by
  have bounds := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp layout).1).1).2
  unfold memory flashByte
  cases found : (payloads img).find? (fun p => lmaContains p a.toNat) with
  | none => rfl
  | some p =>
    have member := List.mem_of_find?_eq_some found
    have contains := List.find?_some found
    have fits := List.all_eq_true.mp bounds p member
    simp only [lmaContains, decide_eq_true_eq] at contains fits
    omega

theorem memory_in_sram {board : Board} {img : Image.Image}
    (layout : layoutOk board img = true) (outside : Addr32 → Byte) {a : Addr32}
    (lo : board.sramLo ≤ a.toNat) (hi : a.toNat < board.sramHi) :
    memory img outside a = outside a := by
  have windows := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp layout).1).1).1
  have apart := (of_decide_eq_true windows).2.2.2.2
  apply memory_outside_flash layout outside
  rcases apart with h | h <;> omega

private theorem findPayload {ps : List Phdr} {p : Phdr} {a : Nat}
    (apart : disjointPayloads ps = true) (member : p ∈ ps) (contains : lmaContains p a = true) :
    ps.find? (fun q => lmaContains q a) = some p := by
  induction ps with
  | nil => simp at member
  | cons q qs ih =>
    obtain ⟨headApart, tailApart⟩ := Bool.and_eq_true_iff.mp apart
    rcases List.mem_cons.mp member with eq | tail
    · subst q
      simp [contains]
    · have excludes : lmaContains q a = false := by
        cases hq : lmaContains q a with
        | false => rfl
        | true =>
          have hpq := List.all_eq_true.mp headApart p tail
          simp only [lmaContains, disjoint, decide_eq_true_eq] at contains hq hpq
          omega
      simp [excludes, ih tailApart tail]

theorem holds_executable {board : Board} {img : Image.Image}
    (layout : layoutOk board img = true) (outside : Addr32 → Byte) :
    Image.Holds img 0 (memory img outside) := by
  intro a b executable value
  cases found : img.segmentAt a with
  | none => simp [Image.Image.executable, found] at executable
  | some p =>
    have member : p ∈ img.loads := List.mem_of_find?_eq_some found
    have atAddr := List.find?_some (p := fun q : Phdr => q.contains a) found
    have exec : p.executable = true := by simpa [Image.Image.executable, found] using executable
    obtain ⟨layoutPrefix, segments⟩ := Bool.and_eq_true_iff.mp layout
    obtain ⟨flashBounds, apart⟩ := Bool.and_eq_true_iff.mp layoutPrefix
    have hseg := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp segments p member)).1
    have hx : xip p = true := by simpa [exec] using hseg
    obtain ⟨eqAddr, eqSize⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp hx).1
    simp only [Phdr.contains, decide_eq_true_eq] at atAddr
    have inFile : a < p.vaddr + p.filesz := by omega
    have payload : p ∈ payloads img := by
      simp [payloads, member, show p.filesz > 0 by omega]
    have inFlash : lmaContains p a = true := by
      simp [lmaContains, eqAddr, atAddr.1, inFile]
    have fits := List.all_eq_true.mp (Bool.and_eq_true_iff.mp flashBounds).2 p payload
    have hi := (of_decide_eq_true (Bool.and_eq_true_iff.mp flashBounds).1).2.1
    have nowrap : a < 2 ^ 32 := by
      have := of_decide_eq_true fits
      omega
    have result : flashByte img a = some b := by
      simpa [flashByte, findPayload apart payload inFlash, eqAddr] using
        (show (some (img.bytes.data[p.offset + (a - p.vaddr)]?.getD 0)) = some b by
          simpa [Image.Image.byte, found, inFile] using value)
    simp [memory, result, Nat.mod_eq_of_lt nowrap]

theorem loaded {board : Board} {img : Image.Image} {seed : State} {code : Code} {L : Nat}
    (layout : layoutOk board img = true)
    (bound : Image.thumbBind img L code = true) (base : code.base = BitVec.ofNat 32 L) :
    code.Loaded (initial board img seed).mem :=
  (Image.thumbBind_loaded bound (holds_executable layout seed.mem)
    (by simpa only [Nat.zero_add] using base)).1

end NoCompiler.Deployment.ThumbFlash
