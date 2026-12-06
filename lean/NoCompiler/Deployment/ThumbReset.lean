import NoCompiler.Deployment.BindThumb
import NoCompiler.Deployment.Target

/-!
A static Cortex-M ELF32 handoff after reset-vector fetch. The board supplies
the vector address and an allowed stack interval; the loader installs PT_LOAD
bytes at their linked virtual addresses. Unmapped bytes and unmodeled reset
values are supplied by the environment. Reset does not execute startup code.
-/
namespace NoCompiler.Deployment.ThumbReset
open Armv7em
open Image (Class Phdr PT_LOAD)

/-- The board address of the reset vectors and the stack interval.
    The initial stack pointer may equal the upper end. -/
structure Board where
  vectors : Addr32
  stackLo : Addr32
  stackHi : Addr32

/-- Place the linked PT_LOAD bytes, including zero fill, in the backing memory. -/
def memory (img : Image.Image) (outside : Addr32 → Byte) (a : Addr32) : Byte :=
  (img.byte a.toNat).map UInt8.toBitVec |>.getD (outside a)

def vectorSP (board : Board) (img : Image.Image) : Word32 :=
  read32 (memory img fun _ => 0) board.vectors

def vectorPC (board : Board) (img : Image.Image) : Word32 :=
  read32 (memory img fun _ => 0) (board.vectors + 4)

def entry (board : Board) (img : Image.Image) : Addr32 :=
  vectorPC board img &&& ~~~1

def imageOk (img : Image.Image) : Bool :=
  decide (img.cls = .elf32) && decide (img.kind = .exec) && img.machine == 40 &&
    img.interp.isNone && !img.dynamic

def vectorsOk (board : Board) (img : Image.Image) : Bool :=
  decide (board.vectors.toNat % 4 = 0) && decide (board.vectors.toNat + 8 ≤ 2 ^ 32) &&
  (List.range 8).all (fun i => img.readable (board.vectors.toNat + i) &&
    (img.byte (board.vectors.toNat + i)).isSome)

def stackOk (board : Board) (sp : Word32) : Bool :=
  decide (aligned32 sp 8) && decide (board.stackLo.toNat < sp.toNat) &&
    decide (sp.toNat ≤ board.stackHi.toNat)

def resetPcOk (board : Board) (img : Image.Image) : Bool :=
  let pc := entry board img
  (vectorPC board img).getLsbD 0 && img.executable pc.toNat && img.executable (pc.toNat + 1)

/-- The static slice checks a complete vector pair and both bytes of the first
    instruction halfword. A full code range is bound separately by `thumbBind`. -/
def check (board : Board) (img : Image.Image) : Bool :=
  imageOk img && vectorsOk board img && stackOk board (vectorSP board img) && resetPcOk board img

/-- Reset supplies SP and PC. The seed supplies unspecified registers and
    flags and the backing bytes outside the image. -/
def initial (board : Board) (img : Image.Image) (seed : State) : State :=
  { seed with
    regs := fun r => if r = Reg4.sp then vectorSP board img else seed.regs r
    pc := entry board img
    itState := 0
    mem := memory img seed.mem
    halted := false }

/-- A legal handoff binds the image to the input ELF and checks the board profile. -/
def target (board : Board) (img : Image.Image) : Target ByteArray State State :=
  ⟨fun bytes _ => Image.parse bytes = some img ∧ check board img = true,
    fun _ seed => initial board img seed⟩

theorem vectorSP_initial (board : Board) (img : Image.Image) (seed : State) :
    (initial board img seed).reg Reg4.sp = vectorSP board img := by
  simp [initial, State.reg, show Reg4.sp ≠ Reg4.pc by decide]

/-- The decoded PC is halfword-aligned and comes from a Thumb reset vector. -/
theorem entry_aligned (board : Board) (img : Image.Image) : (entry board img).getLsbD 0 = false := by
  simp [entry]

theorem boot_bounds {board : Board} {img : Image.Image} (checked : check board img = true) :
    (vectorPC board img).getLsbD 0 = true ∧ (vectorSP board img).toNat % 8 = 0 ∧
    board.stackLo.toNat < (vectorSP board img).toNat ∧
    (vectorSP board img).toNat ≤ board.stackHi.toNat ∧ img.executable (entry board img).toNat = true := by
  simp only [check, stackOk, resetPcOk, aligned32, Bool.and_eq_true, decide_eq_true_eq] at checked
  obtain ⟨⟨_, ⟨⟨aligned, low⟩, high⟩⟩, ⟨⟨thumb, executable⟩, _⟩⟩ := checked
  exact ⟨thumb, of_decide_eq_true aligned, low, high, executable⟩

/-- Reading a mapped vector word is independent of the backing memory. -/
theorem readMappedVector (byteAt : Nat → Option UInt8) (vectors : Addr32)
    (nowrap : vectors.toNat + 8 ≤ 2 ^ 32)
    (present : ∀ i < 8, (byteAt (vectors.toNat + i)).isSome = true)
    (outside : Addr32 → Byte) {offset : Nat} (fits : offset + 4 ≤ 8) :
    read32 (fun a => (byteAt a.toNat).map UInt8.toBitVec |>.getD (outside a))
      (vectors + BitVec.ofNat 32 offset) =
    read32 (fun a => (byteAt a.toNat).map UInt8.toBitVec |>.getD 0)
      (vectors + BitVec.ofNat 32 offset) := by
  unfold read32
  congr 1
  apply Shared.readLE_congr
  intro i hi
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hlt : vectors.toNat + (offset + i) < 2 ^ 32 := by omega
  have actual : (vectors + BitVec.ofNat 32 (offset + i)).toNat =
      vectors.toNat + (offset + i) := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : offset + i < 2 ^ 32),
      Nat.mod_eq_of_lt hlt]
  rw [actual]
  have presentByte := present (offset + i) (by omega)
  cases hb : byteAt (vectors.toNat + (offset + i)) with
  | none => simp [hb] at presentByte
  | some _ => simp

private theorem vector_read {board : Board} {img : Image.Image} (checked : vectorsOk board img = true)
    (outside : Addr32 → Byte) {offset : Nat} (fits : offset + 4 ≤ 8) :
    read32 (memory img outside) (board.vectors + BitVec.ofNat 32 offset) =
      read32 (memory img fun _ => 0) (board.vectors + BitVec.ofNat 32 offset) := by
  simp only [vectorsOk, Bool.and_eq_true, decide_eq_true_eq] at checked
  obtain ⟨⟨_, nowrap⟩, present⟩ := checked
  exact readMappedVector img.byte board.vectors nowrap
    (fun i hi => (Bool.and_eq_true_iff.mp (List.all_eq_true.mp present i (List.mem_range.mpr hi))).2)
    outside fits

/-- The state is driven by the actual mapped vector table, independently of
    memory outside the ELF's mappings. -/
theorem vectors_loaded {board : Board} {img : Image.Image} {seed : State}
    (checked : check board img = true) :
    read32 (initial board img seed).mem board.vectors = vectorSP board img ∧
    read32 (initial board img seed).mem (board.vectors + 4) = vectorPC board img := by
  have hv := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp checked).1).1).2
  exact ⟨by simpa [vectorSP, initial] using vector_read hv seed.mem (offset := 0) (by decide),
    vector_read hv seed.mem (offset := 4) (by decide)⟩

/-- The model of a board handoff covers whichever unspecified registers and
    backing bytes the environment supplies. -/
def ProjectedHandoff (board : Board) (img : Image.Image) (bytes : ByteArray) (s : State) : Prop :=
  Image.parse bytes = some img ∧ check board img = true ∧ s.pc = entry board img ∧
  s.reg Reg4.sp = vectorSP board img ∧ s.itState = 0 ∧ s.halted = false ∧
  ∀ a b, img.byte a.toNat = some b → s.mem a = b.toBitVec

theorem representsHandoffs (board : Board) (img : Image.Image) :
    (target board img).RepresentsHandoffs (ProjectedHandoff board img) := by
  rintro bytes s ⟨parsed, check, pc, sp, it, live, mapped⟩
  refine ⟨s, ⟨parsed, check⟩, ?_⟩
  have regs : (fun r => if r = Reg4.sp then vectorSP board img else s.regs r) = s.regs := by
    funext r
    by_cases equal : r = Reg4.sp
    · subst r
      simpa [State.reg, show Reg4.sp ≠ Reg4.pc by decide] using sp.symm
    · simp [equal]
  have mem : memory img s.mem = s.mem := by
    funext a
    unfold memory
    cases h : img.byte a.toNat with
    | none => simp
    | some b => simpa [h] using (mapped a b h).symm
  change initial board img s = s
  simp only [initial, regs, mem, ← pc, ← it, ← live]

/-- Code binding from the ELF is preserved by this startup's memory construction. -/
theorem memory_holds {img : Image.Image} {bytes : ByteArray} (parsed : Image.parse bytes = some img)
    (class32 : img.cls = .elf32) (outside : Addr32 → Byte) :
    Image.Holds img 0 (memory img outside) := by
  intro a b executable value
  have address : a < 2 ^ 32 := by
    cases seg : img.segmentAt a with
    | none => simp [Image.Image.byte, seg] at value
    | some p =>
      have member := List.mem_of_find?_eq_some seg
      have inside := List.find?_some (p := fun q : Phdr => q.contains a) seg
      have hvalid := (Image.parse_eq parsed).2
      simp only [Image.valid, Bool.and_eq_true, List.all_eq_true] at hvalid
      obtain ⟨inHeaders, load⟩ := List.mem_filter.1 member
      have ok := hvalid.1.1.1.2 p inHeaders
      simp only [load, ↓reduceIte, class32, Class.bits, Phdr.validLoad, Bool.and_eq_true,
        decide_eq_true_eq] at ok
      unfold Phdr.contains at inside
      simp only [decide_eq_true_eq] at inside
      omega
  unfold memory
  rw [Nat.zero_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt address, value]
  rfl

theorem loaded {board : Board} {img : Image.Image} {bytes : ByteArray} {seed : State}
    {code : Code} {L : Nat}
    (legal : (target board img).legal bytes seed)
    (bound : Image.thumbBind img L code = true) (base : code.base = BitVec.ofNat 32 L) :
    code.Loaded (initial board img seed).mem := by
  have cls : img.cls = .elf32 := by
    have profile := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp legal.2).1).1).1
    simp only [imageOk, Bool.and_eq_true, decide_eq_true_eq] at profile
    exact profile.1.1.1.1
  exact (Image.thumbBind_loaded bound (memory_holds legal.1 cls seed.mem)
    (by simpa only [Nat.zero_add] using base)).1

end NoCompiler.Deployment.ThumbReset
