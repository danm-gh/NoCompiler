/-!
# The ELF image layer (ISA-free)

What an ELF file says about the bytes of a program, for binding a proof about code to the bytes
of a file (guarantee level L2, docs/deployment/elf-image.md). No loader semantics: no page
rounding, no relocation, no dynamic linking. Addresses are link-time virtual addresses; for an
`ET_DYN` image the run-time address is a load base plus that, which an L2 theorem states as its
relocation assumption.

* ELF32 and ELF64, little-endian, `ET_EXEC` and `ET_DYN` (a position-independent executable or a
  dynamically linked one: `PT_INTERP` and `PT_DYNAMIC` are accepted and recorded, not
  interpreted). `ET_REL`, `ET_CORE` and unknown types are rejected.
* `PT_LOAD` segments: in the file, `p_filesz ≤ p_memsz`, nonempty, inside the address space,
  pairwise disjoint in memory. Bytes past `p_filesz` read as zero.
* Known metadata headers (`PT_DYNAMIC`, `PT_INTERP` once, `PT_NOTE`, `PT_PHDR`, `PT_TLS`, the GNU
  ones, processor-specific attribute/unwind tables) must lie in the file; any other type rejects
  the image.
* The entry address lies in the file bytes of an executable segment. Its alignment and meaning
  (e.g. the Thumb bit) are the ISA binding's.

The decoder is total; `parse` returns it only when the Boolean `valid` holds, and the theorems
below turn `parse bytes = some img` into the facts the binding uses.

The Linux loader model of L4 (`Deployment.ELF`, `parseElfWith`, ET_EXEC only, page-granular
mappings) is separate and unchanged.
-/
namespace NoCompiler.Deployment.Image

/-- `n` little-endian bytes at `offset` (missing bytes read as 0; `valid` keeps reads in range). -/
def le (bytes : ByteArray) (offset : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => (bytes.data[offset]?.getD 0).toNat + 256 * le bytes (offset + 1) n

inductive Class where
  | elf32
  | elf64
  deriving DecidableEq, Repr

def Class.bits : Class → Nat
  | .elf32 => 32
  | .elf64 => 64

inductive Kind where
  | exec
  | dyn
  deriving DecidableEq, Repr

/-- A program header, in the fields this layer uses. -/
structure Phdr where
  type : Nat
  flags : Nat
  offset : Nat
  vaddr : Nat
  paddr : Nat
  filesz : Nat
  memsz : Nat
  deriving DecidableEq, Repr

def PT_LOAD := 1
def PT_DYNAMIC := 2
def PT_INTERP := 3

/-- Program header types that map no bytes and may be ignored for byte binding. -/
def metadataTypes : List Nat :=
  [2, 3, 4, 6, 7,                                  -- DYNAMIC, INTERP, NOTE, PHDR, TLS
   0x6474e550, 0x6474e551, 0x6474e552, 0x6474e553, -- GNU_EH_FRAME, GNU_STACK, GNU_RELRO, GNU_PROPERTY
   0x70000000, 0x70000001, 0x70000002, 0x70000003] -- processor-specific: ARM/RISC-V attributes, ARM_EXIDX

def Phdr.readable (p : Phdr) : Bool := p.flags.testBit 2
def Phdr.writable (p : Phdr) : Bool := p.flags.testBit 1
def Phdr.executable (p : Phdr) : Bool := p.flags.testBit 0

/-- The address is in the segment's memory image. -/
def Phdr.contains (p : Phdr) (a : Nat) : Bool := decide (p.vaddr ≤ a ∧ a < p.vaddr + p.memsz)

/-- The address is in the part of the segment that comes from the file. -/
def Phdr.inFile (p : Phdr) (a : Nat) : Bool := decide (p.vaddr ≤ a ∧ a < p.vaddr + p.filesz)

def Phdr.disjoint (p q : Phdr) : Bool :=
  decide (p.vaddr + p.memsz ≤ q.vaddr ∨ q.vaddr + q.memsz ≤ p.vaddr)

structure Image where
  bytes : ByteArray
  cls : Class
  kind : Kind
  machine : Nat
  entry : Nat
  phdrs : List Phdr

def Image.loads (img : Image) : List Phdr := img.phdrs.filter (·.type == PT_LOAD)

/-- The `PT_INTERP` header, if any: the image asks for a dynamic loader (recorded, not modelled). -/
def Image.interp (img : Image) : Option Phdr := img.phdrs.find? (·.type == PT_INTERP)

def Image.dynamic (img : Image) : Bool := img.phdrs.any (·.type == PT_DYNAMIC)

/-- The segment that maps `a`. -/
def Image.segmentAt (img : Image) (a : Nat) : Option Phdr := img.loads.find? (·.contains a)

/-- The byte at link-time address `a`: from the file, or zero past `p_filesz`. -/
def Image.byte (img : Image) (a : Nat) : Option UInt8 :=
  (img.segmentAt a).map fun p =>
    if a < p.vaddr + p.filesz then img.bytes.data[p.offset + (a - p.vaddr)]?.getD 0 else 0

def Image.readable (img : Image) (a : Nat) : Bool := (img.segmentAt a).any (·.readable)
def Image.writable (img : Image) (a : Nat) : Bool := (img.segmentAt a).any (·.writable)
def Image.executable (img : Image) (a : Nat) : Bool := (img.segmentAt a).any (·.executable)

/-! ## Decoding -/

/-- Header field offsets and sizes per class: (entry, phoff, ehsize, phentsize, phnum, width). -/
private def layout : Class → Nat × Nat × Nat × Nat × Nat × Nat
  | .elf64 => (24, 32, 52, 54, 56, 8)
  | .elf32 => (24, 28, 40, 42, 44, 4)

def Class.phentsize : Class → Nat
  | .elf32 => 32
  | .elf64 => 56

def decodePhdr (bytes : ByteArray) (cls : Class) (at_ : Nat) : Phdr :=
  let f := fun o n => le bytes (at_ + o) n
  match cls with
  | .elf64 => ⟨f 0 4, f 4 4, f 8 8, f 16 8, f 24 8, f 32 8, f 40 8⟩
  | .elf32 => ⟨f 0 4, f 24 4, f 4 4, f 8 4, f 12 4, f 16 4, f 20 4⟩

def headerClass (bytes : ByteArray) : Class := if le bytes 4 1 == 1 then .elf32 else .elf64

def phoff (bytes : ByteArray) : Nat :=
  let cls := headerClass bytes
  let (_, po, _, _, _, w) := layout cls
  le bytes po w

def phnum (bytes : ByteArray) : Nat :=
  let (_, _, _, _, pn, _) := layout (headerClass bytes)
  le bytes pn 2

/-- The image as the header describes it, whether or not it is valid. -/
def decode (bytes : ByteArray) : Image :=
  let cls := headerClass bytes
  let (en, _, _, _, _, w) := layout cls
  { bytes
    cls
    kind := if le bytes 16 2 == 3 then .dyn else .exec
    machine := le bytes 18 2
    entry := le bytes en w
    phdrs := (List.range (phnum bytes)).map fun i =>
      decodePhdr bytes cls (phoff bytes + i * cls.phentsize) }

/-! ## Validity -/

def pairwiseDisjoint : List Phdr → Bool
  | [] => true
  | p :: rest => rest.all (p.disjoint ·) && pairwiseDisjoint rest

def Phdr.inBytes (p : Phdr) (size : Nat) : Bool := decide (p.offset + p.filesz ≤ size)

def Phdr.validLoad (p : Phdr) (size bits : Nat) : Bool :=
  p.inBytes size && decide (p.filesz ≤ p.memsz ∧ 0 < p.memsz ∧ p.vaddr + p.memsz ≤ 2 ^ bits ∧ p.flags < 8)

/-- `ET_EXEC` or `ET_DYN`. -/
def typeOk (bytes : ByteArray) : Bool := le bytes 16 2 == 2 || le bytes 16 2 == 3

def shapeOk (bytes : ByteArray) : Bool :=
  let cls := headerClass bytes
  let (_, _, eh, pe, _, _) := layout cls
  decide (64 ≤ bytes.size ∨ (cls = .elf32 ∧ 52 ≤ bytes.size)) &&
  le bytes 0 4 == 0x464c457f && (le bytes 4 1 == 1 || le bytes 4 1 == 2) && le bytes 5 1 == 1 &&
  le bytes 6 1 == 1 && le bytes 20 4 == 1 &&
  le bytes eh 2 == (if cls = .elf32 then 52 else 64) && le bytes pe 2 == cls.phentsize &&
  decide (0 < phnum bytes ∧ phoff bytes + phnum bytes * cls.phentsize ≤ bytes.size)

def headerOk (bytes : ByteArray) : Bool := typeOk bytes && shapeOk bytes

def valid (img : Image) : Bool :=
  headerOk img.bytes &&
  img.phdrs.all (fun p =>
    if p.type == PT_LOAD then p.validLoad img.bytes.size img.cls.bits
    else metadataTypes.contains p.type && p.inBytes img.bytes.size) &&
  (img.phdrs.filter (·.type == PT_INTERP)).length ≤ 1 &&
  pairwiseDisjoint img.loads &&
  img.loads.any (fun p => p.executable && p.inFile img.entry)

/-- The ISA-free reading of an ELF file: `some` exactly when the header and program headers pass
    `valid`. The caller checks `machine` (the ISA binding does). -/
def parse (bytes : ByteArray) : Option Image :=
  let img := decode bytes
  if valid img then some img else none

/-! ## What a parsed image guarantees -/

theorem parse_eq {bytes : ByteArray} {img : Image} (h : parse bytes = some img) :
    img = decode bytes ∧ valid img = true := by
  unfold parse at h
  by_cases hv : valid (decode bytes) = true
  · simp only [hv, ↓reduceIte, Option.some.injEq] at h
    exact ⟨h.symm, h ▸ hv⟩
  · simp [hv] at h

theorem parse_bytes {bytes : ByteArray} {img : Image} (h : parse bytes = some img) :
    img.bytes = bytes := by
  rw [(parse_eq h).1]; rfl

private theorem valid_header {img : Image} (h : valid img = true) : headerOk img.bytes = true := by
  simp only [valid, Bool.and_eq_true] at h
  exact h.1.1.1.1

/-- Only `ET_EXEC` (2) and `ET_DYN` (3) parse: `ET_REL`, `ET_CORE` and others are rejected. -/
theorem parse_type {bytes : ByteArray} {img : Image} (h : parse bytes = some img) :
    le bytes 16 2 = 2 ∨ le bytes 16 2 = 3 := by
  have hv := valid_header (parse_eq h).2
  rw [parse_bytes h] at hv
  simp only [headerOk, typeOk, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hv
  exact hv.1

theorem pairwiseDisjoint_sound : ∀ {l : List Phdr}, pairwiseDisjoint l = true →
    l.Pairwise (fun p q => p.disjoint q = true)
  | [], _ => .nil
  | p :: rest, h => by
    simp only [pairwiseDisjoint, Bool.and_eq_true, List.all_eq_true] at h
    exact .cons (fun q hq => h.1 q hq) (pairwiseDisjoint_sound h.2)

private theorem valid_loads {img : Image} (h : valid img = true) :
    pairwiseDisjoint img.loads = true ∧
    (∀ p ∈ img.loads, p.validLoad img.bytes.size img.cls.bits = true) ∧
    img.loads.any (fun p => p.executable && p.inFile img.entry) = true := by
  simp only [valid, Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨h.1.2, fun p hp => ?_, h.2⟩
  have hl := List.mem_filter.mp hp
  have := h.1.1.1.2 p hl.1
  simpa [hl.2] using this

/-- The loads of a parsed image are pairwise disjoint in memory. -/
theorem parse_disjoint {bytes : ByteArray} {img : Image} (h : parse bytes = some img) :
    img.loads.Pairwise (fun p q => p.disjoint q = true) :=
  pairwiseDisjoint_sound (valid_loads (parse_eq h).2).1

/-- Every load's file bytes lie in the file. -/
theorem parse_load_inBytes {bytes : ByteArray} {img : Image} (h : parse bytes = some img)
    {p : Phdr} (hp : p ∈ img.loads) : p.offset + p.filesz ≤ bytes.size ∧ p.filesz ≤ p.memsz := by
  have := (valid_loads (parse_eq h).2).2.1 p hp
  rw [parse_bytes h] at this
  simp only [Phdr.validLoad, Phdr.inBytes, Bool.and_eq_true, decide_eq_true_eq] at this
  exact ⟨this.1, this.2.1⟩

/-- The entry lies in the file bytes of an executable load. -/
theorem parse_entry {bytes : ByteArray} {img : Image} (h : parse bytes = some img) :
    ∃ p ∈ img.loads, p.executable = true ∧ p.vaddr ≤ img.entry ∧ img.entry < p.vaddr + p.filesz := by
  have := (valid_loads (parse_eq h).2).2.2
  simp only [List.any_eq_true, Bool.and_eq_true, Phdr.inFile, decide_eq_true_eq] at this
  obtain ⟨p, hp, ex, lo, hi⟩ := this
  exact ⟨p, hp, ex, lo, hi⟩

private theorem disjoint_not_both {p q : Phdr} {a : Nat} (d : p.disjoint q = true)
    (hp : p.contains a = true) (hq : q.contains a = true) : False := by
  simp only [Phdr.disjoint, Phdr.contains, decide_eq_true_eq] at d hp hq
  omega

/-- In pairwise disjoint segments, the one found for `a` is the one that contains it. -/
theorem find_unique : ∀ {l : List Phdr} {p : Phdr} {a : Nat},
    l.Pairwise (fun p q => p.disjoint q = true) → p ∈ l → p.contains a = true →
    l.find? (·.contains a) = some p
  | [], _, _, _, hp, _ => by cases hp
  | q :: rest, p, a, hd, hp, hc => by
    rw [List.find?_cons]
    rcases List.mem_cons.mp hp with rfl | hr
    · simp [hc]
    · have hq : q.contains a = false := by
        cases e : q.contains a
        · rfl
        · exact (disjoint_not_both (List.rel_of_pairwise_cons hd hr) e hc).elim
      simp only [hq]
      exact find_unique (List.Pairwise.of_cons hd) hr hc

/-- The segment that maps an address is the load that contains it. -/
theorem parse_segmentAt {bytes : ByteArray} {img : Image} (h : parse bytes = some img)
    {p : Phdr} (hp : p ∈ img.loads) {a : Nat} (ha : p.contains a = true) :
    img.segmentAt a = some p :=
  find_unique (parse_disjoint h) hp ha

/-- **Byte binding.** A byte in the file part of a load is the file's byte at its offset. -/
theorem parse_byte_file {bytes : ByteArray} {img : Image} (h : parse bytes = some img)
    {p : Phdr} (hp : p ∈ img.loads) {a : Nat} (lo : p.vaddr ≤ a) (hi : a < p.vaddr + p.filesz) :
    ∃ hb : p.offset + (a - p.vaddr) < bytes.size,
      img.byte a = some bytes.data[p.offset + (a - p.vaddr)] := by
  have ⟨inb, le_mem⟩ := parse_load_inBytes h hp
  have hc : p.contains a = true := by
    simp only [Phdr.contains, decide_eq_true_eq]; omega
  have hb : p.offset + (a - p.vaddr) < bytes.size := by omega
  refine ⟨hb, ?_⟩
  have hb' : p.offset + (a - p.vaddr) < bytes.data.size := hb
  unfold Image.byte
  rw [parse_segmentAt h hp hc, Option.map_some, parse_bytes h]
  simp only [hi, ↓reduceIte, Array.getElem?_eq_getElem hb', Option.getD_some]

/-- Past `p_filesz`, a load's bytes are zero. -/
theorem parse_byte_zero {bytes : ByteArray} {img : Image} (h : parse bytes = some img)
    {p : Phdr} (hp : p ∈ img.loads) {a : Nat} (lo : p.vaddr + p.filesz ≤ a)
    (hi : a < p.vaddr + p.memsz) : img.byte a = some 0 := by
  have hc : p.contains a = true := by
    simp only [Phdr.contains, decide_eq_true_eq]; omega
  unfold Image.byte
  rw [parse_segmentAt h hp hc, Option.map_some]
  have : ¬ a < p.vaddr + p.filesz := by omega
  simp only [this, ↓reduceIte]

/-- Permissions at an address are the containing load's flags. -/
theorem parse_perm {bytes : ByteArray} {img : Image} (h : parse bytes = some img)
    {p : Phdr} (hp : p ∈ img.loads) {a : Nat} (ha : p.contains a = true) :
    img.readable a = p.readable ∧ img.writable a = p.writable ∧ img.executable a = p.executable := by
  simp [Image.readable, Image.writable, Image.executable, parse_segmentAt h hp ha]

/-- An address no load contains has no byte. -/
theorem byte_none {img : Image} {a : Nat} (h : ∀ p ∈ img.loads, p.contains a = false) :
    img.byte a = none := by
  have : img.segmentAt a = none := by
    simp only [Image.segmentAt, List.find?_eq_none]
    intro p hp; simp [h p hp]
  simp [Image.byte, this]

end NoCompiler.Deployment.Image
