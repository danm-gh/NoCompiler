import NoCompiler.ISA.RV64.Step

/-! A conservative ELF64 program-header loader. Execution uses the LOAD map,
not section names, symbols, or the Rust parser's relocation machinery. -/
namespace NoCompiler.Deployment

structure PageRules where
  size : Nat
  userLimit : Nat

def linux4K : PageRules := ⟨4096, 2^47⟩

/-- Little-endian range reads through a byte accessor, for example a file tree. -/
def readBytesLEFrom (get : Nat → Option UInt8) (offset : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => ((get offset).getD 0).toNat + 256 * readBytesLEFrom get (offset+1) n

def readBytesLE (bytes : ByteArray) : Nat → Nat → Nat :=
  readBytesLEFrom (fun i => bytes.data[i]?)

theorem readBytesLE_eq_of_get {bytes : ByteArray} {get : Nat → Option UInt8} {off count : Nat}
    (agree : ∀ i, off ≤ i → i < off+count → bytes.data[i]? = get i) :
    readBytesLE bytes off count = readBytesLEFrom get off count := by
  unfold readBytesLE
  induction count generalizing off with
  | zero => rfl
  | succ count ih =>
    simp only [readBytesLEFrom, agree off (Nat.le_refl _) (by omega),
      ih (off := off + 1) (fun i lo hi => agree i (by omega) (by omega))]

theorem readBytesLE_congr {a b : ByteArray} {off count : Nat}
    (agree : ∀ i, off ≤ i → i < off+count → a.data[i]? = b.data[i]?) :
    readBytesLE a off count = readBytesLE b off count :=
  readBytesLE_eq_of_get agree

structure Segment where
  address : Nat
  fileOffset : Nat
  fileSize : Nat
  memorySize : Nat
  flags : Nat
  deriving Repr

def Segment.endAddress (seg : Segment) : Nat := seg.address + seg.memorySize

def Segment.pageStart (seg : Segment) (page : PageRules) : Nat :=
  seg.address - seg.address % page.size

def Segment.pageEnd (seg : Segment) (page : PageRules) : Nat :=
  seg.endAddress + (page.size - seg.endAddress % page.size) % page.size

def Segment.readable (seg : Segment) : Bool := seg.flags.testBit 2
def Segment.writable (seg : Segment) : Bool := seg.flags.testBit 1
def Segment.executable (seg : Segment) : Bool := seg.flags.testBit 0

def Segment.memoryContains (seg : Segment) (addr : Nat) : Bool :=
  decide (seg.address ≤ addr ∧ addr < seg.endAddress)

def Segment.pagesContain (seg : Segment) (page : PageRules) (addr : Nat) : Bool :=
  decide (seg.pageStart page ≤ addr ∧ addr < seg.pageEnd page)

def Segment.fileContainsRange (seg : Segment) (addr len : Nat) : Bool :=
  decide (seg.address ≤ addr ∧ addr + len ≤ seg.address + seg.fileSize)

private def Segment.supported (seg : Segment) (page : PageRules) (fileSize : Nat) : Bool :=
  decide (0 < seg.memorySize ∧ seg.fileSize ≤ seg.memorySize ∧
    seg.fileOffset + seg.fileSize ≤ fileSize ∧ seg.pageEnd page ≤ page.userLimit ∧
    page.size ≤ seg.address ∧ seg.address % page.size = seg.fileOffset % page.size ∧ seg.flags < 8) &&
    seg.readable && (seg.fileSize == seg.memorySize || seg.writable) && !(seg.writable && seg.executable)

/-- Permit disjoint LOAD payloads sharing one boundary page when both are
ordinary file mappings of that same page. Later mappings set its permissions
(Linux v6.12 binfmt_elf uses MAP_FIXED after the first PT_LOAD). -/
private def sortedLoads (page : PageRules) (segments : List Segment) : Bool :=
  match segments with
  | [] | [_] => true
  | a :: b :: rest =>
    (decide (a.pageEnd page ≤ b.pageStart page) ||
      (decide (a.endAddress ≤ b.address) &&
        a.fileSize == a.memorySize && b.fileSize == b.memorySize &&
        a.address + b.fileOffset == b.address + a.fileOffset)) &&
    sortedLoads page (b :: rest)

structure Elf where
  bytes : ByteArray
  page : PageRules
  machine : Nat
  entry : Word
  phdr : Word
  phnum : Word
  segments : List Segment

/-- Linux applies later PT_LOAD page mappings after earlier ones. -/
def Elf.segmentAt (elf : Elf) (addr : Word) : Option Segment :=
  elf.segments.reverse.find? (fun s => s.pagesContain elf.page addr.toNat)

def Elf.readable (elf : Elf) (addr : Word) : Bool :=
  (elf.segmentAt addr).any Segment.readable

def Elf.writable (elf : Elf) (addr : Word) : Bool :=
  (elf.segmentAt addr).any Segment.writable

def Elf.executable (elf : Elf) (addr : Word) : Bool :=
  (elf.segmentAt addr).any Segment.executable

/-- Bytes of supported LOAD mappings. A file mapping
includes its leading page bytes and, without BSS, its trailing file page.
A writable file mapping with BSS has its final page zeroed from p_filesz.
For p_filesz = 0, Linux v6.12 elf_load instead maps anonymous pages
starting at ELF_PAGESTART(addr), including the bytes before p_vaddr. -/
def Elf.byte (elf : Elf) (addr : Word) : Option Byte :=
  match elf.segmentAt addr with
  | none => none
  | some s =>
    let lead := s.address % elf.page.size
    let offset := s.fileOffset - lead + (addr.toNat - s.pageStart elf.page)
    if s.fileSize != 0 && (s.fileSize == s.memorySize || offset < s.fileOffset + s.fileSize)
    then some (BitVec.ofNat 8 (elf.bytes.data[offset]?.getD 0).toNat)
    else some 0

private def programHeader (field : Nat → Nat → Nat) (page : PageRules)
    (fileSize : Nat) (tail : List Segment) : Option (List Segment) :=
  match field 0 4 with
  | 0 | 6 => some tail -- PT_NULL, PT_PHDR do not map pages
  | 4 => if field 8 8 + field 32 8 ≤ fileSize then some tail else none -- PT_NOTE
  | 1 =>
    let s : Segment := ⟨field 16 8, field 8 8, field 32 8, field 40 8, field 4 4⟩
    let align := field 48 8
    let validAlign := align ≤ 1 ||
      (align &&& (align-1) == 0 && s.address % align == s.fileOffset % align)
    if s.supported page fileSize && validAlign then some (s :: tail) else none
  -- These metadata headers do not supply initial mappings.
  | 7 | 0x6474e550 | 0x6474e552 =>
    if field 8 8 + field 32 8 ≤ fileSize ∧ field 32 8 ≤ field 40 8
    then some tail else none
  | 0x6474e551 => if field 4 4 == 6 then some tail else none -- PT_GNU_STACK (RW)
  | _ => none

private def programHeaders (read : Nat → Nat → Nat) (page : PageRules) (fileSize offset : Nat) :
    Nat → Option (List Segment)
  | 0 => some []
  | left+1 => do
    let tail ← programHeaders read page fileSize (offset+56) left
    programHeader (fun i n => if i+n ≤ 56 then read (offset+i) n else 0) page fileSize tail

/-- A PT_PHDR declaration, if present, must describe the header table
already located in the file-backed LOAD mapping. It cannot choose its address. -/
private def phdrDeclarationOk (read : Nat → Nat → Nat) (offset count address : Nat) : Bool :=
  let headers := (List.range count).filter (fun i => read (offset + i*56) 4 == 6)
  match headers with
  | [] => true
  | [i] =>
    let field := fun n => read (offset + i*56 + n) 8
    field 8 == offset && field 16 == address && field 32 == count*56 && field 40 == count*56
  | _ => false

/-- Parsed metadata independent of the representation of the file payload. -/
structure ElfHeaders where
  entry : Word
  phdr : Word
  phnum : Word
  segments : List Segment

def ElfHeaders.toElf (headers : ElfHeaders) (bytes : ByteArray) (page : PageRules)
    (machine : Nat) : Elf :=
  ⟨bytes, page, machine, headers.entry, headers.phdr, headers.phnum, headers.segments⟩

/-- Parse a static little-endian ET_EXEC from a numerical file size and a reader.
Only ranges in the ELF header and the program-header table are read. -/
def parseElfHeaders (page : PageRules) (machine fileSize : Nat)
    (field : Nat → Nat → Nat) : Option ElfHeaders := do
  let offset := field 32 8
  let count := field 56 2
  let entry := field 24 8
  if !(decide ((page.size = 4096 ∨ page.size = 16384 ∨ page.size = 65536) ∧ page.userLimit < 2^64 ∧ 64 ≤ fileSize ∧ 0 < count ∧ 64 ≤ offset ∧ count*56 ≤ min page.size 65536 ∧ offset + count*56 ≤ fileSize) &&
      field 0 4 == 0x464c457f && field 4 2 == 0x0102 && field 6 1 == 1 &&
      field 16 2 == 2 && field 18 2 == machine && field 20 4 == 1 &&
      field 52 2 == 64 && field 54 2 == 56) then none
  else
    let segments ← programHeaders field page fileSize offset count
    let entryMapped := segments.reverse.find? (fun s => s.pagesContain page entry)
    if entry % 4 == 0 && sortedLoads page segments &&
        entryMapped.any (fun s => s.executable && s.fileContainsRange entry 4) then
      match segments.filter (fun s =>
          decide (s.fileOffset ≤ offset ∧ offset < s.fileOffset+s.fileSize)) with
      | [s] =>
        let phdr := s.address + offset - s.fileOffset
        if phdr = 0 || !(decide (offset+count*56 ≤ s.fileOffset+s.fileSize)) ||
            !phdrDeclarationOk field offset count phdr then none else
          some ⟨BitVec.ofNat 64 entry,BitVec.ofNat 64 phdr,
            BitVec.ofNat 64 count,segments⟩
      | _ => none
    else none

/-- Parse an ELF and retain its original bytes for the loader. -/
def parseElfWith (page : PageRules) (machine : Nat) (bytes : ByteArray) : Option Elf :=
  (parseElfHeaders page machine bytes.size (readBytesLE bytes)).map (·.toElf bytes page machine)

/-- A successful parse retains the supplied page rules, without reducing its file. -/
theorem parseElfWith_page {page : PageRules} {machine : Nat} {bytes : ByteArray} {elf : Elf}
    (parsed : parseElfWith page machine bytes = some elf) : elf.page = page := by
  unfold parseElfWith at parsed
  cases h : parseElfHeaders page machine bytes.size (readBytesLE bytes) <;>
    simp only [h, Option.map_none, Option.map_some, Option.some.injEq] at parsed
  · cases parsed
  · exact (congrArg Elf.page parsed).symm

/-- Relates an image to its raw bytes and the selected machine. Public
deployment adapters require this evidence before using a parsed image. -/
def Elf.ParsedFor (elf : Elf) (page : PageRules) (machine : Nat) : Prop :=
  parseElfWith page machine elf.bytes = some elf

private theorem programHeaders_congr (f g : Nat → Nat → Nat) (page : PageRules)
    (size off count : Nat)
    (h : ∀ i n, off ≤ i → i+n ≤ off+count*56 → f i n = g i n) :
    programHeaders f page size off count = programHeaders g page size off count := by
  induction count generalizing off with
  | zero => rfl
  | succ count ih =>
    have rows := ih (off+56) (fun i n lo hi => h i n (by omega) (by omega))
    have row : (fun i n => if i+n ≤ 56 then f (off+i) n else 0) =
        (fun i n => if i+n ≤ 56 then g (off+i) n else 0) := by
      funext i n
      split
      · apply h <;> omega
      · rfl
    simp only [programHeaders, rows, row]

private theorem phdrDeclarationOk_congr (f g : Nat → Nat → Nat) (off count addr : Nat)
    (h : ∀ i n, off ≤ i → i+n ≤ off+count*56 → f i n = g i n) :
    phdrDeclarationOk f off count addr = phdrDeclarationOk g off count addr := by
  have tag : ∀ i, i ∈ List.range count → f (off+i*56) 4 = g (off+i*56) 4 := by
    intro i hi
    have := List.mem_range.mp hi
    apply h <;> omega
  have tags : (List.range count).filter (fun i => f (off+i*56) 4 == 6) =
      (List.range count).filter (fun i => g (off+i*56) 4 == 6) :=
    List.filter_congr fun i hi => congrArg (· == 6) (tag i hi)
  simp only [phdrDeclarationOk]
  rw [← tags]
  split
  · rfl
  · next i hi =>
    have lt : i < count := by
      have member : i ∈ (List.range count).filter (fun j => f (off+j*56) 4 == 6) := by
        rw [hi]; simp
      exact List.mem_range.mp (List.mem_filter.mp member).1
    have field (n : Nat) (hn : n+8 ≤ 56) : f (off+i*56+n) 8 = g (off+i*56+n) 8 :=
      h _ _ (by omega) (by omega)
    rw [field 8 (by decide), field 16 (by decide), field 32 (by decide), field 40 (by decide)]
  · rfl

/-- The parser observes only the ELF header and bytes through the program-header end. -/
theorem parseElfHeaders_congr {page : PageRules} {machine size : Nat} {f g : Nat → Nat → Nat}
    (agree : ∀ i n, i+n ≤ max 64 (g 32 8 + g 56 2 * 56) → f i n = g i n) :
    parseElfHeaders page machine size f = parseElfHeaders page machine size g := by
  have fixed (i n : Nat) (h : i+n ≤ 64) : f i n = g i n :=
    agree i n (Nat.le_trans h (Nat.le_max_left ..))
  have table : ∀ i n, g 32 8 ≤ i → i+n ≤ g 32 8 + g 56 2 * 56 → f i n = g i n :=
    fun i n _ h => agree i n (Nat.le_trans h (Nat.le_max_right ..))
  unfold parseElfHeaders
  simp only [fixed 32 8 (by decide), fixed 56 2 (by decide), fixed 24 8 (by decide),
    fixed 0 4 (by decide), fixed 4 2 (by decide), fixed 6 1 (by decide),
    fixed 16 2 (by decide), fixed 18 2 (by decide), fixed 20 4 (by decide),
    fixed 52 2 (by decide), fixed 54 2 (by decide),
    programHeaders_congr f g page size _ _ table, phdrDeclarationOk_congr f g _ _ _ table]

/-- Equal sizes and an equal header prefix give the same parse, with the original payload retained. -/
theorem parseElfWith_congr {page : PageRules} {machine : Nat} {a b : ByteArray}
    (size : a.size = b.size)
    (agree : ∀ i, i < max 64 (readBytesLE b 32 8 + readBytesLE b 56 2 * 56) →
      a.data[i]? = b.data[i]?) :
    parseElfWith page machine a =
      (parseElfWith page machine b).map (fun elf => { elf with bytes := a }) := by
  have fields (i n : Nat) (hi : i+n ≤ max 64 (readBytesLE b 32 8 + readBytesLE b 56 2 * 56)) :
      readBytesLE a i n = readBytesLE b i n :=
    readBytesLE_congr fun j _ hj => agree j (by omega)
  simp only [parseElfWith, size, parseElfHeaders_congr fields, Option.map_map]
  rfl

/-- Attach a large file to metadata checked from its numerical size and a small reader. -/
theorem ElfHeaders.parsedFor {bytes : ByteArray} {page : PageRules} {machine size : Nat}
    {read : Nat → Nat → Nat} {headers : ElfHeaders}
    (hsize : bytes.size = size)
    (agree : ∀ i n, i+n ≤ max 64 (read 32 8 + read 56 2 * 56) →
      readBytesLE bytes i n = read i n)
    (parsed : parseElfHeaders page machine size read = some headers) :
    (headers.toElf bytes page machine).ParsedFor page machine := by
  change parseElfWith page machine bytes = _
  rw [parseElfWith, hsize, parseElfHeaders_congr agree, parsed]
  rfl

def parseElf := parseElfWith linux4K

end NoCompiler.Deployment
