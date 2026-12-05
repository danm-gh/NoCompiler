import NoCompiler.Step

/-! A conservative ELF64 program-header loader. Execution uses the LOAD map,
not section names, symbols, or the Rust parser's relocation machinery. -/
namespace NoCompiler.Deployment

structure PageRules where
  size : Nat
  userLimit : Nat

def linux4K : PageRules := ⟨4096, 2^47⟩

def readBytesLE (bytes : ByteArray) (offset : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => (bytes.data[offset]?.getD 0).toNat + 256 * readBytesLE bytes (offset + 1) n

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

private def Segment.supported (seg : Segment) (page : PageRules) (bytes : ByteArray) : Bool :=
  decide (0 < seg.memorySize ∧ seg.fileSize ≤ seg.memorySize ∧
    seg.fileOffset + seg.fileSize ≤ bytes.size ∧ seg.pageEnd page ≤ page.userLimit ∧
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

private def programHeaders (bytes : ByteArray) (page : PageRules) (offset : Nat) : Nat → Option (List Segment)
  | 0 => some []
  | left+1 => do
    let tail ← programHeaders bytes page (offset+56) left
    let field := fun i n => readBytesLE bytes (offset+i) n
    match field 0 4 with
    | 0 | 6 => some tail -- PT_NULL, PT_PHDR do not map pages
    | 4 => if field 8 8 + field 32 8 ≤ bytes.size then some tail else none -- PT_NOTE
    | 1 =>
      let s : Segment := ⟨field 16 8, field 8 8, field 32 8, field 40 8, field 4 4⟩
      let align := field 48 8
      let validAlign := align ≤ 1 ||
        (align &&& (align-1) == 0 && s.address % align == s.fileOffset % align)
      if s.supported page bytes && validAlign then some (s :: tail) else none
    -- The kernel does not source initial mappings from these metadata headers.
    -- Their bytes are still visible in the mapped program headers to libc.
    | 7 | 0x6474e550 | 0x6474e552 =>
      if field 8 8 + field 32 8 ≤ bytes.size ∧ field 32 8 ≤ field 40 8
      then some tail else none
    | 0x6474e551 => if field 4 4 == 6 then some tail else none -- PT_GNU_STACK (RW)
    | _ => none

/-- A PT_PHDR declaration, if present, must describe the header table
already located in the file-backed LOAD mapping. It cannot choose its address. -/
private def phdrDeclarationOk (bytes : ByteArray) (offset count address : Nat) : Bool :=
  let headers := (List.range count).filter (fun i => readBytesLE bytes (offset + i*56) 4 == 6)
  match headers with
  | [] => true
  | [i] =>
    let field := fun n => readBytesLE bytes (offset + i*56 + n) 8
    field 8 == offset && field 16 == address && field 32 == count*56 && field 40 == count*56
  | _ => false

/-- Static little-endian ET_EXEC with sorted, nonoverlapping LOAD payloads. The
caller identifies the machine, using the ELF machine number. -/
def parseElfWith (page : PageRules) (machine : Nat) (bytes : ByteArray) : Option Elf := do
  let field := readBytesLE bytes
  let offset := field 32 8
  let count := field 56 2
  let entry := field 24 8
  if !(decide ((page.size = 4096 ∨ page.size = 16384 ∨ page.size = 65536) ∧ page.userLimit < 2^64 ∧ 64 ≤ bytes.size ∧ 0 < count ∧ 64 ≤ offset ∧ count*56 ≤ min page.size 65536 ∧ offset + count*56 ≤ bytes.size) &&
      field 0 4 == 0x464c457f && field 4 2 == 0x0102 && field 6 1 == 1 &&
      field 16 2 == 2 && field 18 2 == machine && field 20 4 == 1 &&
      field 52 2 == 64 && field 54 2 == 56) then none
  else
    let segments ← programHeaders bytes page offset count
    let entryMapped := segments.reverse.find? (fun s => s.pagesContain page entry)
    if entry % 4 == 0 && sortedLoads page segments &&
        entryMapped.any (fun s => s.executable && s.fileContainsRange entry 4) then
      match segments.filter (fun s =>
          decide (s.fileOffset ≤ offset ∧ offset < s.fileOffset+s.fileSize)) with
      | [s] =>
        let phdr := s.address + offset - s.fileOffset
        if phdr = 0 || !(decide (offset+count*56 ≤ s.fileOffset+s.fileSize)) ||
            !phdrDeclarationOk bytes offset count phdr then none else
          some ⟨bytes,page,machine,BitVec.ofNat 64 entry,BitVec.ofNat 64 phdr,
            BitVec.ofNat 64 count,segments⟩
      | _ => none
    else none

/-- Relates an image to its raw bytes and the selected machine. Public
deployment adapters require this evidence before using a parsed image. -/
def Elf.ParsedFor (elf : Elf) (page : PageRules) (machine : Nat) : Prop :=
  parseElfWith page machine elf.bytes = some elf

def parseElf := parseElfWith linux4K

end NoCompiler.Deployment
