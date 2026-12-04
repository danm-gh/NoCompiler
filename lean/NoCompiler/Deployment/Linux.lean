import NoCompiler.Deployment.Binding
import NoCompiler.Deployment.Target
import NoCompiler.Mem

/-!
RV64 static Linux process handoff. The argument/environment vector and
string-address algorithms adapt NoCompiler's historical LPS StackLayout
(port of theorem-labs/rocq-linux-process-semantics, MIT, copyright 2026
Theorem Labs, PBC). Variable policy and address choices are explicit.
-/
namespace NoCompiler.Deployment.Linux

/-- Input to one Linux process after execve normalization. Random bytes are
    supplied per process independently of their stack address. -/
structure Input where
  argv : List (List Byte)
  envp : List (List Byte)
  randomBytes : BitVec 128

/-- Compare invocations with the same argument and environment bytes. A
    comparison coupled on randomness can additionally require equality of
    `randomBytes`. -/
def Input.SameInvocation (left right : Input) : Prop :=
  left.argv = right.argv ∧ left.envp = right.envp

/-- Resources guaranteed by the selected deployment, independent of input bytes. -/
structure Policy where
  stackHeadroom : Nat

/-- Native Linux execve replaces an empty argument vector with one empty
argument. Keep the original environment and randomness. -/
def Input.ofExecve (argv envp : List (List Byte)) (randomBytes : BitVec 128) : Input :=
  ⟨if argv.isEmpty then [[]] else argv, envp, randomBytes⟩

/-- A mapping installed by the platform outside the main ELF and stack.
Contents are part of the handoff choice, subject to the platform's
correspondence proof. A mapping with no permissions can represent a guard. -/
structure Mapping where
  base : Nat
  size : Nat
  readable : Bool
  writable : Bool
  executable : Bool
  bytes : Nat → Byte

def Mapping.endAddress (m : Mapping) : Nat := m.base + m.size

def Mapping.contains (m : Mapping) (a : Word) : Bool :=
  decide (m.base ≤ a.toNat ∧ a.toNat < m.endAddress)

structure Layout where
  stackLo : Nat
  stackHi : Nat
  sp : Word
  strings : Word
  random : Word
  auxiliary : List (Word × Word)
  slack : Word → Byte
  mappings : List Mapping

def Layout.mappingAt (layout : Layout) (a : Word) : Option Mapping :=
  layout.mappings.find? (fun m => m.contains a)

private def orderedMappings : List Mapping → Bool
  | [] | [_] => true
  | a :: b :: rest => decide (a.endAddress ≤ b.base) && orderedMappings (b :: rest)

/-- Validate the finite map independently of any claimed provenance for its bytes. -/
def mappingsOk (elf : Elf) (layout : Layout) : Bool :=
  orderedMappings layout.mappings &&
  layout.mappings.all fun m =>
    decide (0 < m.size ∧ m.base % elf.page.size = 0 ∧ m.size % elf.page.size = 0 ∧
      m.endAddress ≤ elf.page.userLimit ∧
      (m.endAddress ≤ layout.stackLo ∨ layout.stackHi ≤ m.base)) &&
    !(m.writable && m.executable) &&
    elf.segments.all fun seg =>
      decide (m.endAddress ≤ seg.pageStart elf.page ∨ seg.pageEnd elf.page ≤ m.base)

/-- If the target exposes an ELF vDSO through AT_SYSINFO_EHDR, bind the tag
to the base and ELF magic of an installed readable/executable mapping. -/
def vdsoOk (layout : Layout) : Bool :=
  layout.auxiliary.all fun (tag, address) =>
    tag != 33 || match layout.mappingAt address with
    | none => false
    | some m =>
      decide (m.base = address.toNat ∧ 4 ≤ m.size) &&
      m.readable && m.executable && !m.writable &&
      (List.range 4).all fun i => m.bytes i == ([0x7f, 69, 76, 70] : List Byte)[i]?.getD 0

def Layout.backing (layout : Layout) (a : Word) : Byte :=
  match layout.mappingAt a with
  | some m => m.bytes (a.toNat - m.base)
  | none => layout.slack a

def stringAddresses (base : Word) : List (List Byte) → List Word × Word
  | [] => ([],base)
  | s::rest =>
    let (ptrs, finish) := stringAddresses (base + BitVec.ofNat 64 (s.length + 1)) rest
    (base::ptrs,finish)

def flattenStrings (strings : List (List Byte)) : List Byte :=
  strings.flatMap fun s => s ++ [0]

def wordBytes (word : Word) : List Byte :=
  (List.range 8).map fun i => BitVec.ofNat 8 (word.toNat / 256^i)

def requiredAux (elf : Elf) (layout : Layout) : List (Word × Word) :=
  [(3, elf.phdr), (4,56), (5,elf.phnum), (6, BitVec.ofNat 64 elf.page.size),
   (7,0), (9,elf.entry), (25,layout.random)]

/-- The order is a target choice, subject to the required tag bindings. -/
def auxEntries (layout : Layout) : List (Word × Word) :=
  layout.auxiliary ++ [(0,0)]

/-- The words above argc, in the order read by the ABI. -/
def vectors (input : Input) (layout : Layout) : List Byte :=
  let (argv, envStart) := stringAddresses layout.strings input.argv
  let (envp, _) := stringAddresses envStart input.envp
  argv.flatMap wordBytes ++ wordBytes 0 ++ envp.flatMap wordBytes ++ wordBytes 0 ++
    (auxEntries layout).flatMap fun p => wordBytes p.1 ++ wordBytes p.2

def stackContains (layout : Layout) (a : Word) : Bool :=
  decide (layout.stackLo ≤ a.toNat ∧ a.toNat < layout.stackHi)

def randomPayload (input : Input) : List Byte :=
  (List.range 16).map fun i => BitVec.ofNat 8 (input.randomBytes.toNat / 256^i)

def stackMemory (input : Input) (layout : Layout) : Word → Byte :=
  let strings := flattenStrings (input.argv ++ input.envp)
  let backing := writeBytes (writeBytes layout.slack layout.strings strings) layout.random (randomPayload input)
  writeLE (writeBytes backing (layout.sp+8) (vectors input layout))
    layout.sp (BitVec.ofNat 64 input.argv.length).toNat 8

def initialBacking (input : Input) (layout : Layout) (a : Word) : Byte :=
  if stackContains layout a then stackMemory input layout a else layout.backing a

def memory (elf : Elf) (input : Input) (layout : Layout) : Word → Byte :=
  elf.overlay (initialBacking input layout)

/-- Byte-level obligations on a projected loader handoff. Off-image bytes
    distinguish the initial stack from the rest of the environment. -/
structure LoadedBytes (elf : Elf) (input : Input) (layout : Layout) (read : Word → Byte) : Prop where
  image : ∀ a b, elf.byte a = some b → read a = b
  stack : ∀ a, elf.byte a = none → stackContains layout a = true →
    read a = stackMemory input layout a
  ambient : ∀ a, elf.byte a = none → stackContains layout a = false → read a = layout.backing a

theorem LoadedBytes.eq_memory {elf : Elf} {input : Input} {layout : Layout} {read : Word → Byte}
    (h : LoadedBytes elf input layout read) : read = memory elf input layout := by
  funext a
  unfold memory Elf.overlay initialBacking
  cases hb : elf.byte a with
  | some b => simpa [hb] using h.image a b hb
  | none =>
    cases hs : stackContains layout a with
    | true => simpa [hb, hs] using h.stack a hb hs
    | false => simpa [hb, hs] using h.ambient a hb hs

structure Legal (policy : Policy) (elf : Elf) (input : Input) (layout : Layout) : Prop where
  phdr : elf.phdr ≠ 0
  spAligned : aligned layout.sp 16
  lowPage : layout.stackLo % elf.page.size = 0
  highPage : layout.stackHi % elf.page.size = 0
  stackFits : layout.stackHi < 2^64
  userAddress : layout.stackHi ≤ elf.page.userLimit
  stackReserve : layout.stackLo + policy.stackHeadroom ≤ layout.sp.toNat
  stringsAfterVectors : layout.sp.toNat + 8 + (vectors input layout).length ≤ layout.strings.toNat
  stringsFit : layout.strings.toNat + (flattenStrings (input.argv ++ input.envp)).length ≤ layout.stackHi
  randomMapped : layout.stackLo ≤ layout.random.toNat
  randomFits : layout.random.toNat+16 ≤ layout.stackHi
  randomAfterVectors : layout.sp.toNat + 8 + (vectors input layout).length ≤ layout.random.toNat
  randomBeforeStrings : layout.random.toNat + 16 ≤ layout.strings.toNat
  disjoint : ∀ seg ∈ elf.segments, seg.pageEnd elf.page ≤ layout.stackLo ∨ layout.stackHi ≤ seg.pageStart elf.page
  extraMappings : mappingsOk elf layout = true
  vdso : vdsoOk layout = true
  argvNonempty : input.argv ≠ []
  stringsWellFormed : ∀ s ∈ input.argv ++ input.envp, 0 ∉ s
  uniqueAux : (layout.auxiliary.map Prod.fst).Nodup
  nonterminalAux : (0 : Word) ∉ layout.auxiliary.map Prod.fst
  hasRequiredAux : ∀ pair ∈ requiredAux elf layout, pair ∈ layout.auxiliary

/-- Legality depends on the location and fixed length of AT_RANDOM. The
    contents of the 16 bytes are unrestricted. -/
theorem Legal.withRandomBytes {policy : Policy} {elf : Elf} {input : Input} {layout : Layout}
    (h : Legal policy elf input layout) (bytes : BitVec 128) :
    Legal policy elf { input with randomBytes := bytes } layout := by
  cases h
  constructor <;> assumption

/-- Reducing the required budget preserves all previously legal layouts. -/
theorem Legal.weakenStackPolicy {policy smaller : Policy} {elf : Elf}
    {input : Input} {layout : Layout} (h : Legal policy elf input layout)
    (budget : smaller.stackHeadroom ≤ policy.stackHeadroom) :
    Legal smaller elf input layout :=
  { h with stackReserve := Nat.le_trans (Nat.add_le_add_left budget _) h.stackReserve }

/-- All constructed objects fit on one stack without overlap. The first
interval includes argc, both pointer vectors and the full auxiliary table. -/
theorem stackObjectsDisjoint {policy : Policy} {elf : Elf} {input : Input} {layout : Layout}
    (h : Legal policy elf input layout) :
    layout.stackLo ≤ layout.sp.toNat ∧
    layout.sp.toNat + 8 + (vectors input layout).length ≤ layout.random.toNat ∧
    layout.random.toNat + 16 ≤ layout.strings.toNat ∧
    layout.strings.toNat + (flattenStrings (input.argv ++ input.envp)).length ≤ layout.stackHi :=
  ⟨Nat.le_trans (Nat.le_add_right _ _) h.stackReserve,
    h.randomAfterVectors, h.randomBeforeStrings, h.stringsFit⟩

def pageRead (elf : Elf) (layout : Layout) (a : Word) : Bool :=
  elf.readable a || stackContains layout a || ((layout.mappingAt a).map Mapping.readable).getD false

def pageExec (elf : Elf) (layout : Layout) (a : Word) : Bool :=
  elf.executable a || ((layout.mappingAt a).map Mapping.executable).getD false

def pageWrite (elf : Elf) (layout : Layout) (a : Word) : Bool :=
  (elf.writable a || stackContains layout a ||
    ((layout.mappingAt a).map Mapping.writable).getD false) && !pageExec elf layout a

theorem argcRange {policy : Policy} {elf : Elf} {input : Input} {layout : Layout} (legal : Legal policy elf input layout) :
    layout.sp.toNat+8 ≤ layout.stackHi := by
  have h := legal.stringsAfterVectors
  have h' := legal.stringsFit
  omega

private theorem argcOnStack {policy : Policy} {elf : Elf} {input : Input} {layout : Layout} (legal : Legal policy elf input layout)
    {a : Word} (inside : (Region.mk layout.sp 8).mem a) : stackContains layout a = true := by
  have add : layout.sp + (a - layout.sp) = a := by
    rw [BitVec.add_comm, BitVec.sub_add_cancel]
  have off : (a-layout.sp).toNat < 8 := inside
  have upper := argcRange legal
  have fit := legal.stackFits
  have addr : a.toNat = layout.sp.toNat + (a-layout.sp).toNat :=
    (congrArg BitVec.toNat add).symm.trans (BitVec.toNat_add_of_lt (by omega))
  have lower := legal.stackReserve
  exact decide_eq_true (by omega)

/-- The static execution proof can grant access to the main image and
stack. Extra mappings record the initial address space, but a handoff
snapshot alone does not justify treating their bytes as stable during
execution. Object provenance is supplied by the verifier or caller. -/
def GrantFits (elf : Elf) (layout : Layout) (P : Perm) : Prop :=
  (∀ x, P.readable x → (elf.readable x || stackContains layout x) = true) ∧
  (∀ x, P.writable x →
    ((elf.writable x || stackContains layout x) && !pageExec elf layout x) = true)

theorem GrantFits.pageReadable {elf : Elf} {layout : Layout} {P : Perm}
    (h : GrantFits elf layout P) {x : Word} (rd : P.readable x) :
    pageRead elf layout x = true := by
  simp [pageRead, h.1 x rd]

theorem GrantFits.pageWritable {elf : Elf} {layout : Layout} {P : Perm}
    (h : GrantFits elf layout P) {x : Word} (wr : P.writable x) :
    pageWrite elf layout x = true := by
  have access := h.2 x wr
  simp only [Bool.and_eq_true] at access
  simp [pageWrite, access.1, access.2]

private theorem stackNotExecutable {policy : Policy} {elf : Elf} {input : Input} {layout : Layout}
    (legal : Legal policy elf input layout) {a : Word}
    (lo : layout.stackLo ≤ a.toNat) (hi : a.toNat < layout.stackHi) :
    pageExec elf layout a = false := by
  have noElf : elf.executable a = false := by
    cases h : elf.executable a with
    | false => rfl
    | true =>
      simp only [Elf.executable, List.any_eq_true, Bool.and_eq_true] at h
      obtain ⟨seg, member, _, mapped⟩ := h
      have disjoint := legal.disjoint seg member
      have inside := of_decide_eq_true mapped
      change seg.pageStart elf.page ≤ a.toNat ∧ a.toNat < seg.pageEnd elf.page at inside
      omega
  have noExtra : layout.mappingAt a = none := by
    apply List.find?_eq_none.mpr
    intro m member occupies
    have ok := legal.extraMappings
    simp only [mappingsOk, Bool.and_eq_true] at ok
    have checked := List.all_eq_true.mp ok.2 m member
    simp only [Bool.and_eq_true] at checked
    have disjoint := (of_decide_eq_true checked.1.1).2.2.2.2
    have inside := of_decide_eq_true occupies
    change m.base ≤ a.toNat ∧ a.toNat < m.endAddress at inside
    omega
  simp [pageExec, noElf, noExtra]

/-- A non-wrapping subregion of the mapped initial stack is readable and
writable. The caller still establishes the grant's intended object scope. -/
theorem stackGrantFits {policy : Policy} {elf : Elf} {input : Input} {layout : Layout}
    (legal : Legal policy elf input layout) (base : Word) (size : Nat)
    (lower : layout.stackLo ≤ base.toNat) (upper : base.toNat + size ≤ layout.stackHi) :
    GrantFits elf layout ⟨[], [⟨base,size⟩]⟩ := by
  have bounds {x : Word} (h : (Region.mk base size).mem x) :
      layout.stackLo ≤ x.toNat ∧ x.toNat < layout.stackHi := by
    have offset : (x-base).toNat < size := h
    have sum : base + (x-base) = x := by rw [BitVec.add_comm, BitVec.sub_add_cancel]
    have fit := legal.stackFits
    have val := (congrArg BitVec.toNat sum).symm.trans
      (BitVec.toNat_add_of_lt (by omega : base.toNat + (x-base).toNat < 2^64))
    omega
  constructor
  · rintro x ⟨r, member, inside⟩
    change r ∈ ([⟨base,size⟩] : List Region) at member
    have eq := List.mem_singleton.mp member
    subst r
    have h : stackContains layout x = true := decide_eq_true (bounds inside)
    simp [h]
  · rintro x ⟨r, member, inside⟩
    change r ∈ ([⟨base,size⟩] : List Region) at member
    have eq := List.mem_singleton.mp member
    subst r
    have b := bounds inside
    have h : stackContains layout x = true := decide_eq_true b
    simp [h,stackNotExecutable legal b.1 b.2]

/-- Discharge a frame permission from a deployment's guaranteed stack
headroom, without fixing the initial stack pointer. -/
theorem stackFrameGrantFits {policy : Policy} {elf : Elf} {input : Input} {layout : Layout}
    (legal : Legal policy elf input layout) (below above : Nat)
    (before : layout.stackLo + below ≤ layout.sp.toNat)
    (after : layout.sp.toNat + above ≤ layout.stackHi) :
    GrantFits elf layout ⟨[], [⟨layout.sp - BitVec.ofNat 64 below, below + above⟩]⟩ := by
  have le : (BitVec.ofNat 64 below).toNat ≤ layout.sp.toNat := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show below < 2^64 by
      have h := layout.sp.isLt
      omega)]
    omega
  have addr : (layout.sp - BitVec.ofNat 64 below).toNat = layout.sp.toNat - below := by
    rw [BitVec.toNat_sub_of_le le, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show below < 2^64 by
      have h := layout.sp.isLt
      omega)]
  apply stackGrantFits legal
  · rw [addr]
    omega
  · rw [addr]
    omega

/-- A frame within the deployment's stated budget fits below every legal SP. -/
theorem reservedStackGrantFits {policy : Policy} {elf : Elf} {input : Input} {layout : Layout}
    (legal : Legal policy elf input layout) (size : Nat) (fits : size ≤ policy.stackHeadroom) :
    GrantFits elf layout ⟨[], [⟨layout.sp - BitVec.ofNat 64 size, size⟩]⟩ := by
  have headroom := legal.stackReserve
  have top := argcRange legal
  simpa using stackFrameGrantFits legal size 0 (by omega) (by omega)

theorem argcGrantFits {policy : Policy} {elf : Elf} {input : Input} {layout : Layout}
    (legal : Legal policy elf input layout) : GrantFits elf layout ⟨[⟨layout.sp,8⟩],[]⟩ := by
  constructor
  · rintro x ⟨r,member,inside⟩
    change r ∈ ([⟨layout.sp,8⟩] : List Region) at member
    have eq := List.mem_singleton.mp member
    subst r
    simp [argcOnStack legal inside]
  · rintro _ ⟨_,h,_⟩
    cases h

private theorem noSegmentByte {policy : Policy} {elf : Elf} {input : Input} {layout : Layout} (legal : Legal policy elf input layout)
    {a : Word} (lo : layout.stackLo ≤ a.toNat) (hi : a.toNat < layout.stackHi) :
    elf.byte a = none := by
  unfold Elf.byte
  have none : elf.segments.find? (fun seg => seg.pagesContain elf.page a.toNat) = none := by
    apply List.find?_eq_none.mpr
    intro seg member
    have bound := legal.disjoint seg member
    unfold Segment.pagesContain
    intro h
    have occupied := of_decide_eq_true h
    omega
  rw [none]

private theorem memoryOnStack {policy : Policy} {elf : Elf} {input : Input} {layout : Layout}
    (legal : Legal policy elf input layout) {a : Word}
    (lo : layout.stackLo ≤ a.toNat) (hi : a.toNat < layout.stackHi) :
    memory elf input layout a = stackMemory input layout a := by
  have onStack : stackContains layout a = true := decide_eq_true ⟨lo, hi⟩
  simp [memory, Elf.overlay, noSegmentByte legal lo hi, initialBacking, onStack]

private theorem offsetNat {base : Word} {j : Nat} (h : base.toNat + j < 2^64) :
    (base + BitVec.ofNat 64 j).toNat = base.toNat + j := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show j < 2^64 by omega),
    Nat.mod_eq_of_lt h]

/-- The exact serialization of argv, envp and auxv is readable at SP+8. -/
theorem vectorByte {policy : Policy} {elf : Elf} {input : Input} {layout : Layout}
    (legal : Legal policy elf input layout) (i : Nat) (inside : i < (vectors input layout).length) :
    memory elf input layout (layout.sp+8+BitVec.ofNat 64 i) = (vectors input layout)[i] := by
  have stack := stackObjectsDisjoint legal
  have fit := legal.stackFits
  have sp8 : (layout.sp+8).toNat = layout.sp.toNat+8 := offsetNat (base := layout.sp) (j := 8) (by omega)
  let p := layout.sp+8+BitVec.ofNat 64 i
  have pval : p.toNat = layout.sp.toNat+8+i := by
    unfold p
    rw [offsetNat (base := layout.sp+8) (j := i) (by omega), sp8]
  change memory elf input layout p = _
  rw [memoryOnStack legal (by omega) (by omega)]
  unfold stackMemory
  have off : 8 ≤ (p-layout.sp).toNat := by
    rw [BitVec.toNat_sub_of_le (by omega : layout.sp.toNat ≤ p.toNat)]
    omega
  rw [writeLE_other _ layout.sp _ 8 p off]
  exact writeBytesAt _ _ _ _ inside (by omega)

private theorem afterVectors {policy : Policy} {elf : Elf} {input : Input} {layout : Layout}
    (legal : Legal policy elf input layout) {p : Word}
    (lo : layout.sp.toNat + 8 + (vectors input layout).length ≤ p.toNat)
    (hi : p.toNat < layout.stackHi) :
    memory elf input layout p =
      writeBytes (writeBytes layout.slack layout.strings
        (flattenStrings (input.argv ++ input.envp))) layout.random (randomPayload input) p := by
  have low := legal.stackReserve
  have fit := legal.stackFits
  have sp8 : (layout.sp+8).toNat = layout.sp.toNat+8 :=
    offsetNat (base := layout.sp) (j := 8) (by omega)
  rw [memoryOnStack legal (by omega) hi]
  unfold stackMemory
  have argcOff : 8 ≤ (p-layout.sp).toNat := by
    rw [BitVec.toNat_sub_of_le (by omega : layout.sp.toNat ≤ p.toNat)]
    omega
  have vectorOff : (vectors input layout).length ≤ (p-(layout.sp+8)).toNat := by
    rw [BitVec.toNat_sub_of_le (by omega : (layout.sp+8).toNat ≤ p.toNat)]
    omega
  rw [writeLE_other _ layout.sp _ 8 p argcOff,
    writeBytes_other _ (layout.sp+8) (vectors input layout) p vectorOff]

/-- AT_RANDOM points at exactly the selected 16-byte payload. -/
theorem randomByte {policy : Policy} {elf : Elf} {input : Input} {layout : Layout}
    (legal : Legal policy elf input layout) (i : Nat) (inside : i < 16) :
    memory elf input layout (layout.random+BitVec.ofNat 64 i) =
      (randomPayload input)[i]'(by simpa [randomPayload] using inside) := by
  have stack := stackObjectsDisjoint legal
  have fit := legal.stackFits
  let p := layout.random + BitVec.ofNat 64 i
  have val : p.toNat = layout.random.toNat+i := offsetNat (by omega)
  change memory elf input layout p = _
  rw [afterVectors legal (by omega) (by omega)]
  exact writeBytesAt _ _ _ _ (by simpa [randomPayload] using inside) (by omega)

/-- Argument and environment string storage contains the NUL-terminated
byte serialization at the modeled string base. -/
theorem stringsByte {policy : Policy} {elf : Elf} {input : Input} {layout : Layout}
    (legal : Legal policy elf input layout) (i : Nat)
    (inside : i < (flattenStrings (input.argv ++ input.envp)).length) :
    memory elf input layout (layout.strings+BitVec.ofNat 64 i) =
      (flattenStrings (input.argv ++ input.envp))[i] := by
  have stack := stackObjectsDisjoint legal
  have fit := legal.stackFits
  let p := layout.strings + BitVec.ofNat 64 i
  have val : p.toNat = layout.strings.toNat+i := offsetNat (by omega)
  change memory elf input layout p = _
  rw [afterVectors legal (by omega) (by omega)]
  have randomOff : (randomPayload input).length ≤ (p-layout.random).toNat := by
    simp only [randomPayload, List.length_map, List.length_range]
    rw [BitVec.toNat_sub_of_le (by omega : layout.random.toNat ≤ p.toNat)]
    omega
  rw [writeBytes_other _ layout.random (randomPayload input) p randomOff]
  exact writeBytesAt _ _ _ _ inside (by omega)

/-- The initialized state exposes the checked platform mapping's bytes at
its installed address. The platform theorem supplies their provenance. -/
theorem mappedByte {policy : Policy} {elf : Elf} {input : Input} {layout : Layout}
    (legal : Legal policy elf input layout) {a : Word} {m : Mapping}
    (found : layout.mappingAt a = some m) :
    memory elf input layout a = m.bytes (a.toNat - m.base) := by
  have hf := List.find?_some found
  have inside := of_decide_eq_true hf
  change m.base ≤ a.toNat ∧ a.toNat < m.endAddress at inside
  have member := List.mem_of_find?_eq_some found
  have ok := legal.extraMappings
  simp only [mappingsOk, Bool.and_eq_true] at ok
  have checked := List.all_eq_true.mp ok.2 m member
  simp only [Bool.and_eq_true] at checked
  have separate := (of_decide_eq_true checked.1.1).2.2.2.2
  have noStack : stackContains layout a = false := by
    apply decide_eq_false (p := layout.stackLo ≤ a.toNat ∧ a.toNat < layout.stackHi)
    omega
  have noElf : elf.segments.find? (fun seg => seg.pagesContain elf.page a.toNat) = none := by
    apply List.find?_eq_none.mpr
    intro seg segMember mapped
    have sep := of_decide_eq_true (List.all_eq_true.mp checked.2 seg segMember)
    have hit := of_decide_eq_true mapped
    change seg.pageStart elf.page ≤ a.toNat ∧ a.toNat < seg.pageEnd elf.page at hit
    omega
  simp [memory, Elf.overlay, Elf.byte, noElf, initialBacking, noStack, Layout.backing, found]

theorem argc {policy : Policy} {elf : Elf} {input : Input} {layout : Layout} (legal : Legal policy elf input layout) :
    read64 (memory elf input layout) layout.sp = BitVec.ofNat 64 input.argv.length := by
  have inside : layout.sp.toNat+8 ≤ layout.stackHi := by
    have h := legal.stringsAfterVectors
    have h' := legal.stringsFit
    omega
  have agree : readLE (memory elf input layout) layout.sp 8 =
      readLE (stackMemory input layout) layout.sp 8 := by
    apply readLE_congr
    intro j hj
    let p := layout.sp + BitVec.ofNat 64 j
    have pval : p.toNat = layout.sp.toNat+j := by
      unfold p
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show j < 2^64 by omega)]
      exact Nat.mod_eq_of_lt (by have := legal.stackFits; omega)
    change elf.overlay (initialBacking input layout) p = _
    have start := legal.stackReserve
    have onStack : stackContains layout p = true := decide_eq_true (by omega)
    simp [Elf.overlay, noSegmentByte legal (by omega : layout.stackLo ≤ p.toNat)
      (by omega : p.toNat < layout.stackHi), initialBacking, onStack]
    rfl
  unfold read64
  rw [agree]
  apply read64_writeLE_same

end NoCompiler.Deployment.Linux
