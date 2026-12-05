import Lean
import NoCompiler.Deployment.LinuxRV64
import NoCompiler.Deployment.LinuxA64

open Lean Elab Term
set_option maxRecDepth 32000

-- Read the linked fixture during elaboration. The proof kernel subsequently
-- checks its embedded raw bytes and does not trust the filesystem reader.
elab "deployment_elf " file:str : term => do
  let path := System.FilePath.mk (← getFileName)
  let fixtures := (path.parent.getD ".") / "deployment-fixtures"
  let bytes ← IO.FS.readBinFile (fixtures / file.getString)
  let literals : Array (TSyntax `term) := bytes.data.map fun b =>
    ⟨Syntax.mkNumLit (toString b.toNat)⟩
  elabTerm (← `(ByteArray.mk #[$[$literals],*])) none

namespace NoCompiler.Deployment.Fixtures

def rvLeftBytes : ByteArray := deployment_elf "rv64-left.elf"
def rvRightBytes : ByteArray := deployment_elf "rv64-right.elf"
def armLeftBytes : ByteArray := deployment_elf "aarch64-left.elf"
def armRightBytes : ByteArray := deployment_elf "aarch64-right.elf"

def rvLeft : Elf := (parseElf 243 rvLeftBytes).getD ⟨ByteArray.empty,linux4K,0,0,0,0,[]⟩
def rvRight : Elf := (parseElf 243 rvRightBytes).getD ⟨ByteArray.empty,linux4K,0,0,0,0,[]⟩
def armLeft : Elf := (parseElfWith LinuxA64.pageRules 183 armLeftBytes).getD ⟨ByteArray.empty,linux4K,0,0,0,0,[]⟩
def armRight : Elf := (parseElfWith LinuxA64.pageRules 183 armRightBytes).getD ⟨ByteArray.empty,linux4K,0,0,0,0,[]⟩

def rvLeftCode : Code := ⟨0x100078, #[0x00013503,0x05d00893,0x00000073]⟩
def rvRightCode : Code := ⟨0x180078, #[0x00013503,0x00050513,0x05d00893,0x00000073]⟩
def armLeftCode : Code := ⟨0x100078, #[0xf94003e0,0xd2800ba8,0xd4000001]⟩
def armRightCode : Code := ⟨0x180078, #[0xf94003e0,0x91000000,0xd2800ba8,0xd4000001]⟩

theorem rvLeftOk : codeCheck rvLeft rvLeftCode = true := by decide +kernel
theorem rvRightOk : codeCheck rvRight rvRightCode = true := by decide +kernel
theorem armLeftOk : codeCheck armLeft armLeftCode = true := by decide +kernel
theorem armRightOk : codeCheck armRight armRightCode = true := by decide +kernel

example : codeCheck rvLeft ⟨rvLeftCode.base, #[0x00013513,0x05d00893,0x00000073]⟩ = false :=
  by decide +kernel

example : (parseElf 243 (ByteArray.mk (rvLeftBytes.data.set! 16 3))).isNone = true :=
  by decide +kernel

example : (parseElf 243 (ByteArray.mk (rvLeftBytes.data.set! 64 3))).isNone = true :=
  by decide +kernel

example : (parseElf 243 (ByteArray.mk (rvLeftBytes.data.set! 96 255))).isNone = true :=
  by decide +kernel

def rvBssBytes : ByteArray := deployment_elf "rv64-bss.elf"
def rvBss : Elf := (parseElf 243 rvBssBytes).getD ⟨ByteArray.empty,linux4K,0,0,0,0,[]⟩

example : rvBss.byte 0x101000 = some 42 ∧ rvBss.byte 0x101001 = some 0 ∧
    rvBss.byte 0x10100f = some 0 ∧ rvBss.byte 0x101010 = some 0 ∧
    rvBss.writable 0x101001 = true ∧ rvBss.executable 0x101001 = false := by decide +kernel

-- The third PT_LOAD has p_filesz = 0 and p_vaddr = 0x103128.
example : rvBss.byte 0x102fff = none ∧ rvBss.byte 0x103000 = some 0 ∧
    rvBss.byte 0x103127 = some 0 ∧ rvBss.byte 0x103128 = some 0 ∧
    rvBss.byte 0x103fff = some 0 ∧ rvBss.byte 0x104000 = none ∧
    rvBss.writable 0x103000 = true ∧ rvBss.executable 0x103000 = false :=
  by decide +kernel

-- The final file page of the RX segment keeps bytes beyond the declared
-- p_memsz when there is no BSS.
example : rvBss.byte 0x100f00 = some (BitVec.ofNat 8 ((rvBssBytes.data[0xf00]?).getD 0).toNat) :=
  by decide +kernel

-- The fixture begins with a PT_LOAD, not a declaration for its header table.
-- Turning the pure-BSS header into an unrelated PT_PHDR must be rejected.
example : (parseElf 243 (ByteArray.mk (rvBssBytes.data.set! 176 6))).isNone = true :=
  by decide +kernel

def testPolicy : Linux.Policy := ⟨128⟩

def sample : Linux.Input := ⟨[[112],[97]],[],42⟩

private def withAux (elf : Elf) (layout : Linux.Layout) : Linux.Layout :=
  { layout with auxiliary :=
      [(16,0), (17,100)] ++ Linux.requiredAux elf layout }

def lowerStack (elf : Elf) : Linux.Layout :=
  withAux elf ⟨0x700000,0x701000,0x700100,0x700400,0x700380,[],fun _ => 0,[]⟩
def upperStack (elf : Elf) : Linux.Layout :=
  withAux elf ⟨0x900000,0x901000,0x900200,0x900600,0x900580,[],fun _ => 7,[]⟩

private theorem regionDisjoint (rv : Elf) (stack : Linux.Layout)
    (h : ∀ s ∈ rv.segments, s.pageEnd rv.page ≤ stack.stackLo) :
    ∀ s ∈ rv.segments, s.pageEnd rv.page ≤ stack.stackLo ∨ stack.stackHi ≤ s.pageStart rv.page :=
  fun s hs => .inl (h s hs)

theorem lowerLegal : Linux.Legal testPolicy rvLeft sample (lowerStack rvLeft) := by
  constructor
  all_goals first
    | apply regionDisjoint
      intro seg hs
      have headers : rvLeft.segments = [⟨0x100000,0,132,132,5⟩] := rfl
      rw [headers] at hs
      have eq := List.mem_singleton.mp hs
      subst seg
      decide +kernel
    | decide +kernel
    | simp [sample]
    | intro pair hp
      exact List.mem_append_right _ hp

theorem upperLegal : Linux.Legal testPolicy rvLeft sample (upperStack rvLeft) := by
  constructor
  all_goals first
    | apply regionDisjoint
      intro seg hs
      have headers : rvLeft.segments = [⟨0x100000,0,132,132,5⟩] := rfl
      rw [headers] at hs
      have eq := List.mem_singleton.mp hs
      subst seg
      decide +kernel
    | decide +kernel
    | simp [sample]
    | intro pair hp
      exact List.mem_append_right _ hp

theorem armRightLegal : Linux.Legal testPolicy armRight sample (upperStack armRight) := by
  constructor
  all_goals first
    | apply regionDisjoint
      intro seg hs
      have headers : armRight.segments = [⟨0x180000,0,136,136,5⟩] := rfl
      rw [headers] at hs
      have eq := List.mem_singleton.mp hs
      subst seg
      decide +kernel
    | decide +kernel
    | simp [sample]
    | intro pair hp
      exact List.mem_append_right _ hp

theorem armLeftLegal : Linux.Legal testPolicy armLeft sample (lowerStack armLeft) := by
  constructor
  all_goals first
    | apply regionDisjoint
      intro seg hs
      have headers : armLeft.segments = [⟨0x100000,0,132,132,5⟩] := rfl
      rw [headers] at hs
      have eq := List.mem_singleton.mp hs
      subst seg
      decide +kernel
    | decide +kernel
    | simp [sample]
    | intro pair hp
      exact List.mem_append_right _ hp

theorem rvRightLegal : Linux.Legal testPolicy rvRight sample (upperStack rvRight) := by
  constructor
  all_goals first
    | apply regionDisjoint
      intro seg hs
      have headers : rvRight.segments = [⟨0x180000,0,136,136,5⟩] := rfl
      rw [headers] at hs
      have eq := List.mem_singleton.mp hs
      subst seg
      decide +kernel
    | decide +kernel
    | simp [sample]
    | intro pair hp
      exact List.mem_append_right _ hp

example : ¬ (LinuxRV64.target testPolicy rvLeft).Covers (fun _ s => s.reg Reg.sp = (lowerStack rvLeft).sp) := by
  intro cover
  have h := cover sample ⟨upperStack rvLeft, fun _ => 91⟩ ⟨rfl, upperLegal⟩
  have diff : (upperStack rvLeft).sp ≠ (lowerStack rvLeft).sp := by decide +kernel
  exact diff h

/-- Independent startup placements cannot establish a same-register
hypothesis by sharing argv, envp and randomness alone. -/
example :
    ∃ l r, (LinuxRV64.target testPolicy rvLeft).legal sample l ∧
      (LinuxRV64.target testPolicy rvRight).legal sample r ∧
      (LinuxRV64.initial rvLeft sample l).regs ≠ (LinuxRV64.initial rvRight sample r).regs := by
  refine ⟨⟨lowerStack rvLeft, fun _ => 0⟩, ⟨upperStack rvRight, fun _ => 0⟩,
    ⟨rfl, lowerLegal⟩, ⟨rfl, rvRightLegal⟩, ?_⟩
  intro same
  have sp := congrFun same Reg.sp
  change (lowerStack rvLeft).sp = (upperStack rvRight).sp at sp
  exact (by decide +kernel : (lowerStack rvLeft).sp ≠ (upperStack rvRight).sp) sp

private def badMagic : Elf :=
  { rvLeft with bytes := ByteArray.mk (rvLeftBytes.data.set! 0 0) }

example : codeCheck badMagic rvLeftCode = true := by decide +kernel

example : ¬ (LinuxRV64.target testPolicy badMagic).CoversInput sample (fun _ => True) := by
  intro h
  obtain ⟨_, parsed, _⟩ := h.1
  have rejected : parseElfWith LinuxRV64.pageRules LinuxRV64.machine badMagic.bytes = none := rfl
  rw [Elf.ParsedFor, rejected] at parsed
  cases parsed

example : (parseElfWith ⟨1, 2^47⟩ 243 rvLeftBytes).isNone = true := by decide +kernel

example : (Linux.auxEntries (lowerStack rvLeft)).head? = some (16,0) := by decide +kernel

example : (Linux.Input.ofExecve [] [] 0).argv = [[]] := rfl

example : ¬ Linux.Legal testPolicy rvLeft ⟨[], [], 0⟩ (lowerStack rvLeft) :=
  fun legal => legal.argvNonempty rfl

private def wrongRVPage : Elf :=
  { rvLeft with page := LinuxA64.pageRules }

example : ¬ wrongRVPage.ParsedFor LinuxRV64.pageRules LinuxRV64.machine := by
  intro parsed
  change some rvLeft = some wrongRVPage at parsed
  have sizes := congrArg (fun e : Elf => e.page.userLimit) (Option.some.inj parsed)
  exact (by decide : (rvLeft.page.userLimit ≠ wrongRVPage.page.userLimit)) sizes

private def a64TopStack : Linux.Layout :=
  withAux armLeft ⟨2^48-4096,2^48,0xfffffffff100,0xfffffffff400,0xfffffffff380,[],fun _ => 0,[]⟩

private theorem a64TopLegal : Linux.Legal testPolicy armLeft sample a64TopStack := by
  constructor
  all_goals first
    | apply regionDisjoint
      intro seg hs
      have headers : armLeft.segments = [⟨0x100000,0,132,132,5⟩] := rfl
      rw [headers] at hs
      have eq := List.mem_singleton.mp hs
      subst seg
      decide +kernel
    | decide +kernel
    | simp [sample]
    | intro pair hp
      exact List.mem_append_right _ hp

private def kernelData : Linux.Mapping :=
  ⟨0x500000,4096,true,false,false,fun _ => 0x19⟩

private def kernelCode : Linux.Mapping :=
  ⟨0x501000,4096,true,false,true,fun i => ([0x7f, 69, 76, 70] : List Byte)[i]?.getD 0⟩

private def withKernelPages : Linux.Layout :=
  { lowerStack armLeft with mappings := [
    kernelData, kernelCode,
    ⟨0x6ff000,4096,false,false,false,fun _ => 0⟩] }

private theorem kernelPagesLegal : Linux.Legal testPolicy armLeft sample withKernelPages :=
  { armLeftLegal with extraMappings := by decide +kernel, vdso := by decide +kernel }

example : Linux.memory armLeft sample withKernelPages 0x501001 = 69 := by
  have dataMiss : kernelData.contains 0x501001#64 = false := by decide +kernel
  have codeHit : kernelCode.contains 0x501001#64 = true := by decide +kernel
  have found : withKernelPages.mappingAt 0x501001 = some kernelCode := by
    simp [Linux.Layout.mappingAt, withKernelPages, dataMiss, codeHit]
  rw [Linux.mappedByte kernelPagesLegal found]
  decide +kernel

example : read64 (Linux.memory armLeft sample withKernelPages) withKernelPages.sp = 2 :=
  Linux.argc kernelPagesLegal

example : Linux.mappingsOk armLeft withKernelPages = true := by decide +kernel
example : Linux.pageRead armLeft withKernelPages 0x500000 = true ∧
    Linux.pageWrite armLeft withKernelPages 0x500000 = false ∧
    Linux.pageExec armLeft withKernelPages 0x501000 = true ∧
    Linux.pageWrite armLeft withKernelPages 0x501000 = false ∧
    Linux.memory armLeft sample withKernelPages 0x501000 = 0x7f :=
  by decide +kernel

example : (LinuxA64.bytePerm armLeft withKernelPages 0x6ff000).isSome = true ∧
    Linux.pageRead armLeft withKernelPages 0x6ff000 = false ∧
    Linux.pageWrite armLeft withKernelPages 0x6ff000 = false ∧
    Linux.pageExec armLeft withKernelPages 0x6ff000 = false := by decide +kernel

example : Linux.mappingsOk armLeft
    { withKernelPages with mappings := [⟨0x100000,4096,true,false,true,fun _ => 0⟩] } = false :=
  by decide +kernel

example : Linux.mappingsOk armLeft
    { withKernelPages with mappings := [⟨0x700000,4096,true,false,false,fun _ => 0⟩] } = false :=
  by decide +kernel

example : Linux.mappingsOk armLeft
    { withKernelPages with mappings := [
      ⟨0x500000,8192,true,false,false,fun _ => 0⟩,
      ⟨0x501000,4096,true,false,true,fun _ => 0⟩] } = false :=
  by decide +kernel

example : ¬ Linux.GrantFits armLeft withKernelPages ⟨[⟨0x500000,1⟩], []⟩ := by
  intro grant
  have h := grant.1 0x500000 ⟨⟨0x500000,1⟩, by simp, by change (0x500000#64 - 0x500000#64).toNat < 1; decide⟩
  have noAccess : (armLeft.readable 0x500000 || Linux.stackContains withKernelPages 0x500000) =
      false := by decide +kernel
  rw [noAccess] at h
  cases h

example : Linux.vdsoOk
    { withKernelPages with auxiliary := (33,0x501000) :: withKernelPages.auxiliary } = true :=
  by decide +kernel

example : Linux.vdsoOk
    { withKernelPages with auxiliary := (33,0x501001) :: withKernelPages.auxiliary } = false :=
  by decide +kernel

example : Linux.vdsoOk
    { withKernelPages with auxiliary := (33,0x500000) :: withKernelPages.auxiliary } = false :=
  by decide +kernel

example : Linux.GrantFits rvLeft (lowerStack rvLeft)
    ⟨[], [⟨(lowerStack rvLeft).sp - 128, 136⟩]⟩ :=
  Linux.stackFrameGrantFits lowerLegal 128 8 (by decide +kernel) (by decide +kernel)

example : Linux.GrantFits armLeft a64TopStack
    ⟨[], [⟨a64TopStack.sp - 128, 136⟩]⟩ :=
  Linux.stackFrameGrantFits a64TopLegal 128 8 (by decide +kernel) (by decide +kernel)

example : ¬ Linux.Legal testPolicy rvLeft sample
    { lowerStack rvLeft with sp := BitVec.ofNat 64 (lowerStack rvLeft).stackLo } := by
  intro legal
  have reserve := legal.stackReserve
  change 0x700000 + 128 ≤ 0x700000 at reserve
  omega

example : Linux.GrantFits rvLeft (lowerStack rvLeft)
    ⟨[], [⟨(lowerStack rvLeft).sp - 128, 128⟩]⟩ :=
  Linux.reservedStackGrantFits lowerLegal 128 (by decide +kernel)

example : read64 (Linux.memory rvLeft sample (lowerStack rvLeft))
    ((lowerStack rvLeft).sp + 8) = (lowerStack rvLeft).strings := by decide +kernel

example : read64 (Linux.memory rvLeft sample (lowerStack rvLeft))
    ((lowerStack rvLeft).sp + 24) = 0 := by decide +kernel

example : Linux.memory rvLeft sample (lowerStack rvLeft) (lowerStack rvLeft).strings = 112 :=
  Linux.stringsByte lowerLegal 0 (by decide)

example : Linux.memory rvLeft sample (lowerStack rvLeft) (lowerStack rvLeft).random = 42 :=
  Linux.randomByte lowerLegal 0 (by decide)

end NoCompiler.Deployment.Fixtures

namespace NoCompiler.Deployment.Fixtures

-- Equal invocations admit different random bytes and stack addresses.
example :
    sample.SameInvocation { sample with randomBytes := 99 } ∧
    Linux.Legal testPolicy rvRight { sample with randomBytes := 99 } (upperStack rvRight) ∧
    Linux.memory rvLeft sample (lowerStack rvLeft) (lowerStack rvLeft).random ≠
      Linux.memory rvRight { sample with randomBytes := 99 } (upperStack rvRight) (upperStack rvRight).random :=
  ⟨⟨rfl,rfl⟩, rvRightLegal.withRandomBytes 99, by decide +kernel⟩

end NoCompiler.Deployment.Fixtures

namespace NoCompiler.Deployment.Fixtures

/-- Two disjoint payloads whose 4 KiB LOAD mappings share the same file page.
The second LOAD begins at the ELF entry; its flags determine both mappings' access. -/
private def sharedLoadPage (flags : UInt8) : ByteArray := ⟨#[
  0x7f, 0x45, 0x4c, 0x46, 0x02, 0x01, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
  0x02, 0x00, 0xf3, 0x00, 0x01, 0x00, 0x00, 0x00, 0x00, 0x01, 0x10, 0x00, 0x00, 0x00, 0x00, 0x00,
  0x40, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x98, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
  0x00, 0x00, 0x00, 0x00, 0x40, 0x00, 0x38, 0x00, 0x02, 0x00, 0x40, 0x00, 0x03, 0x00, 0x02, 0x00,
  0x01, 0x00, 0x00, 0x00, 0x04, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
  0x00, 0x00, 0x10, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x10, 0x00, 0x00, 0x00, 0x00, 0x00,
  0x00, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
  0x00, 0x10, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, flags, 0x00, 0x00, 0x00,
  0x00, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x01, 0x10, 0x00, 0x00, 0x00, 0x00, 0x00,
  0x72, 0x74, 0x61, 0x62, 0x00, 0x00, 0x00, 0x00, 0x20, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
  0x20, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x10, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
  0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
  0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
  0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00,
  0x06, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x78, 0x00, 0x10, 0x00, 0x00, 0x00, 0x00, 0x00,
  0x78, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0xa5, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
  0x5a, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x04, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
  0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x07, 0x00, 0x00, 0x00, 0x03, 0x00, 0x00, 0x00]⟩

example : ((parseElf 243 (sharedLoadPage 5)).map (fun elf =>
    (elf.executable 0x1000f8, elf.byte 0x1000f8, elf.byte 0x100100))) =
    some (true, some 0xa5, some 0x5a) := by decide +kernel

example : (parseElf 243 (sharedLoadPage 4)).isNone = true := by decide +kernel

end NoCompiler.Deployment.Fixtures
