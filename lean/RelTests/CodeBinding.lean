import NoCompiler.Deployment.BindLinux
import NoCompiler.Deployment.Slice
import RelTests.ElfImage

/-! Code-image binding through each ISA's code image (`Deployment.Bind*`) on linked fixtures,
checked by the kernel: RV64 and AArch64 words, the dynamically linked AArch64 PIE at two load
bases, Thumb-2 halfwords, RV64C bytes; and rejections: a changed word, the code one unit higher,
the other fixture's code, an odd Thumb base, a misaligned RV64 base. -/
namespace RelTests.CodeBinding
open NoCompiler NoCompiler.Deployment NoCompiler.Deployment.Image NoCompiler.Deployment.Fixtures
open RelTests.ElfImage

def rvImg : Image := (parse rvLeftBytes).getD (decode ByteArray.empty)
def armImg : Image := (parse armLeftBytes).getD (decode ByteArray.empty)
def pieImg : Image := (parse pieBytes).getD (decode ByteArray.empty)
def thumbImg : Image := (parse thumbBytes).getD (decode ByteArray.empty)

theorem parse_getD {b : ByteArray} {d : Image} (h : (parse b).isSome = true) :
    parse b = some ((parse b).getD d) := by
  cases e : parse b <;> simp_all

/-- The images are the parsed fixtures (so the byte-binding theorems of `Image` apply). -/
theorem rvImg_parse : parse rvLeftBytes = some rvImg := parse_getD (by decide +kernel)
theorem armImg_parse : parse armLeftBytes = some armImg := parse_getD (by decide +kernel)
theorem pieImg_parse : parse pieBytes = some pieImg := parse_getD (by decide +kernel)
theorem thumbImg_parse : parse thumbBytes = some thumbImg := parse_getD (by decide +kernel)

/-! ## RV64 and AArch64 ET_EXEC: the code the Linux model's `codeCheck` binds -/

theorem rv_ok : rvBind rvImg 0x100078 rvLeftCode = true := by decide +kernel
theorem arm_ok : rvBind armImg 0x100078 armLeftCode = true := by decide +kernel

/-- The binding at load base 0 (ET_EXEC): any memory holding the image holds the code. -/
example {m : Word → Byte} (h : Holds rvImg 0 m) : rvLeftCode.Loaded m :=
  (rvBind_loaded rv_ok h rfl).1
example {m : Arm64.Memory} (h : Holds armImg 0 (A64.Rel.view m)) (hx : HoldsExec armImg 0 m) :
    armLeftCode.LoadedA m :=
  a64Bind_loaded arm_ok h hx rfl

-- A changed word, the other binary's code, the code one word higher, a misaligned base.
example : rvBind rvImg 0x100078 ⟨rvLeftCode.base, #[0x00013513, 0x05d00893, 0x00000073]⟩ = false := by
  decide +kernel
example : rvBind rvImg 0x100078 ⟨rvLeftCode.base, rvRightCode.words⟩ = false := by decide +kernel
example : rvBind rvImg 0x10007c ⟨0x10007c, rvLeftCode.words⟩ = false := by decide +kernel
example : rvBind rvImg 0x100078 ⟨0x10007a, rvLeftCode.words⟩ = false := by decide +kernel
example : rvBind armImg 0x100078 armRightCode = false := by decide +kernel

/-! ## AArch64 PIE (ET_DYN + PT_INTERP): link-time base 0x1258, any 4-aligned load base -/

def pieCode (lb : Nat) : Code :=
  ⟨BitVec.ofNat 64 (lb + 0x1258), #[0xb4000101, 0x91000008, 0xd2800000, 0xf8408509, 0xd1000421,
    0x8b000120, 0xb5ffffa1, 0xd65f03c0, 0xd2800000, 0xd65f03c0]⟩

theorem pie_ok0 : rvBind pieImg 0x1258 (pieCode 0) = true := by decide +kernel
theorem pie_ok : rvBind pieImg 0x1258 (pieCode 0x5555_5555_0000) = true := by decide +kernel

/-- Loaded at `lb`: the L2 relocation assumption is `Holds pieImg lb` (with `HoldsExec`). -/
example {m : Arm64.Memory} (h : Holds pieImg 0x5555_5555_0000 (A64.Rel.view m))
    (hx : HoldsExec pieImg 0x5555_5555_0000 m) : (pieCode 0x5555_5555_0000).LoadedA m :=
  a64Bind_loaded pie_ok h hx rfl

-- A load base that is not 4-aligned breaks the AArch64 alignment.
example : rvBind pieImg 0x1258 (pieCode 2) = false := by decide +kernel
-- The `ret` of the zero path changed to `nop`.
example : rvBind pieImg 0x1258 ⟨0x1258, (pieCode 0).words.set! 9 0xd503201f⟩ = false := by decide +kernel

/-! ## Thumb-2 ELF32: ldrd (32-bit, two halfwords), adds (16), bx lr (16) -/

def thumbCode : Armv7em.Code := ⟨0x8000000, #[0xe9d0, 0x2300, 0x18d0, 0x4770]⟩

theorem thumb_ok : thumbBind thumbImg 0x8000000 thumbCode = true := by decide +kernel

example {m : Armv7em.Addr32 → Shared.Byte} (h : Holds thumbImg 0 m) : thumbCode.Loaded m :=
  (thumbBind_loaded thumb_ok h rfl).1

-- The ELF entry's Thumb bit is not an address bit: an odd base is rejected.
example : thumbBind thumbImg 0x8000001 ⟨0x8000001, thumbCode.halfwords⟩ = false := by decide +kernel
-- The two halfwords of ldrd swapped.
example : thumbBind thumbImg 0x8000000 ⟨0x8000000, #[0x2300, 0xe9d0, 0x18d0, 0x4770]⟩ = false := by
  decide +kernel
-- One halfword past the executable segment.
example : thumbBind thumbImg 0x8000000 ⟨0x8000000, thumbCode.halfwords.push 0xbf00⟩ = false := by
  decide +kernel

/-! ## RV64C: the RV64 fixture's bytes as a mixed-width image -/

def rvcImage : Rel.RV64Mixed.Image :=
  ⟨0x100078, #[0x03, 0x35, 0x01, 0x00, 0x93, 0x08, 0xd0, 0x05, 0x73, 0x00, 0x00, 0x00]⟩

theorem rvc_ok : rvcBind rvImg 0x100078 rvcImage = true := by decide +kernel
example {m : Word → Byte} (h : Holds rvImg 0 m) {i : Nat} (hi : i < rvcImage.bytes.size) :
    m (rvcImage.base + BitVec.ofNat 64 i) = rvcImage.bytes[i] :=
  (rvcBind_loaded rvc_ok h rfl hi).1
example : rvcBind rvImg 0x10007a ⟨0x10007a, rvcImage.bytes⟩ = false := by decide +kernel

/-! ## The same code bytes under the Linux loader model (`codeCheck` for any width) -/

example : linuxCheck rvLeft (rvBytes 0x100078 rvLeftCode) = true := by decide +kernel
example : linuxCheck armLeft (rvBytes 0x100078 armLeftCode) = true := by decide +kernel
example (input : Linux.Input) (layout : Linux.Layout) :
    rvLeftCode.Loaded (Linux.memory rvLeft input layout) :=
  rvLinux_loaded (by decide +kernel) input layout
example (input : Linux.Input) (layout : Linux.Layout) :
    armLeftCode.LoadedA (LinuxA64.memory armLeft input layout) :=
  a64Linux_loaded (by decide +kernel) (by decide) input layout
-- The other binary's code, and the code one word higher, are rejected as `codeCheck` rejects them.
example : linuxCheck rvLeft (rvBytes 0x100078 ⟨rvLeftCode.base, rvRightCode.words⟩) = false := by
  decide +kernel
example : linuxCheck armLeft (rvBytes 0x10007c ⟨0x10007c, armLeftCode.words⟩) = false := by
  decide +kernel

/-! ## Slice transport: a one-word slice of the bound RV64 code, and the domain it covers -/

def rvSlice : Code := ⟨0x10007c, #[0x05d00893]⟩
example : rvLeftCode.Binds rvSlice.entries := by decide +kernel
example : rvSlice.coversB [(0x10007c, 4)] = true := by decide +kernel
/-- Runs inside the slice's domain are the same in the slice and in the bound image. -/
example {s t : State} : Rel.Run rvLeftCode [(0x10007c, 4)] s t ↔ Rel.Run rvSlice [(0x10007c, 4)] s t :=
  Rel.Run.ofBinds (by decide +kernel) (by decide +kernel)
-- A slice word the image does not hold.
example : ¬ rvLeftCode.Binds (⟨0x10007c, #[0x00000013]⟩ : Code).entries := by decide +kernel

#print axioms NoCompiler.Rel.PartialEquiv.ofBinds
#print axioms NoCompiler.A64.Rel.PartialEquiv.ofBinds
#print axioms NoCompiler.Deployment.Image.rvBind_loaded
#print axioms NoCompiler.Deployment.Image.a64Bind_loaded
#print axioms NoCompiler.Deployment.Image.thumbBind_loaded
#print axioms NoCompiler.Deployment.Image.rvcBind_loaded
#print axioms NoCompiler.Deployment.Image.rvLinux_loaded
#print axioms NoCompiler.Deployment.Image.a64Linux_loaded

end RelTests.CodeBinding
