import NoCompiler.Deployment.Image
import RelTests.DeploymentFixtures

/-! The ISA-free ELF image layer (`Deployment.Image`) on linked fixtures, checked by the kernel:
ET_EXEC on RV64 and AArch64 (agreeing with the Linux loader model's parser), a dynamically linked
AArch64 PIE (ET_DYN + PT_INTERP + PT_DYNAMIC: accepted for byte binding), a 32-bit Thumb-2
executable (ELF32), and rejections: the relocatable object (ET_REL), and single-field mutations.
Fixtures: `deployment-fixtures/build-image.sh`. -/
namespace RelTests.ElfImage
open NoCompiler.Deployment NoCompiler.Deployment.Image NoCompiler.Deployment.Fixtures

def pieBytes : ByteArray := deployment_elf "aarch64-pie.elf"
def relBytes : ByteArray := deployment_elf "aarch64-sum.rel"
def thumbBytes : ByteArray := deployment_elf "thumb-leaf.elf"

/-- A copy of `bytes` with byte `i` replaced. -/
def poke (bytes : ByteArray) (i : Nat) (b : UInt8) : ByteArray := ⟨bytes.data.set! i b⟩

/-! ## Accepted -/

-- RV64 ET_EXEC: the same entry and code bytes as the Linux loader model reads.
example : (parse rvLeftBytes).map (fun i => (i.cls, i.kind, i.machine, i.entry, i.loads.length)) =
    some (.elf64, .exec, 243, 0x100078, 1) := by decide +kernel
example : (parse rvLeftBytes).map (·.entry) =
    (parseElf 243 rvLeftBytes).map (·.entry.toNat) := by decide +kernel
example : ((parse rvLeftBytes).bind (·.byte 0x100078)).map (·.toNat) =
    ((parseElf 243 rvLeftBytes).bind (·.byte 0x100078#64)).map (·.toNat) := by decide +kernel
example : (parse rvBssBytes).isSome = true := by decide +kernel

-- AArch64 ET_EXEC.
example : (parse armLeftBytes).map (fun i => (i.kind, i.machine)) = some (.exec, 183) := by
  decide +kernel

-- AArch64 PIE, dynamically linked: ET_DYN with an interpreter and a dynamic section, accepted
-- for byte binding at link-time addresses (no loader semantics).
example : (parse pieBytes).map (fun i => (i.cls, i.kind, i.machine, i.entry)) =
    some (.elf64, .dyn, 183, 0x1258) := by decide +kernel
example : (parse pieBytes).map (fun i => (i.loads.length, i.interp.isSome, i.dynamic)) =
    some (3, true, true) := by decide +kernel
-- The entry is executable, the dynamic section writable and not executable.
example : (parse pieBytes).map (fun i => (i.executable 0x1258, i.writable 0x2280,
    i.executable 0x2280, i.readable 0x200)) = some (true, true, false, true) := by decide +kernel
-- Its first instruction (`cbz x1, …` of sum-aarch64.S), little-endian.
example : ((parse pieBytes).map fun i => (List.range 4).map (fun k => (i.byte (0x1258 + k)).map (·.toNat))) =
    some [some 0x01, some 0x01, some 0x00, some 0xb4] := by decide +kernel

-- Thumb-2 ELF32: the entry keeps its Thumb bit (the ISA binding interprets it); the code bytes
-- are `ldrd r2, r3, [r0]; adds r0, r2, r3; bx lr`.
example : (parse thumbBytes).map (fun i => (i.cls, i.kind, i.machine, i.entry)) =
    some (.elf32, .exec, 40, 0x8000001) := by decide +kernel
example : ((parse thumbBytes).map fun i => (List.range 8).map (fun k => (i.byte (0x8000000 + k)).map (·.toNat))) =
    some ([0xd0, 0xe9, 0x00, 0x23, 0xd0, 0x18, 0x70, 0x47].map some) := by decide +kernel
-- Outside every load: no byte.
example : ((parse thumbBytes).map (·.byte 0x8000008)) = some none := by decide +kernel

/-! ## Rejected -/

-- ET_REL: the object the PIE is linked from.
example : parse relBytes = none := by decide +kernel
-- e_type := ET_CORE (4).
example : parse (poke rvLeftBytes 16 4) = none := by decide +kernel
-- Big-endian data encoding.
example : parse (poke rvLeftBytes 5 2) = none := by decide +kernel
-- An unknown program header type in the PIE (its first header, PT_PHDR, becomes type 8).
example : parse (poke pieBytes 0x40 8) = none := by decide +kernel
-- The entry moved into the non-executable first load of the PIE (e_entry := 0x200).
example : parse (poke (poke pieBytes 24 0x00) 25 0x02) = none := by decide +kernel
-- The executable load's flags without X: the entry is no longer executable.
example : parse (poke rvLeftBytes (64 + 4) 4) = none := by decide +kernel
-- A load running past the end of the file (p_filesz of the RV64 code segment := 0xff84).
example : parse (poke rvLeftBytes (64 + 33) 0xff) = none := by decide +kernel

end RelTests.ElfImage

#print axioms NoCompiler.Deployment.Image.parse_byte_file
#print axioms NoCompiler.Deployment.Image.parse_entry
#print axioms NoCompiler.Deployment.Image.parse_type
#print axioms NoCompiler.Deployment.Image.parse_perm
