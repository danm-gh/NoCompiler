import NoCompiler.Rel.Replacement.Mixed.DefBinary

/-! Tests of `def_binary` (NoCompiler/Rel/Replacement/Mixed/DefBinary.lean): a function by its
symbol and by an address range, bound to the ELF file in the kernel; the untrusted SHA-256
against known values; and the refusals. -/
namespace RelTests.DefBinary
open NoCompiler NoCompiler.Rel NoCompiler.Rel.DefBinary

-- FIPS 180-2 test vectors.
#guard sha256 "abc".toUTF8 ==
  "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
#guard sha256 ByteArray.empty ==
  "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"

-- By symbol (examples/deploy/rv64-add3_l.elf: `add3` is two instructions).
def_binary add3 from "../../examples/deploy/rv64-add3_l.elf"

example : add3.entry = 0x100078#64 := rfl
example : add3.dom = [(0x100078#64, 8)] := rfl
example : ReplaceMixed.bindB add3.img add3.code = true := add3.binding
example : add3.elfSha256 =
    "cd2fa86d9a9c313f468e197bd84d42d46f19810eec7ad7955b1239ff353d3d93" := rfl

-- By address range: the same words (no symbol table used).
def_binary add3At from "../../examples/deploy/rv64-add3_l.elf" at 0x100078 size 8

example : add3At.code = add3.code := rfl
example : ReplaceMixed.bindB add3At.img add3At.code = true := add3At.binding

-- AArch64 (examples/deploy/a64-inplace_l.elf): the deployment binding (`Image.parse` + `rvBind`).
def_binary a64add3 from "../../examples/deploy/a64-inplace_l.elf" at 0x100080 size 16

example : a64add3.entry = 0x100080#64 := rfl
example : a64add3.code.words.size = 4 := rfl
example : Deployment.Image.parse a64add3.elfBytes = some a64add3.image := a64add3.parsed
example : Deployment.Image.rvBind a64add3.image 0x100080 a64add3.code = true := a64add3.binding

-- ARMv7E-M / Thumb-2 (ELF32, RelTests/deployment-fixtures/thumb-replacement.elf): halfwords, the
-- deployment binding (`Image.parse` + `thumbBind`).
def_binary thumbRepl from "deployment-fixtures/thumb-replacement.elf" at 0x8000000 size 40

example : thumbRepl.entry = 0x8000000#32 := rfl
example : thumbRepl.code.halfwords.size = 20 := rfl
example : Deployment.Image.parse thumbRepl.elfBytes = some thumbRepl.image := thumbRepl.parsed
example : Deployment.Image.thumbBind thumbRepl.image 0x8000000 thumbRepl.code = true :=
  thumbRepl.binding

-- By symbol (deployment-fixtures/thumb-sym.elf keeps its symbol table): `add2`'s symbol value
-- 0x8000005 has the Thumb bit; the function starts at 0x8000004 and is 12 bytes.
def_binary add2 from "deployment-fixtures/thumb-sym.elf"

example : add2.entry = 0x8000004#32 := rfl
example : add2.dom = [(0x8000004#32, 12)] := rfl
example : Deployment.Image.thumbBind add2.image 0x8000004 add2.code = true := add2.binding

-- The refusals.
/-- error: def_binary: no symbol nope in ../../examples/deploy/rv64-add3_l.elf (give `at ADDR size BYTES`) -/
#guard_msgs (error) in
def_binary nope from "../../examples/deploy/rv64-add3_l.elf"

/-- error: def_binary: size 6 is not a positive multiple of 4 -/
#guard_msgs (error) in
def_binary odd from "../../examples/deploy/rv64-add3_l.elf" at 0x100078 size 6

/-- error: def_binary: [0x1, 0x5) is not inside an executable segment of ../../examples/deploy/rv64-add3_l.elf -/
#guard_msgs (error) in
def_binary low from "../../examples/deploy/rv64-add3_l.elf" at 0x1 size 4

/-- error: def_binary: ../../examples/deploy/add3_l.s is not a little-endian ELF file -/
#guard_msgs (error) in
def_binary src from "../../examples/deploy/add3_l.s"

/-- error: def_binary: size 3 is not a positive multiple of 2 -/
#guard_msgs (error) in
def_binary odd16 from "deployment-fixtures/thumb-replacement.elf" at 0x8000000 size 3

-- `size` stays an identifier (a non-reserved token of the syntax): a `where` structure with a
-- `size` field, as the typed exports write `Typed.Fn`, still parses with `def_binary` in scope.
structure Sized where
  entry : Nat
  size : Nat

def sized : Sized where
  entry := 1
  size := 2

example : sized.size = 2 := rfl

end RelTests.DefBinary
