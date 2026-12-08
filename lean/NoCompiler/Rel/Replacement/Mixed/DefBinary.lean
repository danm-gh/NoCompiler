import NoCompiler.Rel.Replacement.Mixed.Cfi
import NoCompiler.Deployment.L2

/-!
# `def_binary`: a function of an ELF file as Lean definitions, bound to the file

```lean
def_binary add3 from "add3.elf"                         -- the symbol `add3`
def_binary add3 from "add3.elf" at 0x10078 size 16      -- an address range (no symbol table)
```

elaborates to the definitions `nocompiler export` writes (docs/specification/replacement.md §6):

- `add3.elfTree`, `add3.elfSize`, `add3.elfBytes`: the file, read when the command elaborates
  (`file_tree`: a tree of 8-byte leaves, so the kernel reads a byte in `d` steps; no byte-array
  literal).
- `add3.elfSha256`: the file's SHA-256 (provenance only; no theorem depends on it).
- `add3.img`, `add3.get`, `add3.fetch_eq`: the executable segment as a mixed-width code image,
  and how it fetches.
- `add3.code`, `add3.entry`, `add3.dom`: the function's words, its entry, and its domain.
- `add3.binding : bindB add3.img add3.code = true`: checked by the kernel.

**Trust.** The reader and decoder in this file (ELF headers, symbol lookup, the words of
`code`, SHA-256) are untrusted meta code. `binding` is the check: the kernel decodes the file's
bytes through `fetchG` and compares them with `code`, so a wrong address, size or word makes it
fail. The symbol lookup is a hint: the theorems are about the stated address and size.

RV64 (`e_machine` 243) and AArch64 (183), ELF64 little-endian, the range inside one executable
`PT_LOAD` segment. For AArch64 the binding is the deployment one (`Image.parse` + `Image.rvBind`,
as `nocompiler equiv verify` level 2 writes it): `NAME.parsed : Image.parse NAME.elfBytes = some
NAME.image` and `NAME.binding : Image.rvBind NAME.image ADDR NAME.code = true` (no mixed-width
image: `img`, `get`, `fetch_eq` are RV64 only).

ARMv7E-M / Thumb-2 (`e_machine` 40), ELF32 little-endian: `code` is an `Armv7em.Code` of
halfwords (the range a positive multiple of 2 bytes; a symbol's Thumb bit is dropped), `entry`
and `dom` are 32-bit, and the binding is the deployment one, as on AArch64: `NAME.parsed` and
`NAME.binding : Image.thumbBind NAME.image ADDR NAME.code = true` (`Image.thumbBind_loaded` turns
it into `Code.Loaded`).
-/
namespace NoCompiler.Rel.DefBinary

open Lean Elab Command

/-! ## Reading ELF64 headers (untrusted) -/

/-- The little-endian `n`-byte number at `i` (0 past the end). -/
def le (b : ByteArray) (i n : Nat) : Nat := Id.run do
  let mut v := 0
  for k in [0:n] do
    let j := i + (n - 1 - k)
    v := v * 256 + (if j < b.size then (b.get! j).toNat else 0)
  return v

/-- A loadable segment: file offset, address, file size, flags. -/
structure Seg where
  off : Nat
  vaddr : Nat
  filesz : Nat
  flags : Nat

/-- The `PT_LOAD` program headers. -/
def loadSegs (b : ByteArray) : List Seg := Id.run do
  let phoff := le b 0x20 8
  let phentsize := le b 0x36 2
  let phnum := le b 0x38 2
  let mut out := []
  for k in [0:phnum] do
    let p := phoff + k * phentsize
    if le b p 4 == 1 then
      out := out ++ [{ off := le b (p + 8) 8, vaddr := le b (p + 16) 8, filesz := le b (p + 32) 8,
                       flags := le b (p + 4) 4 }]
  return out

/-- The NUL-terminated string at `i`. -/
def cstr (b : ByteArray) (i : Nat) : String := Id.run do
  let mut s := ""
  let mut j := i
  while j < b.size && b.get! j != 0 do
    s := s.push (Char.ofNat (b.get! j).toNat)
    j := j + 1
  return s

/-- The symbol `name`'s value and size (from `.symtab`), if any. -/
def lookup (b : ByteArray) (name : String) : Option (Nat × Nat) := Id.run do
  let shoff := le b 0x28 8
  let shentsize := le b 0x3A 2
  let shnum := le b 0x3C 2
  let sh (k f n : Nat) := le b (shoff + k * shentsize + f) n
  for k in [0:shnum] do
    if sh k 4 4 == 2 then
      let (symoff, symsize, link) := (sh k 0x18 8, sh k 0x20 8, sh k 0x28 4)
      let stroff := sh link 0x18 8
      for e in [0:symsize / 24] do
        let p := symoff + 24 * e
        if cstr b (stroff + le b p 4) == name then
          return some (le b (p + 8) 8, le b (p + 16) 8)
  return none

/-- ELF32: the `PT_LOAD` program headers. -/
def loadSegs32 (b : ByteArray) : List Seg := Id.run do
  let phoff := le b 0x1C 4
  let phentsize := le b 0x2A 2
  let phnum := le b 0x2C 2
  let mut out := []
  for k in [0:phnum] do
    let p := phoff + k * phentsize
    if le b p 4 == 1 then
      out := out ++ [{ off := le b (p + 4) 4, vaddr := le b (p + 8) 4, filesz := le b (p + 16) 4,
                       flags := le b (p + 24) 4 }]
  return out

/-- ELF32: the symbol `name`'s value (its Thumb bit cleared) and size, if any. -/
def lookup32 (b : ByteArray) (name : String) : Option (Nat × Nat) := Id.run do
  let shoff := le b 0x20 4
  let shentsize := le b 0x2E 2
  let shnum := le b 0x30 2
  let sh (k f n : Nat) := le b (shoff + k * shentsize + f) n
  for k in [0:shnum] do
    if sh k 4 4 == 2 then
      let (symoff, symsize, link) := (sh k 0x10 4, sh k 0x14 4, sh k 0x18 4)
      let stroff := sh link 0x10 4
      for e in [0:symsize / 16] do
        let p := symoff + 16 * e
        if cstr b (stroff + le b p 4) == name then
          return some (le b (p + 4) 4 / 2 * 2, le b (p + 8) 4)
  return none

/-! ## SHA-256 (untrusted, provenance only) -/

private def kSha : Array UInt32 := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

private def rotr (x : UInt32) (n : UInt32) : UInt32 := (x >>> n) ||| (x <<< (32 - n))

/-- The SHA-256 of `b`, as 64 lowercase hex digits. -/
def sha256 (b : ByteArray) : String := Id.run do
  let len := b.size
  let mut m := b.push 0x80
  while m.size % 64 != 56 do
    m := m.push 0
  for k in [0:8] do
    m := m.push (UInt8.ofNat ((8 * len) / 2 ^ (8 * (7 - k)) % 256))
  let mut h : Array UInt32 := #[0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f,
    0x9b05688c, 0x1f83d9ab, 0x5be0cd19]
  for c in [0:m.size / 64] do
    let mut w : Array UInt32 := #[]
    for t in [0:16] do
      let i := 64 * c + 4 * t  -- big-endian words
      w := w.push (UInt32.ofNat ((m.get! i).toNat * 2 ^ 24 + (m.get! (i + 1)).toNat * 2 ^ 16 +
        (m.get! (i + 2)).toNat * 2 ^ 8 + (m.get! (i + 3)).toNat))
    for t in [16:64] do
      let s0 := rotr w[t-15]! 7 ^^^ rotr w[t-15]! 18 ^^^ (w[t-15]! >>> 3)
      let s1 := rotr w[t-2]! 17 ^^^ rotr w[t-2]! 19 ^^^ (w[t-2]! >>> 10)
      w := w.push (w[t-16]! + s0 + w[t-7]! + s1)
    let mut v := h
    for t in [0:64] do
      let (a, b', c', d, e, f, g, hh) := (v[0]!, v[1]!, v[2]!, v[3]!, v[4]!, v[5]!, v[6]!, v[7]!)
      let t1 := hh + (rotr e 6 ^^^ rotr e 11 ^^^ rotr e 25) + ((e &&& f) ^^^ (~~~e &&& g)) +
        kSha[t]! + w[t]!
      let t2 := (rotr a 2 ^^^ rotr a 13 ^^^ rotr a 22) + ((a &&& b') ^^^ (a &&& c') ^^^ (b' &&& c'))
      v := #[t1 + t2, a, b', c', d + t1, e, f, g]
    h := (List.range 8).toArray.map fun i => h[i]! + v[i]!
  let hex (n : Nat) : String :=
    let s := (Nat.toDigits 16 n).asString
    "".pushn '0' (8 - s.length) ++ s
  return String.join (h.toList.map fun x => hex x.toNat)

/-! ## The command -/

private def hexN (n : Nat) : String := "0x" ++ (Nat.toDigits 16 n).asString

/-- The declarations of `def_binary` (the shape `nocompiler export` writes). -/
def source (isa : Nat) (name file sha : String) (fsize lo len : Nat) (s : Seg) (words : List Nat) :
    String :=
  let thumb := isa == 40
  let d := (List.range 64).find? (fun d => fsize ≤ 8 * 2 ^ d) |>.getD 63
  let (base, t0, ts) := (hexN s.vaddr, hexN s.off, hexN s.filesz)
  let ws := ", ".intercalate (words.map fun w => s!"{hexN w}#{if thumb then 16 else 32}")
  let file' := repr file
  let head := s!"namespace {name}
open NoCompiler NoCompiler.Deployment NoCompiler.Rel NoCompiler.Rel.ReplaceMixed NoCompiler.Rel.ReplaceMixedElf

/-- The ELF file's bytes, read when `def_binary` elaborates. -/
noncomputable def elfTree : PTree {d} := file_tree {file'} {d}
def elfSize : Nat := file_size {file'}
theorem elfSize_eq : elfSize = {fsize} := rfl
noncomputable def elfBytes : ByteArray := treeBytes {d} elfSize elfTree
/-- The file's SHA-256 when `def_binary` elaborated (provenance; no theorem depends on it). -/
def elfSha256 : String := {repr sha}

/-- The function's {if thumb then "halfwords" else "words"} at {hexN lo} (untrusted until `binding`). -/
" ++ (if thumb then s!"def code : NoCompiler.Armv7em.Code := ⟨{hexN lo}#32, #[{ws}]⟩
def entry : NoCompiler.Armv7em.Addr32 := {hexN lo}#32
def dom : NoCompiler.Armv7em.Dom32 := [({hexN lo}#32, {len})]
" else s!"def code : Code := ⟨{hexN lo}#64, #[{ws}]⟩
def entry : Word := {hexN lo}#64
def dom : Dom := [({hexN lo}#64, {len})]
")
  let rv := s!"
/-- The executable segment (file offset {t0}, {ts} bytes at {base}) as a code image. -/
noncomputable def img : RV64Mixed.Image := textImage elfBytes {base} {t0} {ts}
noncomputable def get : Nat → Option Byte := treeGet {d} elfTree {t0} {ts} elfSize
theorem fetch_eq : img.fetch = fetchG get {base} :=
  fetch_textImage_tree {d} elfSize elfTree {base} {t0} {ts}

/-- **The binding**: the file's executable segment holds `code`'s words at `entry`
    (decoded by the kernel). -/
theorem binding : bindB img code = true := by
  rw [bindB_eq, fetch_eq]; decide +kernel
"
  let arm := s!"
/-- The parsed ELF image (`Deployment.Image`). -/
noncomputable def image : Image.Image := (Image.parse elfBytes).getD (Image.decode ByteArray.empty)
theorem parsed : Image.parse elfBytes = some image := Image.parse_getD (by decide +kernel)

/-- **The binding**: the parsed image's executable bytes at {hexN lo} are `code`'s words
    (`Image.a64Bind_loaded` turns it into `Code.LoadedA`). -/
theorem binding : Image.rvBind image {lo} code = true := by decide +kernel
"
  let thumbB := s!"
/-- The parsed ELF image (`Deployment.Image`). -/
noncomputable def image : Image.Image := (Image.parse elfBytes).getD (Image.decode ByteArray.empty)
theorem parsed : Image.parse elfBytes = some image := Image.parse_getD (by decide +kernel)

/-- **The binding**: the parsed image's executable bytes at {hexN lo} are `code`'s halfwords
    (`Image.thumbBind_loaded` turns it into `Code.Loaded`). -/
theorem binding : Image.thumbBind image {lo} code = true := by decide +kernel
"
  head ++ (if thumb then thumbB else if isa == 183 then arm else rv) ++ s!"
end {name}
"

/-- `def_binary NAME from "FILE.elf"` (the symbol NAME) or
    `def_binary NAME from "FILE.elf" at ADDR size BYTES`. -/
syntax (name := defBinary) "def_binary " ident " from " str (" at " num &" size " num)? : command

@[command_elab defBinary] def elabDefBinary : CommandElab := fun stx => do
  match stx with
  | `(def_binary $n from $f $[at $a size $sz]?) =>
    let file := f.getString
    let given := System.FilePath.mk file
    let here := System.FilePath.mk (← getFileName)
    let path := if given.isAbsolute then given else (here.parent.getD ".") / given
    let b ← IO.FS.readBinFile path
    let elf32 := b.size ≥ 52 && le b 0 4 == 0x464c457f && b.get! 4 == 1 && b.get! 5 == 1
    unless elf32 || (b.size ≥ 64 && le b 0 4 == 0x464c457f && b.get! 4 == 2 && b.get! 5 == 1) do
      throwError "def_binary: {file} is not a little-endian ELF file"
    let machine := le b 0x12 2
    unless (elf32 && machine == 40) || (!elf32 && (machine == 243 || machine == 183)) do
      throwError "def_binary: {file} is not RV64, AArch64 (ELF64) or ARMv7E-M (ELF32) (e_machine {machine})"
    let unit := if machine == 40 then 2 else 4
    let name := n.getId.toString
    let (lo, len) ← match a, sz with
      | some a, some sz => pure (a.getNat, sz.getNat)
      | _, _ => match (if elf32 then lookup32 else lookup) b n.getId.getString! with
        | some r => pure r
        | none => throwError "def_binary: no symbol {n.getId.getString!} in {file} (give `at ADDR size BYTES`)"
    unless len > 0 && len % unit == 0 do
      throwError "def_binary: size {len} is not a positive multiple of {unit}"
    let segs := if elf32 then loadSegs32 b else loadSegs b
    let some s := segs.find? fun s => s.flags % 2 == 1 && s.vaddr ≤ lo && lo + len ≤ s.vaddr + s.filesz
      | throwError "def_binary: [{hexN lo}, {hexN (lo + len)}) is not inside an executable segment of {file}"
    let fo := s.off + (lo - s.vaddr)
    let words := (List.range (len / unit)).map fun k => le b (fo + unit * k) unit
    let src := source machine name file (sha256 b) b.size lo len s words
    let env ← getEnv
    let mut pos := 0
    let ictx := Parser.mkInputContext src s!"<def_binary {name}>"
    let mut st : Parser.ModuleParserState := { pos }
    repeat
      let (cmd, st', msgs) := Parser.parseCommand ictx { env, options := {} } st {}
      st := st'
      for m in msgs.toList do logMessage m
      if Parser.isTerminalCommand cmd then break
      withRef stx <| elabCommand cmd
    logInfo m!"def_binary {name}: {file} (sha256 {sha256 b}), {hexN lo}..{hexN (lo + len)}"
  | _ => throwUnsupportedSyntax

end NoCompiler.Rel.DefBinary
