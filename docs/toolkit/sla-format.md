# The `.sla` format

A `.sla` is a compiled SLEIGH language definition, written by Ghidra's SLEIGH
compiler (`support/sleigh`) from a `.slaspec`. M2 loads them; the layout is
unpublished. Everything here was found by editing a spec in one place,
recompiling, and diffing. **Proved** = backed by a specific edit and diff.
**Inferred** = fits every corpus file, not isolated. Only the public SLEIGH
*language* docs were read, not the implementation; element and attribute names
are ours.

## The corpus

| what | how many |
| --- | --- |
| `.sla` shipped with Ghidra 12.1.3 | 137 files, 417 bytes to 501 KB, 95 MB decompressed |
| `.sla` compiled here from `.slaspec` written for the experiments | 70-odd, rebuilt per experiment |
| `.slaspec` in the source and binary trees together | 152 |

The source tree (`Ghidra/Processors/*/data/languages/`) has no `.sla`; they
are built at package time. Three experiments are committed as
`crates/nocompiler-sla/tests/data/*.sla` with their `.sinc` sources, so the
work is reproducible without Ghidra.

## The container

```
offset  size  content
0       3     "sla"
3       1     format version, 4 in every file seen
4       ..    a zlib stream (RFC 1950), CMF/FLG = 78 9c in every file seen
```

**Proved.** All 137 shipped files begin `73 6c 61 04 78 9c`; the payload is a
plain zlib stream (stock zlib inflates it, Adler-32 checks, truncation fails).
The version byte was not varied; a reader should refuse untested versions.

### Compression and the no-dependency build

DEFLATE (RFC 1951) and zlib (RFC 1950) are both published, so
`crates/nocompiler-sla/src/inflate.rs` (about 330 lines with tests) handles all
137 files with matching checksums. No dependency was added.

## The payload: a tagged element tree

The payload is a byte stream of tags describing one tree of elements with
numbered attributes (not text or XML). The smallest file, `data-le-64.sla`, is
499 bytes decompressed and begins:

```
0000  60 a1 e0 a2 21 84 e0 a3 10 e0 a4 21 81 e0 a5 40 |`...!......!...@|
0010  60 a3 60 a4 cc 71 89 64 61 74 61 2e 73 69 6e 63 |`.`..q.data.sinc|
```

### Tag bytes

The top three bits of a tag byte pick the kind:

| bits 7-5 | kind | id |
| --- | --- | --- |
| `010` | element start | low 5 bits, 0..31 |
| `011` | element start | in following chunks |
| `100` | element end | low 5 bits, 0..31 |
| `101` | element end | in following chunks |
| `110` | attribute | low 5 bits, 0..31 |
| `111` | attribute | in following chunks |

In the extended forms the low **four** bits hold one less than the number of
following bytes; each following byte has its top bit set and contributes seven
bits, most significant first. So `60 a1` starts element `0x21` and `a0 a1`
closes it. The `+1` is forced: `0x60` (low nibble zero) is always followed by
exactly one id byte.

**Proved.** This parses all 137 files exactly (ends match, one root, last byte
consumed). Element ids are 1..84 and attribute ids 2..55, both dense.

### Values

An attribute tag is followed by exactly one value, and only attribute tags
are. So value bytes can reuse tag byte ranges, and unknown elements and
attributes can be skipped.

A value byte is a type in the top four bits and a count in the low four:

| type | meaning | payload |
| --- | --- | --- |
| 1 | boolean | none; the low nibble is the value, 0 or 1 |
| 2 | signed integer, not negative | `count` seven-bit chunks |
| 3 | signed integer, negative | `count` chunks holding the magnitude |
| 4 | unsigned integer | `count` chunks |
| 5 | address space | `count` chunks holding the space index |
| 7 | string | `count` chunks holding the byte length, then that many bytes |

Types 0 and 6 appear in no file.

**Proved:** 1 (`e0 ac 10 a0 ad` vs `e0 ac 11 a0 ae`), 7 (`71 89` then nine
bytes `data.sinc`; lengths 1 to 82 checked), 5 (`r0` in `data-le-64.sla`
carries `a4 = type5:4`, the `register` space's index), 4 (carries `0x80000000`
in a pattern mask; type 2 never sets its top bit at that width), 2.
**Inferred:** type 3 is negative type 2; it appears only as operand attribute
19 with magnitude 1, a -1 sentinel.

An integer can take ten chunks (70 bits, the corpus maximum), so accumulate
wider than 64 bits or check for overflow.

## The element tree

Element ids in brackets.

```
sleigh [33]  version, bigendian, align, uniqbase
  sourcefiles [35]
    sourcefile [36]  name, index
  spaces [34]  defaultspace
    space_other [45] | space_unique [46] | space [37]
        name, index, bigendian, delay, size, wordsize, physical
  symbol_table [38]  scopesize, symbolsize
    scope [22]  id, parent                        (scopesize of them)
    <header> ...                                  (name, id, scope)
    <body>   ...                                  (everything else)
```

The symbol table is three runs: every scope, then a header per symbol (name,
id, scope), then a body per symbol (the rest). In all twelve pairs the body's
element id is the header's minus one.

| body | header | symbol kind |
| --- | --- | --- |
| 13 | 14 | operand of a constructor |
| 23 | 24 | varnode: a register or other fixed location |
| 25 | 26 | user-defined p-code op (`define pcodeop`) |
| 39 | 40 | value: a token field used as a number |
| 41 | 42 | context field |
| 43 | 44 | `inst_next` |
| 64 | 65 | `attach names` |
| 67 | 68 | `inst_next2` |
| 69 | 70 | `inst_start` |
| 71 | 72 | subtable |
| 73 | 74 | `attach values` |
| 76 | 77 | `attach variables` |

**Proved** by header name for all but three. **Inferred:** `define pcodeop`
(body 25 holds only an index; count tracks declarations), `attach names` (64's
children are strings), `attach values` (73's children are integers).

- A value, name, valuemap or `attach variables` body reads from a token field
  (27) *or* a context field (29); 131 of 7,339 `attach variables` bodies use
  context.
- A `name` entry (66) can lack its name attribute (a hole, not an empty
  string); 100 of 6,764 do.

### The root and the spaces

| attribute | meaning | evidence |
| --- | --- | --- |
| 34 `version` | 4 in every file | not varied |
| 35 `bigendian` | `define endian` | **proved**: flipping `little` to `big` flips it on the root and on every space |
| 36 `align` | `define alignment` | **proved**: 1 to 4 changed it from 1 to 4 |
| 37 `uniqbase` | base of the unique space | **inferred**: it grows with the number of temporaries a spec uses |

Spaces carry `name`, `index`, `bigendian`, `delay`, `size`, `wordsize`,
`physical`. Index 0 never appears (presumably the constant space); then 1
(`OTHER`), 2 (`unique`), then the spec's spaces. **Proved:** `size` follows
`define space ... size=`, and a varnode symbol's space index is the index in
this table.

### Registers

A varnode symbol body (23) carries `space` (type 5), `off`, `size`.

**Proved.** `offset=0x0 size=8 [ sp r0 ]` gives 0 and 8; `offset=0x40 size=4`
gives 64 and 68, size 4; adding `r1` shifts later symbol ids by one and raises
`symbolsize` 8 to 9.

### Token fields

A token field element (27) sits inside a value, valuemap, name or varnodelist
symbol body:

| attribute | meaning |
| --- | --- |
| 35 `bigendian` | the token's endianness |
| 31 `signbit` | the field is signed |
| 14 `startbit`, 30 `endbit` | the bit range inside the token |
| 33 `startbyte`, 32 `endbyte` | the bytes of the stream the field touches |
| 29 `shift` | right shift to bring the field to bit 0 |

**Proved** (LE 16-bit token): `op = (8,15)` gives 8, 15, 1, 1, shift 0;
`rs = (4,7)` shift 4; `rd = (0,3)` shift 0; `signed` on `imm = (0,7)` alone sets
31. Context fields (29) are the same without endianness.

### Constructors

A constructor element (20) holds, in order:
1. one `constructor_operand` (15) per operand, naming its symbol id;
2. the display as alternating `print_literal` (8) and `print_operand` (17);
3. any context records (32 and 79);
4. one `construct_tpl` (21) per p-code section.

A literal piece is one run of whitespace or one run of non-whitespace, never
mixed, so `" sp,"` is two pieces.

| attribute | meaning | evidence |
| --- | --- | --- |
| 22 `parent` | symbol id of the subtable it belongs to | **proved**: constructors of a `Mode:` subtable carry that subtable's id, `instruction`'s carry 0 |
| 25 `source` | index into the `sourcefiles` list | **proved**: moving two constructors into an `@include`d file gave them index 1 while the one left behind kept 0 |
| 24 `line` | line number in that file | **proved**: four constructors on lines 17-20 carry 17, 18, 19, 20 |
| 26 `length` | instruction length in bytes | **proved**: the one constructor spanning two 16-bit tokens carries 4 where the others carry 2 |
| 27 | where the mnemonic ends among the print pieces | **inferred**: the index of the first whitespace-only piece wherever there is one (every such constructor in the corpus); otherwise the number of pieces, which holds for all but a few hundred. 0 and -1 both occur; neither was isolated |

### Patterns

```
decision [16]     number, context, startbit, size
  decision [16]   ... recursively
  decision_pair [9]  id = constructor index
    instruction_pattern [18] | context_pattern [10] | combine_pattern [19]
      pattern_block [7]  off, nbytes
        pattern_word [6]  mask, val
```

A `pattern_block` covers `nbytes` bytes starting `off` bytes into the
instruction. Each `pattern_word` is a 32-bit mask and value read **big-endian
from the instruction stream**, MSB first: bit 0 of the first word is the top
bit of the byte at `off`. `decision.startbit` uses the same numbering: absolute
over the stream, MSB first within each byte.

**Proved.** Little-endian 16-bit token, `op = (8,15)` at stream byte 1:
- four constructors with `op` 0..3 give a decision with `startbit` 14, `size` 2
  (where `op`'s low two bits land);
- `:add is op=0x01` gives `off=1 nbytes=1 mask=0xff000000 val=0x01000000`, so
  the word is anchored at `off`, not byte 0;
- `:nop is op=0 & rd=0 & rs=0` gives `off=0 nbytes=2 mask=0xffff0000 val=0`;
- a subtable fixing the top three bits of `rs` gives `mask=0xe0ff0000`.

### P-code templates

```
construct_tpl [21]   delay, section, labels
  null [11] | handle_tpl [30]      what it exports; always present, always first
  op_tpl [5]  code = p-code opcode
    null [11] | varnode_tpl [2]    the output
    varnode_tpl [2] ...            the inputs
```

A `varnode_tpl` always has exactly three children (space, offset, size); a
`handle_tpl` always has seven. Each child is one of:

| element | meaning | evidence (spec line) |
| --- | --- | --- |
| 1 `const_real` | a literal, in attribute 2 | |
| 3 `const_spaceid` | a space, in attribute 4 (value type 5) | |
| 4 `const_handle` | field `select` of operand `val`'s handle: 0 space, 1 offset, 2 size | |
| 31 `const_relative` | a label, by index | |
| 80 `const_inst_start` | the address of this instruction | `{ rd = inst_start; }` |
| 81 `const_inst_next` | the address after it | `{ rd = inst_next; }`, `goto inst_next + imm` |
| 82 `const_inst_next2` | the address after that | `{ rd = inst_next2; }` |
| 83 `const_curspace` | in a space slot, the space this instruction was decoded from | `{ goto inst_next; }` |
| 84 `const_curspace_size` | in a size slot, the width of an address in that space | the same |

**Proved: `code` is the standard p-code opcode number.**
`:add rd, rs { rd = rd + rs; }` gives code 19 (`INT_ADD`), output operand 0's
handle, inputs operands 0 and 1; `sext(imm:1)` 18 (`INT_SEXT`); `goto [t]` 6
(`BRANCHIND`); `myop(rd)` 9 (`CALLOTHER`); `goto <skip>` 5 (`CBRANCH`) with a
`const_relative` target. Codes 60 and 65 are not published opcodes; see the
open items.

**Proved (80-84).** 83 and 84 always pair around a code address: `goto`,
`call` and branch targets give `varnode_tpl(83, <offset>, 84)`, even
`goto 0x1234`. Narrowing the default space from 8 to 4 bytes leaves the bytes
identical, so 84 is symbolic. A data reference (`*[ram]:8 rd = rs`) writes a
literal space and size. Each occurs 2,067 times. 82 is in no shipped file; it
was found by writing a spec using `inst_next2`.

### The seven slots of a `handle_tpl`

| slot | meaning |
| --- | --- |
| 0 | space |
| 1 | size |
| 2 | pointer space, a literal 0 when the handle is static |
| 3 | offset, or pointer offset when it is dynamic |
| 4 | pointer size |
| 5 | space of the temporary holding the pointer |
| 6 | offset of that temporary |

**Proved** for 0, 1, 3: `export 0:1` and `export 1:1` differ only in slot 3.
**Inferred** for the rest from
`ixMem8: (IX+simm8) ... { ptr:2 = IX + simm8; export *:1 ptr; }`, which gives
`ram, 1, unique, 0x2900, 2, unique, 0x2a00`. A static export has zeroes in
2, 4, 5, 6. Unique offsets: see the open items.

## Pattern expressions

A disassembly action (a constructor's `[ ... ]` block) is written as a tree of
elements 47 to 61. Each was settled with one spec, one operator, one diff.

| id | operator | spec line that produces it |
| --- | --- | --- |
| 47 | bitwise and | `[ val = imm $and 4; ]` |
| 48 | divide | `[ val = imm / 4; ]` |
| 49 | left shift | `[ val = imm << 4; ]` |
| 50 | unary minus | `[ val = -imm; ]` |
| 51 | multiply | `[ val = imm * 4; ]` |
| 52 | bitwise not | `[ val = ~imm; ]` |
| 53 | bitwise or | `[ val = imm $or 4; ]` |
| 54 | add | `[ val = imm + 4; ]` |
| 55 | right shift | `[ val = imm >> 4; ]` |
| 56 | subtract | `[ val = imm - 4; ]` |
| 57 | bitwise xor | `[ val = imm $xor 4; ]` |
| 58 | a literal, in attribute 2 | `[ val = 7; ]` |
| 59 | `inst_next` | `[ val = inst_next + imm; ]` |
| 60 | `inst_next2` | `[ val = inst_next2 + imm; ]` |
| 61 | `inst_start` | `[ val = inst_start + imm; ]` |

**All proved.** 47-57 are alphabetical by operator name. Also proved:
- **Nothing is folded; operands are in source order.** `4 - imm` gives
  `56(58:4, operand)`, the mirror of `imm - 4`.
- **A negative literal is unary minus on a positive one.** `imm + -4` gives
  `54(operand, 50(58:4))`.
- **`$and`/`&`, `$or`/`|`, `$xor`/`^` compile identically** in a disassembly
  action.

Other leaves:
- A context field appears inline as element 29 (as in a context symbol body).
- A constructor operand appears as element 12, with `index`, `table`, `ct`
  naming which operand of which constructor of which table. Element 12 is also
  always the first child of an operand symbol's body.
- A named register is **not** a usable leaf: `[ val = r3 + imm; ]` compiles
  without warning to `58:0`. A global token field is rejected.

Only disassembly actions produce these; a constraint like `imm=(op $and 3)` is
folded into mask/value bits. 60 is in no shipped file; it was found by writing one.

## Context changes and `globalset`

A constructor's context records come after its print pieces, before its p-code.

**Element 32, context assignment** (`[ field = expr; ]`): `word` (52), the
32-bit word of the context register holding the field; `shift` (29), right
shift to the field; `mask` (8), the field's bits; exactly one child, the value's
pattern expression. 13,609 in the corpus, all that shape.

**Element 79, `globalset`** (`globalset(address, field);`; 24 KB, previously the
largest uninterpreted region): no children, four attributes:

| attribute | meaning | evidence |
| --- | --- | --- |
| 3 | symbol id of the address argument | **proved**: `inst_start` gives 1, `inst_next` 2, `inst_next2` 3, an operand gives that operand's symbol id |
| 20 | which 32-bit word of the context register | **proved**: a field at bits (32,63) of an 8-byte context register gives 1, every field in the first word gives 0 |
| 8 | mask of the field being published | **proved**: `test=(0,0)` gives `0x80000000`, `cfld=(1,4)` gives `0x78000000`, matching the sibling element 32 exactly |
| 50 | flow | **proved**: declaring the field `noflow` is the only edit that clears it, and the four `globalset`s in ARM are all of `LRset`, which is `noflow` |

## Operand numbering

An operand has two different numbers:
- **Symbol ids** of a constructor's operands are assigned in *display* order.
- Every **index** in the file is a position in the constructor's `operands`
  list (element 15), which is in *resolution* order: the order a decoder must
  compute them, which differs when a disassembly action derives one operand
  from another.

**Proved.** In `skel.slaspec`, `ixMem8: (IX-val) is IX & simm8 & sign8=1
[ val = -simm8; ]`: headers are `IX` = 63, `val` = 64, `simm8` = 65 (display
order, pattern-only `simm8` last). The operand list is `15:63, 15:65, 15:64`
(resolution order: `val` needs `simm8`). Body 64 (`val`) carries index 2, body
65 (`simm8`) index 1. Print pieces use indices: `IX` then `val` are `17:0` and
`17:2`.

Attribute 18 of an operand body is **how many instruction bytes the operand's
own bits occupy**: the width of the token a field is cut from, the shortest
match of a subtable, and **zero** for a fixed register, a context field, or a
computed value. **Proved** by the same constructor: `IX` (register) 0, `val`
(computed) 0, `simm8` (eight-bit field) 1.

## What is still not established

The element tree is fully named. Open items:

| what | where | what is missing |
| --- | --- | --- |
| attribute 19 | operand symbol body | the operand an offset is measured from, with -1 for the start of the instruction. Consistent with the front end's own model, not isolated |
| attribute 27 | constructor | where the mnemonic ends among the print pieces; see [Constructors](#constructors) |
| attribute 7 | operand symbol body | a boolean on 2,992 of 336,390 operands. **Inferred**: in `skel.slaspec` it is set on exactly the six operands whose subtable is a jump destination, `Addr16` or `RelAddr8`, so it looks like "this operand is a code address". It cannot be derived from the pattern alone, only from what the semantic body does with the operand |
| attribute 28 | `const_handle` | present on 67,414 of 1,071,955 |
| attributes 38, 39, 40 | the root element | 38 on thirteen files, 39 and 40 on one |
| the unique space allocation | p-code templates | offsets are multiples of 0x100 and `uniqbase` is one past the last, but what decides how many a constructor takes is not known |
| opcodes 60 and 65 | p-code templates | template-only operations. 60 appears once per subtable operand with the operand index as its input, and 65 at a local label, which is what `BUILD` and `LABEL` would look like, but neither was isolated |

All are carried through unchanged, so the rebuild is still byte exact.

**The `.sla` does not record how a field prints**: `signed hex` and
`signed dec` compile identically (bar the source file name), so a `.sla`
decoder prints hex. 9 of 152 specs use `dec`; not AArch64, x86-64 or RISC-V.

## Measured coverage

From `cargo test --release -p nocompiler-sla`, over the 137 shipped files plus
the committed fixtures. "Interpreted" counts the bytes of every element whose
meaning is established (its own tags, ids and attribute values, excluding
children); summed over the tree this equals the payload length exactly.

| measure | before the nine experiments | now |
| --- | --- | --- |
| files read | 140 | 140 |
| decompressed payload | 95,576,250 bytes | 95,576,250 bytes |
| interpreted | 95,483,898 bytes, 99.90% | 95,576,250 bytes, 100.00% |
| kept as raw nodes | 92,352 bytes | 0 bytes |
| least covered file | `PIC/pic16.sla`, 99.36% | every file, 100.00% |

The former 92 KB was the pattern expressions, `globalset` and template leaves.
The test also checks, per file, that all referenced symbol ids and space
indices resolve, every symbol has a header, declared counts match, and byte
ranges lie inside the payload. All 140 pass.

## Writing one

`crates/nocompiler-sla/src/encode.rs` writes the tag stream, `src/emit.rs`
decides the tree, `src/deflate.rs` compresses. Gates in `tests/writer.rs`:

| gate | result |
| --- | --- |
| decode every shipped `.sla`, encode the tree straight back | 140/140 payloads byte for byte, 95,576,250 bytes |
| read every shipped `.sla` into the structured model, rebuild the tree from the model, encode | 140/140 files byte for byte |
| our own inflater reads what our deflater writes | every file, both block strategies |
| python's zlib reads what our deflater writes | every stream offered |

Row two shows the model holds everything the file did. What a writer must get
right that a reader never notices:

* **The value type is part of the field.** A varnode's offset is unsigned
  (type 4) and its size signed (type 2). Operand attribute 19 is type 3 for -1
  and type 2 otherwise; attribute 7 is a boolean. These were read off the
  corpus per `(element, attribute)` pair; no rule derives them.
* **Attribute order is fixed per element.** A constructor writes parent, 27,
  length, source, line (all 130,696 in the corpus). An operand writes id, then
  `subsym` if present, then off, 19, 18, then 7 if present, then index.
* **An absent element is not an empty one.** A decision pair holds a
  `context_pattern`, an `instruction_pattern`, or a `combine_pattern` wrapping
  both; no context half and an empty context half are different files.
* **A `construct_tpl` always writes its export slot first**: a `handle_tpl` if
  the constructor exports, else an explicit `null`, even with no p-code. All
  128,421 in the corpus have it.

Open choices, matched to the shipped files: ids below 32 use the short tag,
others the fewest chunks; integers use the fewest chunks (zero is a bare type
byte). A space with word size one omits attribute 43.

### The compressor

`src/deflate.rs` (no dependency, like `inflate.rs`): LZ77 with a hash chain,
fixed Huffman tables of RFC 1951 section 3.2.6, no dynamic tables. Cost: all
140 files rewrite to 14,065,307 bytes vs 12,233,121 from the reference
compiler's zlib (1.15x). Stored blocks serve as a control to separate
compressor from encoder bugs. zlib's bit stream is not reproduced; `.sla` files
are compared after decompression.

### Compiling a `.slaspec`

`crates/nocompiler-sla/tests/sleighc/` compiles a `nocompiler-sleigh` spec to
the model and writes it. It is in the test harness because a planned (not
made) change would have `nocompiler-sleigh` depend on `nocompiler-sla`, and
cargo refuses that cycle; moving it later is a file move.

All 152 `.slaspec` parse, compile and read back with zero inconsistencies and
a model matching the front end: 131,727 constructors, 13,633 context
assignments, 5,225 computed operands, 1,323 `globalset`s. It writes no p-code
(needs the unique allocation rule and template-only opcodes).

#### Four things the reference compiler does that the source does not say

* **An unreferenced table is dropped.** `ADDR8` in `6502.slaspec` is named by
  no operand. The reference warns "Unreferenced table", omits the table and its
  constructor, and every later symbol id shifts down by two. 402 tables in the
  corpus are in that position.
* **An `attach` over a context field replaces the context symbol.** After
  `attach variables [ cc ] [ ... ]` the reference refuses `cc` as a context
  block lvalue and in `globalset`, calling it a `varnodelist_symbol`. The
  symbol written is the family symbol, with the context field (element 29)
  inline where a token field would be. Hence the 131 context-backed
  `attach variables` bodies.
* **A constraint between two fields is enumerated.** `Rn=Rm` is not a bit test
  and has no encoding, so the reference writes one alternative per shared value:
  `:same is op=0x30 & rd=rs` with two four-bit fields gives a decision with
  `number` 17 (sixteen for that constructor, one for its sibling).
* **A computed operand carries its computation.** `[ val = -imm; ]` writes
  `12(...)` and then `50(12(...))` in `val`'s own symbol body, not on the
  constructor. A context assignment is the opposite: element 32 on the
  constructor.

#### Where it still differs, and why

* **The decision tree.** We write one flat node per subtable, pairs tried in
  order; the reference splits on a run of bits it picks per subtable. Both are
  correct; only one is the reference's bytes.
* **`length` under an ellipsis.** For `:ADC OP1 is (cc=1 & aaa=3) ... & OP1`
  the reference writes 1, we write 2. `;` agrees (own one-byte token plus a
  one-byte subtable gives 2 in both). So the reference counts the constructor's
  own bits plus what `;` places after them, and `... &` takes the wider of the
  two rather than the sum. The front end's `PatternAlt::length` sums.
* **`define pcodeop` ids** are numbered together rather than at the point of
  declaration, because the front end does not record where one was declared.

#### The byte comparison

152 languages compiled both ways, diffed after decompression:

| measure | count |
| --- | --- |
| payload byte for byte | 2 |
| same number of spaces | 150 |
| same register table | 147 |
| same symbol count | 145 |
| same constructor count | 148 |

The two exact matches have only `unimpl` constructors. Our payload is 43% of
the reference's; the other 57% is p-code.

#### Decoding with what we wrote

`nocompiler-sleigh`'s decode engine has zero disagreements with objdump on
AArch64, x86-64 and RISC-V. `crates/nocompiler-sla/tests/slaload/` rebuilds a
decodable model from a compiled file, so the same bytes are decoded twice: from
the parsed spec, and through a `.sla` we wrote and read back. Over 20,000
pseudo-random encodings each:

| language | agree | differ |
| --- | --- | --- |
| AArch64 | 19,992 | 8 |
| RISC-V | 20,000 | 0 |
| x86-64 | 20,000 | 0 |

The eight are AArch64 alias constructors such as `cinv`, with pattern
`Rn=Rm & (Rn!=0x1f) & (b_15=0 | b_14=0 | b_13=0)`. The equality is enumerated
but the inequality and disjunction are not, so the written pattern over-matches
and the alias wins an encoding belonging to `csinv`. This is a wrong decode;
the test asserts 8 as a ceiling.

## Reproducing any of this

```
ghidra/support/sleigh some.slaspec some.sla
```

Change one line, recompile, diff the decoded trees. The tests skip (report and return) when no Ghidra tree is found.
`tests/compile.rs` looks at `$NOCOMPILER_GHIDRA_DIR`,
`~/.local/share/ghidra-cli/ghidra`, `~/ghidra`, `~/Ref/ghidra` and
`/opt/ghidra`; `tests/corpus.rs` and `tests/writer.rs` look at
`$NOCOMPILER_SLA_DIR`, `~/.local/share/ghidra-cli/ghidra`, `~/ghidra` and
`/opt/ghidra`.
