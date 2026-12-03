# The `.sla` format

A `.sla` is a SLEIGH language definition compiled by Ghidra's `support/sleigh`. The layout is not
published. Everything below was found by changing one line of a spec, recompiling and diffing the
output. Each fact is **proved** (isolated by such an edit) unless it is marked *inferred*, meaning
it fits every file in the corpus but was not isolated. Element and attribute names are ours.

The corpus is the 137 `.sla` files shipped with Ghidra 12.1.3 (95 MB decompressed) and the 152
`.slaspec` sources. `crates/nocompiler-sla/tests/data/` holds three committed experiments, so the
tests do not need Ghidra.

## Container

```
offset  size  content
0       3     "sla"
3       1     format version (4 in every file; refuse others)
4       ..    zlib stream (RFC 1950)
```

`src/inflate.rs` and `src/deflate.rs` implement zlib without dependencies. The deflater uses only
fixed Huffman tables, so its output is 1.15× the size of zlib's. Files are compared after
decompression.

## Tag stream

The payload is a byte stream that encodes one element tree with numbered attributes.

| Tag bits 7-5 | Kind | Id |
| --- | --- | --- |
| `010` / `011` | element start | low 5 bits / following chunks |
| `100` / `101` | element end | low 5 bits / following chunks |
| `110` / `111` | attribute | low 5 bits / following chunks |

In the extended forms the low four bits hold the number of following bytes minus one. Each
following byte has its top bit set and carries seven bits, most significant first. `60 a1` starts
element `0x21`.

Each attribute tag is followed by exactly one value byte: the type is in the high nibble and the
count in the low nibble.

| Type | Meaning | Payload |
| --- | --- | --- |
| 1 | boolean | none; the low nibble holds the value |
| 2 | signed integer, ≥ 0 | `count` seven-bit chunks |
| 3 | signed integer, < 0 | magnitude in `count` chunks (*inferred*; seen only as -1) |
| 4 | unsigned integer | `count` chunks |
| 5 | address space | space index in `count` chunks |
| 7 | string | byte length in `count` chunks, then the bytes |

An integer can be up to ten chunks (70 bits) long. Element ids run from 1 to 84 and attribute ids
from 2 to 55.

## Element tree

Ids are in brackets.

```
sleigh [33]          34 version, 35 bigendian, 36 align, 37 uniqbase (inferred)
  sourcefiles [35]
    sourcefile [36]  name, index
  spaces [34]        defaultspace
    space_other [45] | space_unique [46] | space [37]
                     name, index, bigendian, delay, size, wordsize, physical
  symbol_table [38]  scopesize, symbolsize
    scope [22]       id, parent          (all scopes)
    <header> ...     name, id, scope     (one per symbol)
    <body>   ...                         (one per symbol, same order)
```

Space index 0 never appears. Index 1 is `OTHER`, 2 is `unique`, and the spec's own spaces follow.
For every symbol kind the body element id is one less than the header id:

| Body | Header | Symbol |
| --- | --- | --- |
| 13 | 14 | constructor operand |
| 23 | 24 | varnode (register): `space` (type 5), `off`, `size` |
| 25 | 26 | `define pcodeop` (*inferred*) |
| 39 | 40 | value (token field used as a number) |
| 41 | 42 | context field |
| 43 | 44 | `inst_next` |
| 64 | 65 | `attach names` (*inferred*) |
| 67 | 68 | `inst_next2` |
| 69 | 70 | `inst_start` |
| 71 | 72 | subtable |
| 73 | 74 | `attach values` (*inferred*) |
| 76 | 77 | `attach variables` |

The value, name, valuemap and `attach variables` bodies read either a token field (27) or a context
field (29). A `name` entry (66) can lack its name attribute; that is a hole, not an empty string.

**Token field (27):** 35 `bigendian`, 31 `signbit`, 14 `startbit`, 30 `endbit`, 33 `startbyte`,
32 `endbyte`, 29 `shift`. A context field (29) has the same attributes without endianness.

**Operand body (13):** two numbering schemes apply. Symbol ids follow *display* order. Every index
in the file is a position in the constructor's operand list (15), which follows *resolution*
order. Attribute 18 is the number of instruction bytes the operand's own bits occupy (0 for
registers, context and computed values). Element 12 (`index`, `table`, `ct`) is always the first
child.

## Constructors (20)

Children, in order:

1. one `constructor_operand` (15) per operand;
2. the display, as alternating `print_literal` (8) and `print_operand` (17) pieces. A literal is a
   single run of either whitespace or non-whitespace;
3. context records (32, 79);
4. one `construct_tpl` (21) per p-code section.

Attributes: 22 `parent` (subtable symbol id; 0 for `instruction`), 25 `source` (index into
`sourcefiles`), 24 `line`, 26 `length` (bytes), 27 the end of the mnemonic among the print pieces
(*inferred*).

## Patterns

```
decision [16]        number, context, startbit, size
  decision [16] ...
  decision_pair [9]  id = constructor index
    instruction_pattern [18] | context_pattern [10] | combine_pattern [19]
      pattern_block [7]  off, nbytes
        pattern_word [6] mask, val
```

Each `pattern_word` is a 32-bit mask and value read big-endian from the instruction stream,
starting at byte `off`. `decision.startbit` uses the same MSB-first numbering, counted over the
whole stream.

## P-code templates

```
construct_tpl [21]   delay, section, labels
  null [11] | handle_tpl [30]     export; always present and always first
  op_tpl [5]          code = standard p-code opcode
    null [11] | varnode_tpl [2]   output
    varnode_tpl [2] ...           inputs
```

A `varnode_tpl` has three children (space, offset, size). A `handle_tpl` has seven: space, size,
pointer space, offset or pointer offset, pointer size, temp space, temp offset. Slots 2 and 4-6 are
*inferred*. The children are:

| Element | Meaning |
| --- | --- |
| 1 `const_real` | literal in attribute 2 |
| 3 `const_spaceid` | space in attribute 4 |
| 4 `const_handle` | field `select` (0 space, 1 offset, 2 size) of operand `val` |
| 31 `const_relative` | label index |
| 80 / 81 / 82 | `inst_start` / `inst_next` / `inst_next2` |
| 83 / 84 | current space / its address size; always used together for code addresses |

## Pattern expressions

Disassembly actions (`[ ... ]`) are trees. Operands keep source order and nothing is folded.

| Id | Operator | Id | Operator |
| --- | --- | --- | --- |
| 47 | and | 54 | add |
| 48 | divide | 55 | right shift |
| 49 | left shift | 56 | subtract |
| 50 | negate | 57 | xor |
| 51 | multiply | 58 | literal (attr 2) |
| 52 | not | 59 / 60 / 61 | `inst_next` / `inst_next2` / `inst_start` |
| 53 | or | | |

A leaf is a context field (29) or a constructor operand (12). A negative literal is written as 50
applied to a positive literal.

**Context assignment (32):** 52 `word`, 29 `shift`, 8 `mask`, and one child holding the value
expression.
**`globalset` (79):** 3 address symbol id, 20 context word, 8 mask, 50 flow (cleared by `noflow`).

## Open items

These are carried through unchanged, so a rebuilt file is still byte-exact.

| What | Where | Best guess |
| --- | --- | --- |
| attribute 19 | operand body | the operand an offset is measured from; -1 means instruction start |
| attribute 7 | operand body | "is a code address" |
| attribute 28 | `const_handle` | unknown |
| attributes 38-40 | root | unknown |
| unique space allocation | templates | offsets are multiples of 0x100, but the per-constructor count is unknown |
| opcodes 60, 65 | templates | probably `BUILD` and `LABEL` |

A `.sla` does not record how a field prints (`hex` and `dec` compile to the same bytes), so a
decoder always prints hex.

## Writing

`src/encode.rs` writes tags, `src/emit.rs` builds the tree and `src/deflate.rs` compresses. The
gates in `tests/writer.rs` decode, re-encode and rebuild all 140 corpus files from the model, byte
for byte. A writer must also get these right:

- The value type belongs to the field. For example, a varnode offset is type 4 and its size is
  type 2.
- Attribute order is fixed per element.
- An absent child is different from an empty one, and `construct_tpl` always writes its export
  slot.
- Ids below 32 use the short tag, and integers use the fewest chunks.

`tests/sleighc/` compiles `.slaspec` sources into the model. All 152 compile; no p-code is written
yet. Behaviour that matches the reference compiler:

- An unreferenced table is dropped, and later symbol ids shift.
- `attach` over a context field turns the context symbol into a varnodelist symbol.
- A field-equality constraint (`rd=rs`) is enumerated into one alternative per value.
- A computed operand stores its expression in its own symbol body.

Known differences: a flat decision tree, `length` under `...`, and `pcodeop` numbering. Decoding
20,000 random encodings through a `.sla` written by this compiler: RISC-V and x86-64 agree
completely. AArch64 has 8 disagreements, all alias constructors with an inequality or disjunction
constraint. The test enforces 8 as a ceiling.

## Reproducing

```
ghidra/support/sleigh some.slaspec some.sla
```

The tests look for Ghidra in `$NOCOMPILER_GHIDRA_DIR` / `$NOCOMPILER_SLA_DIR`,
`~/.local/share/ghidra-cli/ghidra`, `~/ghidra` and `/opt/ghidra`, and skip when none is found.
