> Background notes on the x86-64 instruction encoding, not a description of nocompiler's decoder (that is
> crates/nocompiler-arch/src/x86). Note added 2026-11-23 (round 9 freeze).

## Opcode and operand

The opcode is the instruction type; the operands are its targets.

```
Opcode   Operand
   add    eax, 0x01
```

Each operand form has an encoding, called Op/En:

| Op/En | Operand 1        | Operand 2         | Operand 3 | Operand 4 |
|-------|------------------|-------------------|-----------|-----------|
| RM    | r(8,16,32,64)    | r/m(8,16,32,64)   | N/A       | N/A       |
| MR    | r/m(8,16,32,64)  | r(8,16,32,64)     | N/A       | N/A       |
| MI    | r/m(8,16,32,64)  | imm(8,16,32,64)   | N/A       | N/A       |
| I     | AL/AX/EAX/RAX    | imm(8,16,32,64)   | N/A       | N/A       |

`imm` is an immediate, `r` a register, `r/m` an addressing mode given by the ModR/M and SIB bytes. The full
list is at [felixcloutier.com/x86](https://www.felixcloutier.com/x86/).

## Instruction format

```
|prefix | REX prefix  |     opcode      |   ModR/M    |   SIB       |     address offset     |      immediate         |
|------ |-------------|------------------|-------------|-------------|------------------------|------------------------|
|       | 0 or 1 byte | 1, 2, or 3 bytes | 0 or 1 byte | 0 or 1 byte | 0, 1, 2, or 4 bytes | 0, 1, 2, 4, or 8 bytes (8 only for `mov r64, imm64`) |
```

### Prefix

- Instruction prefixes change the behaviour of the next instruction: `REP` repeats a string operation;
  `LOCK` makes a memory instruction such as `ADD` or `XOR` atomic.
- The operand-size prefix `0x66` makes the operand size 16 bits.

### Opcode

The mnemonic and operand types come from the prefix, the opcode, and the ModR/M reg field:

```
   Prefix    |  Opcode |  reg |   Instruction
-------------|---------|------|-----------------
     -       |  0x81   |  0   | ADD r/m32, imm32
     -       |  0x81   |  5   | SUB r/m32, imm32
   REX.W     |  0x81   |  0   | ADD r/m64, imm32
```

### REX prefix

Extends the ModR/M and SIB fields, sets the operand size, and reaches r8-r15.

```
bit   |7|6|5|4|3|2|1|0|
------|-|-|-|-|-|-|-|-|
field |0|1|0|0|W|R|X|B|
```

```
Field Name | Bit Position |
-----------|--------------|-----------------------------------------
           |    7 - 4     | Indicates a REX prefix when set to 0100
      W    |        3     | 0 = default operand size, 1 = 64-bit operand size
      R    |        2     | Extends the ModR/M reg field
      X    |        1     | Extends the SIB index field
      B    |        0     | Extends the ModR/M r/m field, SIB base, or opcode reg field
```

### ModR/M (Mode Register Memory)

```
 bit   |7|6|5|4|3|2|1|0|
-------|---|-----|-----|
 field |mod| reg | r/m |
-------|---|-----|-----|
 rex   |   |  r  |  b  |
```

**reg** names the operand register; REX.R selects r8-r15.

| reg | Register (rex.r = 0) | Register (rex.r = 1) |
| --- | --- | --- |
| 000 | RAX | R8  |
| 001 | RCX | R9  |
| 010 | RDX | R10 |
| 011 | RBX | R11 |
| 100 | RSP | R12 |
| 101 | RBP | R13 |
| 110 | RSI | R14 |
| 111 | RDI | R15 |

**mod and r/m** (with REX.B) give the addressing mode. `mod = 11` is a register operand; anything else is a
memory address. `mod = 00, r/m = 101` is RIP-relative, which is what makes position-independent code work.
Each cell reads `rex.b = 0 / rex.b = 1`:

| r/m | mod 00 | mod 01 | mod 10 | mod 11 |
|-----|--------|--------|--------|--------|
| 000 | [RAX] / [R8]   | [RAX + disp8] / [R8 + disp8]   | [RAX + disp32] / [R8 + disp32]   | RAX / R8  |
| 001 | [RCX] / [R9]   | [RCX + disp8] / [R9 + disp8]   | [RCX + disp32] / [R9 + disp32]   | RCX / R9  |
| 010 | [RDX] / [R10]  | [RDX + disp8] / [R10 + disp8]  | [RDX + disp32] / [R10 + disp32]  | RDX / R10 |
| 011 | [RBX] / [R11]  | [RBX + disp8] / [R11 + disp8]  | [RBX + disp32] / [R11 + disp32]  | RBX / R11 |
| 100 | [SIB]          | [SIB + disp8]                  | [SIB + disp32]                   | RSP / R12 |
| 101 | [RIP + disp32] | [RBP + disp8] / [R13 + disp8]  | [RBP + disp32] / [R13 + disp32]  | RBP / R13 |
| 110 | [RSI] / [R14]  | [RSI + disp8] / [R14 + disp8]  | [RSI + disp32] / [R14 + disp32]  | RSI / R14 |
| 111 | [RDI] / [R15]  | [RDI + disp8] / [R15 + disp8]  | [RDI + disp32] / [R15 + disp32]  | RDI / R15 |

### SIB (Scale Index Base)

```
|  bit  | 7 | 6 | 5 | 4 | 3 | 2 | 1 | 0 |
|-------|---|---|---|---|---|---|---|---|
| field | scale |   index   |   base    |
|-------|-------|-----------|-----------|
```

When ModR/M selects SIB, the address is `base + index * scale + displacement` (for example: array start,
element index, element size).

**base** and **index** use the same numbering as the reg table above, with REX.B extending base and REX.X
extending index. The exceptions:

| field | value | rex bit = 0 | rex bit = 1 |
|-------|-------|-------------|-------------|
| base  | 101, mod 00 | disp32 (no base) | disp32 (no base) |
| base  | 101, mod 01 | RBP + disp8  | R13 + disp8  |
| base  | 101, mod 10 | RBP + disp32 | R13 + disp32 |
| index | 100   | none (RSP is never an index) | R12 |

**scale**:

|scale|multiplier|
|-----|----|
|00 | 1 |
|01 | 2 |
|10 | 4 |
|11 | 8 |

## Decoding an instruction

A decoder walks the bytes in this order:

```
1. If the current byte matches a byte of prefix instructions -> a prefix instruction exists & move forward one byte
2. If the current byte is 0x66 -> an operand-size prefix exists & move forward one byte
3. If the first 4 bits are 0b0100 -> the current byte is a REX prefix & move forward one byte
4.a: If the current byte is part of a multi-byte instruction -> if the first two bytes match a known opcode, move forward two bytes; otherwise, move forward one byte
4.b: If the current byte is not part of a multi-byte instruction -> the current byte is an opcode & move forward one byte
5. If the opcode requires the ModR/M byte's reg field to determine the mnemonic (instruction type), interpret the current byte as the ModR/M byte to determine the mnemonic.
6. If a prefix instruction was found, determine its type considering the mnemonic (e.g., if the prefix byte is 0xF2 and the mnemonic is a control flow instruction, it is `bnd`; if it is a string instruction, it is `repne`)
7. Determine the operand types from the combination of prefix, mnemonic, and opcode
8. If the operands require a ModR/M byte, the current byte is the ModR/M byte & move forward one byte
9. If the ModR/M byte specifies an SIB byte, the current byte is the SIB byte & move forward one byte
10.a: If the ModR/M byte specifies an 8-bit displacement (disp8), the current byte is the displacement & move forward one byte
10.b: If the ModR/M byte specifies a 32-bit displacement (disp32), the first four bytes are the displacement & move forward four bytes
10.c: Decode the endianness and complement representation of the displacement obtained in steps 10.a or 10.b
11. Using the decoded operand types, ModR/M byte, SIB byte, and displacement, determine the specific values of the operands. If the operands include an immediate value, move forward according to its size.
```

### Examples

`0x8b, 0x88, 0x00, 0x01, 0x00, 0x00` is `mov ecx, [rax + 0x00000100]`:

```
1. 0x8b - Opcode for mov r32, r/m32 (Op/En RM, needs ModR/M)
2. 0x88 - ModR/M: mod = 10 (memory, disp32), reg = 001 (ecx), r/m = 000 (rax)
3. 0x00, 0x01, 0x00, 0x00 - disp32 0x00000100
```

`0x41, 0x01, 0x04, 0x91` is `add [r9 + rdx * 4], eax`:

```
1. 0x41 - REX: W = 0, R = 0, X = 0, B = 1
2. 0x01 - Opcode for add r/m32, r32
3. 0x04 - ModR/M: mod = 00 (no displacement), reg = 000 (eax), r/m = 100 (SIB follows)
4. 0x91 - SIB: scale = 10 (x4), index = 010 (rdx), base = 001 (r9, via REX.B)
```
