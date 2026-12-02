#!/usr/bin/env python3
"""Turn `llvm-objdump -d -r` output of one AArch64 function into an assembler file that
re-assembles to the same bytes (the AArch64 counterpart of scripts/musl-trial/skeleton.py).
Branch targets become labels `.Lo<offset>`; a branch with R_AARCH64_CALL26/JUMP26 is written as
`bl sym`/`b sym`; adrp/add/ldr/str with R_AARCH64_ADR_PREL_PG_HI21 / *_ABS_LO12_NC are written
with `sym` / `:lo12:sym`. Every line carries `// <offset>: <encoding>` so the text is tied to the
binary. Annotations are added by hand as `#:` lines afterwards.
A reference to a local data section (`.rodata.X`, `.data.X`, `.bss.X`, as clang writes statics) is
written through a label `X` (dots made `_`) defined in a copy of that section after the function,
with the object's bytes, so the checker sees a data symbol and the relocation stays section+0.
Usage: skeleton.py NAME.dis SYMBOL NAME.o > NAME.s"""
import re, subprocess, sys

dis, sym, obj = sys.argv[1], sys.argv[2], sys.argv[3]
insns, relocs = [], {}
insec = infn = False
for line in open(dis):
    if line.startswith('Disassembly of section'):
        insec = line.strip() == f'Disassembly of section .text.{sym}:'
        infn = False
        continue
    if not insec: continue
    m = re.match(r'^[0-9a-f]+ <(\S+)>:', line)
    if m:
        infn = True; continue   # the section's symbol or an alias of it (memrchr for __memrchr)
    if not infn: continue
    m = re.match(r'\s+([0-9a-f]+):\s+([0-9a-f]{8})\s+(\S+)\s*(.*)$', line)
    if m:
        insns.append([int(m[1], 16), m[2], m[3], m[4].strip()]); continue
    m = re.match(r'\s+([0-9a-f]+):\s+(R_AARCH64_\w+)\s+(\S+)', line)
    if m: relocs[int(m[1], 16)] = (m[2], m[3])

def target(ops):
    m = re.search(r'0x([0-9a-f]+) <', ops)
    return int(m[1], 16) if m else None

targets = {t for off, _, _, ops in insns if off not in relocs for t in [target(ops)] if t is not None}

data = {}   # section name -> label
def sym_of(s):
    m = re.match(r'^\.(rodata|data|bss)\.([\w.]+)$', s)
    if not m: return s   # a global symbol (or symbol+offset): kept as is
    data[s] = m[2].replace('.', '_')
    return data[s]

def section_bytes(sec):
    return list(subprocess.run(['llvm-objcopy', '-O', 'binary', f'--only-section={sec}', obj, '-'],
                               capture_output=True, check=True).stdout)

def section_info(sec):
    out = subprocess.run(['llvm-readelf', '-S', '--wide', obj], capture_output=True, text=True).stdout
    for l in out.splitlines():
        f = l.replace('[ ', '[').split()
        if len(f) > 6 and f[1] == sec:
            return f[2], int(f[5], 16), int(f[-1])   # type, size, alignment
    sys.exit(f'{sec}: no such section in {obj}')

out = []
for off, enc, mn, ops in insns:
    if off in targets:
        out.append(f'.Lo{off:x}:')
    r = relocs.get(off)
    if r:
        kind, s = r
        s = sym_of(s)
        if kind in ('R_AARCH64_CALL26', 'R_AARCH64_JUMP26'):
            text = f'{mn}\t{s}'
        elif kind == 'R_AARCH64_ADR_PREL_PG_HI21':
            text = f'{mn}\t{ops.split(",")[0]}, {s}'
        elif kind == 'R_AARCH64_ADD_ABS_LO12_NC':
            a = [x.strip() for x in ops.split(',')]
            text = f'{mn}\t{a[0]}, {a[1]}, :lo12:{s}'
        elif re.match(r'R_AARCH64_LDST\d+_ABS_LO12_NC', kind):
            text = re.sub(r'\[(\w+)(?:, #\d+)?\]', lambda m: f'[{m[1]}, :lo12:{s}]', f'{mn}\t{ops}')
        else:
            sys.exit(f'{off:#x}: unhandled relocation {kind}')
    else:
        t = target(ops)
        if t is not None:
            ops = re.sub(r'0x[0-9a-f]+ <[^>]*>', f'.Lo{t:x}', ops)
        text = f'{mn}\t{ops}' if ops else mn
    out.append(f'\t{text:<40}// {off:x}: {enc}')

print(f'\t.section .text.{sym},"ax",@progbits')
print(f'\t.globl {sym}')
print('\t.p2align 2')
print(f'\t.type {sym},@function')
print(f'{sym}:')
print('\n'.join(out))
print(f'\t.size {sym}, .-{sym}')
for sec, lab in data.items():
    ty, size, align = section_info(sec)
    nobits = ty == 'NOBITS'
    flags = '"a",@progbits' if sec.startswith('.rodata') else ('"aw",@nobits' if nobits else '"aw",@progbits')
    print(f'\t.section {sec},{flags}')
    print(f'\t.p2align {max(align, 1).bit_length() - 1}')
    print(f'\t.type {lab},@object')
    print(f'{lab}:')
    if nobits:
        print(f'\t.zero {size}')
    else:
        bs = section_bytes(sec)
        for i in range(0, len(bs), 16):
            print('\t.byte ' + ', '.join(str(b) for b in bs[i:i+16]))
    print(f'\t.size {lab}, {size}')
