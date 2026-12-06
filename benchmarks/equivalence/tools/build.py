"""Assemble and link a corpus .s (or compile a .c) the way the checker's driver does
(crates/nocompiler-rel/src/prove.rs: clang + ld.lld, no relaxation), and read back the code words
and function symbols."""

import os
import re
import subprocess
import tempfile

CLANG = os.environ.get("CLANG", "clang")
LLD = os.environ.get("LD_LLD", "ld.lld")
FLAGS = {
    "rv64": ["--target=riscv64-unknown-elf", "-march=rv64im_zba_zbb", "-mabi=lp64", "-mno-relax"],
    "a64": ["--target=aarch64-unknown-elf", "-march=armv8.2-a+dotprod+crc"],
}
TEXT = 0x10000


def run(cmd, **kw):
    r = subprocess.run(cmd, capture_output=True, text=True, **kw)
    if r.returncode:
        raise RuntimeError("%s failed:\n%s%s" % (" ".join(cmd), r.stdout, r.stderr))
    return r.stdout


class Image:
    def __init__(self, code, syms, data):
        self.code = code  # addr -> word
        self.syms = syms  # name -> (addr, size)
        self.data = data  # [(addr, bytes)] of the other allocated sections (read-only data)

    def entry(self, fn):
        return self.syms[fn][0]

    def words(self, fn):
        a, n = self.syms[fn]
        return [self.code[a + i] for i in range(0, n, 4)]


def link(src, isa):
    """src: path of a .s file. Returns an Image of its .text."""
    with tempfile.TemporaryDirectory() as d:
        o, elf, binf = (os.path.join(d, x) for x in ("a.o", "a.elf", "a.bin"))
        run([CLANG] + FLAGS[isa] + ["-c", src, "-o", o])
        run([LLD, "-Ttext=%#x" % TEXT, "--unresolved-symbols=ignore-all", "-e", "0",
             "--no-relax", o, "-o", elf])
        run(["llvm-objcopy", "-O", "binary", "--only-section=.text", elf, binf])
        data = open(binf, "rb").read()
        hdr = run(["llvm-readelf", "-S", elf])
        m = re.search(r"\.text\s+PROGBITS\s+([0-9a-f]+)", hdr)
        base = int(m.group(1), 16)
        code = {base + i: int.from_bytes(data[i:i + 4], "little") for i in range(0, len(data) - 3, 4)}
        syms = {}
        for line in run(["llvm-nm", "--print-size", "--defined-only", elf]).splitlines():
            p = line.split()
            if len(p) == 4 and p[2] in "Tt":
                syms[p[3]] = (int(p[0], 16), int(p[1], 16))
            elif len(p) == 3 and p[1] in "Tt":
                syms.setdefault(p[2], (int(p[0], 16), 0))
        data = []
        for m in re.finditer(r"\]\s+(\.\S+)\s+PROGBITS\s+([0-9a-f]+)\s+[0-9a-f]+\s+([0-9a-f]+)\s+\S+\s+(\S+)", hdr):
            name, addr, size, flags = m.group(1), int(m.group(2), 16), int(m.group(3), 16), m.group(4)
            if name != ".text" and "A" in flags and size:
                sec = os.path.join(d, "sec.bin")
                run(["llvm-objcopy", "-O", "binary", "--only-section=" + name, elf, sec])
                data.append((addr, open(sec, "rb").read()))
        return Image(code, syms, data)


def compile_c(src, isa, out, opt="-O2", extra=()):
    """Compile C to assembly (for generated corpus files)."""
    run([CLANG] + FLAGS[isa] + [opt, "-S", "-fno-asynchronous-unwind-tables", "-ffreestanding",
                                "-fno-stack-protector"] + list(extra) + [src, "-o", out])
