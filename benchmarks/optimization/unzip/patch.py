"""Patch a crc32 rewrite in place into a linked AArch64 unzip ELF.

Usage: python3 -I patch.py UNZIP ASM OUT

The rewrite (ASM, one function `crc32`, text only) is assembled and linked at the address of
UNZIP's `crc32`, with `get_crc_table` defined as UNZIP's, so its only relocation (the
PC-relative `bl get_crc_table`) is resolved for that address. Its bytes replace the start of
UNZIP's crc32; the rest of the old function is filled with `udf #0` (0x00000000), which
traps if ever reached. Every other byte of the file is unchanged, and the script checks that:
OUT differs from UNZIP only inside crc32's file range. It also checks that the patched range
of OUT is exactly what the stand-alone link produced, prints the addresses, and the number of
words used and padded.

A rewrite with data (e.g. asm/crc32_x_checked.s and its flag word in .bss) cannot be patched
in place: there is no free data in the image to put it in. The script refuses it.
"""
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

CC = os.environ.get("CC") or (str(Path.home() / ".local/opt/llvm23/clang-23")
                             if (Path.home() / ".local/opt/llvm23/clang-23").exists() else "clang")


def run(*args, **kw):
    return subprocess.run([str(a) for a in args], check=True, capture_output=True, text=True, **kw).stdout


def symbol(elf, name):
    """(address, size) of the defined function symbol `name`."""
    for line in run("llvm-nm", "-S", "--defined-only", elf).splitlines():
        f = line.split()
        if len(f) == 4 and f[3] == name and f[2] in "tT":
            return int(f[0], 16), int(f[1], 16)
    sys.exit(f"{elf}: no function symbol {name}")


def file_offset(elf, addr, size):
    """The file offset of [addr, addr+size), inside one PT_LOAD's file bytes."""
    for line in run("llvm-readelf", "-lW", elf).splitlines():
        f = line.split()
        if f and f[0] == "LOAD":
            off, va, filesz = int(f[1], 16), int(f[2], 16), int(f[4], 16)
            if va <= addr and addr + size <= va + filesz:
                return off + addr - va
    sys.exit(f"{elf}: {addr:#x}+{size:#x} is not in a file-backed PT_LOAD")


def main():
    if len(sys.argv) != 4:
        sys.exit(__doc__)
    unzip, asm, out = (Path(a) for a in sys.argv[1:])
    crc, size = symbol(unzip, "crc32")
    gct, _ = symbol(unzip, "get_crc_table")
    with tempfile.TemporaryDirectory() as t:
        t = Path(t)
        run(CC, "--target=aarch64-linux-gnu", "-c", asm, "-o", t / "r.o")
        sections = run("llvm-readelf", "-SW", t / "r.o")
        for sec in (".data", ".bss", ".rodata"):
            for line in sections.splitlines():
                f = line.replace("]", "] ").split()
                if sec in f and int(f[f.index(sec) + 4], 16) > 0:
                    sys.exit(f"{asm}: has {sec} data; an in-place patch carries code only")
        run("ld.lld", "--no-relax", "-e", "crc32", f"--section-start=.text={crc:#x}",
            f"--defsym=get_crc_table={gct:#x}", "-o", t / "r.elf", t / "r.o")
        a, n = symbol(t / "r.elf", "crc32")
        if a != crc:
            sys.exit(f"linked crc32 at {a:#x}, expected {crc:#x}")
        run("llvm-objcopy", "-O", "binary", "--only-section=.text", t / "r.elf", t / "r.bin")
        code = (t / "r.bin").read_bytes()
    if len(code) != n or n % 4:
        sys.exit(f"rewrite text {len(code)} bytes, symbol size {n}")
    if n > size:
        sys.exit(f"rewrite ({n} bytes) is larger than the original crc32 ({size} bytes)")
    off = file_offset(unzip, crc, size)
    new = code + b"\0" * (size - n)
    shutil.copy2(unzip, out)
    with open(out, "r+b") as f:
        f.seek(off)
        f.write(new)
    old, pat = unzip.read_bytes(), out.read_bytes()
    diff = [i for i in range(len(old)) if old[i] != pat[i]]
    assert len(old) == len(pat)
    assert all(off <= i < off + size for i in diff), "bytes changed outside crc32"
    assert pat[off:off + size] == new
    print(f"crc32 {crc:#x}..{crc + size:#x} (file {off:#x}): {n // 4} words of {asm.name}, "
          f"{(size - n) // 4} udf; get_crc_table {gct:#x}; {len(diff)} bytes differ, all inside")
    print(f"--start {crc:#x} --end {crc + n:#x}")


if __name__ == "__main__":
    main()
