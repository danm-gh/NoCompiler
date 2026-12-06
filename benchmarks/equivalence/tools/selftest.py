"""Self test of the reference emulators: every function of selftest/ops.c runs on the emulator
(compiled by clang for the ISA) and natively (host gcc, ctypes) on the same random inputs.

    ~/.local/opt/nc-eval-venv/bin/python benchmarks/equivalence/tools/selftest.py [rv64|a64] [N]
"""

import ctypes
import os
import random
import re
import subprocess
import sys
import tempfile

sys.path.insert(0, os.path.dirname(__file__))
import build  # noqa: E402
import refemu  # noqa: E402

HERE = os.path.dirname(os.path.abspath(__file__))
SRC = os.path.join(HERE, "selftest", "ops.c")
CT = {"u64": ctypes.c_uint64, "i64": ctypes.c_int64, "u32": ctypes.c_uint32, "i32": ctypes.c_int32,
      "u64*": ctypes.c_void_p}
BITS = {"u64": 64, "i64": 64, "u32": 32, "i32": 32}
BUF = 0x200000
SP = 0x7F0000


def sigs():
    out = []
    for line in open(SRC):
        m = re.match(r"(\w+) (t_\w+)\((.*?)\)", line)
        if m:
            args = [re.sub(r"\s+", "", re.sub(r"\w+$", "", a.strip())) for a in m.group(3).split(",")]
            out.append((m.group(2), m.group(1), args))
    return out


def rand_word(rng):
    return rng.choice([0, 1, 2, 3, 7, 31, 32, 63, 64, (1 << 63), (1 << 64) - 1, (1 << 31),
                       (1 << 32) - 1, (1 << 31) - 1, rng.getrandbits(64), rng.getrandbits(64),
                       rng.getrandbits(8), rng.getrandbits(33)])


def conv(v, t):
    b = BITS[t]
    v &= (1 << b) - 1
    if t[0] == "i" and v >> (b - 1):
        v -= 1 << b
    return v


def abi_arg(isa, t, v, rng):
    """The register value of an argument of C type t under the ISA's ABI: RV64 LP64 sign-extends
    every 32-bit argument (signed or not); AAPCS64 leaves the upper 32 bits unspecified."""
    if BITS[t] == 64:
        return v & refemu.MASK
    if isa == "rv64":
        return refemu.u64(refemu.sx(v, 32))
    return (rng.getrandbits(32) << 32) | (v & 0xFFFFFFFF)


def main():
    isa = sys.argv[1] if len(sys.argv) > 1 else "rv64"
    n = int(sys.argv[2]) if len(sys.argv) > 2 else 300
    rng = random.Random(1)
    with tempfile.TemporaryDirectory() as d:
        so = os.path.join(d, "ops.so")
        subprocess.run(["gcc", "-O1", "-fPIC", "-shared", SRC, "-o", so], check=True)
        lib = ctypes.CDLL(so)
        asm = os.path.join(d, "ops.s")
        build.compile_c(SRC, isa, asm)
        img = build.link(asm, isa)
    regs = ["a%d" % i for i in range(8)] if isa == "rv64" else ["x%d" % i for i in range(8)]
    ret = "a0" if isa == "rv64" else "x0"
    spn = "sp"
    bad = 0
    for name, rt, args in sigs():
        f = getattr(lib, name)
        f.restype = CT[rt]
        f.argtypes = [CT[a] for a in args]
        for _ in range(n):
            vals = [rand_word(rng) for _ in args]
            buf = bytes(rng.getrandbits(8) for _ in range(64))
            hostbuf = ctypes.create_string_buffer(buf, 64)
            cargs = []
            emargs = {}
            for i, (a, v) in enumerate(zip(args, vals)):
                if a == "u64*":
                    cargs.append(ctypes.cast(hostbuf, ctypes.c_void_p))
                    emargs[regs[i]] = BUF
                else:
                    cargs.append(conv(v, a))
                    emargs[regs[i]] = abi_arg(isa, a, v, rng)
            want = f(*cargs)
            mem = refemu.Memory()
            for base, data in img.data:
                mem.map(base, data, writable=False)
            mem.map(BUF, buf)
            mem.map(SP - 0x1000, bytes(0x1000))
            emargs[spn] = SP
            runf = refemu.rv64_run if isa == "rv64" else refemu.a64_run
            res = runf(img.code, img.entry(name), emargs, mem)
            got = res.regs[ret]
            if rt in BITS:
                got = conv(got, rt)
                want = conv(want, rt)
            ok = res.error is None and got == want and res.mem[BUF] == hostbuf.raw[:64]
            if not ok:
                bad += 1
                if bad < 20:
                    print("MISMATCH %s %s args=%s want=%s got=%s err=%s" %
                          (isa, name, [hex(v) for v in vals], want, got, res.error))
    total = n * len(sigs())
    print("selftest %s: %d functions x %d inputs, %d mismatches" % (isa, len(sigs()), n, bad))
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
