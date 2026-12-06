"""Reference emulators for labelling the equivalence corpus (independent of the checker).

RV64: a small interpreter for RV64IM + Zba + Zbb (32-bit encodings only), written for this
corpus and tested against host-compiled C (selftest.py). AArch64: unicorn (QEMU's AArch64).

Both expose run(code_image, entry, regs, memory_regions, ...) -> Result with the final registers,
the final memory of every mapped region, the number of steps, and an error if the run did not
return to the sentinel return address (fault, unsupported instruction, fuel).
"""

import struct

MASK = (1 << 64) - 1
RET_SENTINEL = 0x7EAD0000  # return address given to the function; reaching it ends the run


def sx(v, bits):
    v &= (1 << bits) - 1
    return v - (1 << bits) if v >> (bits - 1) else v


def u64(v):
    return v & MASK


def s64(v):
    return sx(v, 64)


class Fault(Exception):
    pass


class Memory:
    """Byte memory made of disjoint regions [base, base+len)."""

    def __init__(self):
        self.regions = []  # (base, bytearray, writable)

    def map(self, base, data, writable=True):
        for b, d, _ in self.regions:
            if base < b + len(d) and b < base + len(data):
                raise ValueError("overlapping regions")
        self.regions.append((base, bytearray(data), writable))

    def _find(self, addr, n, write):
        for b, d, w in self.regions:
            if b <= addr and addr + n <= b + len(d):
                if write and not w:
                    raise Fault("write to read-only %#x" % addr)
                return b, d
        raise Fault("unmapped access %#x+%d" % (addr, n))

    def load(self, addr, n):
        b, d = self._find(addr, n, False)
        return int.from_bytes(d[addr - b:addr - b + n], "little")

    def store(self, addr, n, v):
        b, d = self._find(addr, n, True)
        d[addr - b:addr - b + n] = (v & ((1 << (8 * n)) - 1)).to_bytes(n, "little")

    def snapshot(self):
        return {b: bytes(d) for b, d, _ in self.regions}


class Result:
    def __init__(self, regs, mem, steps, error):
        self.regs, self.mem, self.steps, self.error = regs, mem, steps, error


# ---------------------------------------------------------------- RV64

RV_ABI = ["zero", "ra", "sp", "gp", "tp", "t0", "t1", "t2", "s0", "s1", "a0", "a1", "a2", "a3",
          "a4", "a5", "a6", "a7", "s2", "s3", "s4", "s5", "s6", "s7", "s8", "s9", "s10", "s11",
          "t3", "t4", "t5", "t6"]
RV_NUM = {n: i for i, n in enumerate(RV_ABI)}
RV_NUM.update({"x%d" % i: i for i in range(32)})
RV_NUM["fp"] = 8


def _clz(v, w):
    for i in range(w - 1, -1, -1):
        if v >> i & 1:
            return w - 1 - i
    return w


def _ctz(v, w):
    for i in range(w):
        if v >> i & 1:
            return i
    return w


def _rol(v, n, w):
    m = (1 << w) - 1
    n %= w
    return ((v << n) | (v >> (w - n))) & m if n else v & m


def _div(a, b, signed, w):
    m = (1 << w) - 1
    if signed:
        a, b = sx(a, w), sx(b, w)
        if b == 0:
            return m
        if a == -(1 << (w - 1)) and b == -1:
            return a & m
        q = abs(a) // abs(b)
        return (q if (a < 0) == (b < 0) else -q) & m
    a, b = a & m, b & m
    return m if b == 0 else a // b


def _rem(a, b, signed, w):
    m = (1 << w) - 1
    if signed:
        a, b = sx(a, w), sx(b, w)
        if b == 0:
            return a & m
        if a == -(1 << (w - 1)) and b == -1:
            return 0
        r = abs(a) % abs(b)
        return (r if a >= 0 else -r) & m
    a, b = a & m, b & m
    return a if b == 0 else a % b


class Unsupported(Exception):
    pass


def rv64_step(x, pc, word, mem):
    """Execute one instruction; x is the register list (x[0] kept 0). Returns the next pc."""
    op = word & 0x7F
    rd = (word >> 7) & 31
    f3 = (word >> 12) & 7
    rs1 = (word >> 15) & 31
    rs2 = (word >> 20) & 31
    f7 = word >> 25
    a, b = x[rs1], x[rs2]
    imm_i = sx(word >> 20, 12)
    nxt = pc + 4
    res = None
    if word & 3 != 3:
        raise Unsupported("compressed instruction %#x" % word)
    if op == 0x37:  # lui
        res = u64(sx(word & 0xFFFFF000, 32))
    elif op == 0x17:  # auipc
        res = u64(pc + sx(word & 0xFFFFF000, 32))
    elif op == 0x6F:  # jal
        imm = sx(((word >> 31) << 20) | (((word >> 12) & 0xFF) << 12) | (((word >> 20) & 1) << 11)
                 | (((word >> 21) & 0x3FF) << 1), 21)
        res, nxt = pc + 4, u64(pc + imm)
    elif op == 0x67 and f3 == 0:  # jalr
        res, nxt = pc + 4, u64(a + imm_i) & ~1
    elif op == 0x63:  # branches
        imm = sx(((word >> 31) << 12) | (((word >> 7) & 1) << 11) | (((word >> 25) & 0x3F) << 5)
                 | (((word >> 8) & 0xF) << 1), 13)
        take = {0: a == b, 1: a != b, 4: s64(a) < s64(b), 5: s64(a) >= s64(b), 6: a < b,
                7: a >= b}.get(f3)
        if take is None:
            raise Unsupported("branch %#x" % word)
        if take:
            nxt = u64(pc + imm)
    elif op == 0x03:  # loads
        n, signed = {0: (1, 1), 1: (2, 1), 2: (4, 1), 3: (8, 1), 4: (1, 0), 5: (2, 0),
                     6: (4, 0)}.get(f3, (None, None))
        if n is None:
            raise Unsupported("load %#x" % word)
        v = mem.load(u64(a + imm_i), n)
        res = u64(sx(v, 8 * n)) if signed else v
    elif op == 0x23:  # stores
        imm = sx(((word >> 25) << 5) | ((word >> 7) & 31), 12)
        n = {0: 1, 1: 2, 2: 4, 3: 8}.get(f3)
        if n is None:
            raise Unsupported("store %#x" % word)
        mem.store(u64(a + imm), n, b)
    elif op == 0x13:  # OP-IMM
        sh = (word >> 20) & 63
        f6 = word >> 26
        imm12 = (word >> 20) & 0xFFF
        if f3 == 0:
            res = u64(a + imm_i)
        elif f3 == 2:
            res = int(s64(a) < imm_i)
        elif f3 == 3:
            res = int(a < u64(imm_i))
        elif f3 == 4:
            res = a ^ u64(imm_i)
        elif f3 == 6:
            res = a | u64(imm_i)
        elif f3 == 7:
            res = a & u64(imm_i)
        elif f3 == 1:
            if f6 == 0:
                res = u64(a << sh)
            elif imm12 == 0x600:
                res = _clz(a, 64)
            elif imm12 == 0x601:
                res = _ctz(a, 64)
            elif imm12 == 0x602:
                res = bin(a).count("1")
            elif imm12 == 0x604:
                res = u64(sx(a, 8))
            elif imm12 == 0x605:
                res = u64(sx(a, 16))
            else:
                raise Unsupported("op-imm f3=1 %#x" % word)
        elif f3 == 5:
            if f6 == 0:
                res = a >> sh
            elif f6 == 0x10:
                res = u64(s64(a) >> sh)
            elif f6 == 0x18:
                res = _rol(a, 64 - sh, 64)
            elif imm12 == 0x287:
                res = sum((0xFF << (8 * i)) for i in range(8) if (a >> (8 * i)) & 0xFF)
            elif imm12 == 0x6B8:
                res = int.from_bytes(a.to_bytes(8, "little"), "big")
            else:
                raise Unsupported("op-imm f3=5 %#x" % word)
    elif op == 0x1B:  # OP-IMM-32
        sh = (word >> 20) & 31
        if f3 == 0:
            res = u64(sx(a + imm_i, 32))
        elif f3 == 1 and f7 == 0:
            res = u64(sx(a << sh, 32))
        elif f3 == 1 and (word >> 26) == 2:  # slli.uw
            res = u64((a & 0xFFFFFFFF) << ((word >> 20) & 63))
        elif f3 == 1 and f7 == 0x30:
            imm12 = (word >> 20) & 0xFFF
            w32 = a & 0xFFFFFFFF
            res = {0x600: _clz(w32, 32), 0x601: _ctz(w32, 32), 0x602: bin(w32).count("1")}.get(imm12)
            if res is None:
                raise Unsupported("op-imm-32 %#x" % word)
        elif f3 == 5 and f7 == 0:
            res = u64(sx((a & 0xFFFFFFFF) >> sh, 32))
        elif f3 == 5 and f7 == 0x20:
            res = u64(sx(a, 32) >> sh)
        elif f3 == 5 and f7 == 0x30:
            res = u64(sx(_rol(a & 0xFFFFFFFF, 32 - sh, 32), 32))
        else:
            raise Unsupported("op-imm-32 %#x" % word)
    elif op == 0x33:  # OP
        sh = b & 63
        key = (f7, f3)
        if key == (0, 0):
            res = u64(a + b)
        elif key == (0x20, 0):
            res = u64(a - b)
        elif key == (0, 1):
            res = u64(a << sh)
        elif key == (0, 2):
            res = int(s64(a) < s64(b))
        elif key == (0, 3):
            res = int(a < b)
        elif key == (0, 4):
            res = a ^ b
        elif key == (0, 5):
            res = a >> sh
        elif key == (0x20, 5):
            res = u64(s64(a) >> sh)
        elif key == (0, 6):
            res = a | b
        elif key == (0, 7):
            res = a & b
        elif f7 == 1:
            if f3 == 0:
                res = u64(a * b)
            elif f3 == 1:
                res = u64((s64(a) * s64(b)) >> 64)
            elif f3 == 2:
                res = u64((s64(a) * b) >> 64)
            elif f3 == 3:
                res = (a * b) >> 64
            elif f3 in (4, 5):
                res = _div(a, b, f3 == 4, 64)
            else:
                res = _rem(a, b, f3 == 6, 64)
        elif f7 == 0x10 and f3 in (2, 4, 6):
            res = u64((a << (f3 >> 1)) + b)
        elif key == (0x20, 7):
            res = a & ~b & MASK
        elif key == (0x20, 6):
            res = (a | ~b) & MASK
        elif key == (0x20, 4):
            res = ~(a ^ b) & MASK
        elif f7 == 5:
            res = {4: u64(min(s64(a), s64(b))), 5: min(a, b), 6: u64(max(s64(a), s64(b))),
                   7: max(a, b)}.get(f3)
            if res is None:
                raise Unsupported("op %#x" % word)
        elif key == (0x30, 1):
            res = _rol(a, sh, 64)
        elif key == (0x30, 5):
            res = _rol(a, 64 - sh, 64)
        else:
            raise Unsupported("op %#x" % word)
    elif op == 0x3B:  # OP-32
        sh = b & 31
        a32, b32 = a & 0xFFFFFFFF, b & 0xFFFFFFFF
        key = (f7, f3)
        if key == (0, 0):
            res = u64(sx(a + b, 32))
        elif key == (0x20, 0):
            res = u64(sx(a - b, 32))
        elif key == (0, 1):
            res = u64(sx(a << sh, 32))
        elif key == (0, 5):
            res = u64(sx(a32 >> sh, 32))
        elif key == (0x20, 5):
            res = u64(sx(a, 32) >> sh)
        elif f7 == 1:
            if f3 == 0:
                res = u64(sx(a * b, 32))
            elif f3 in (4, 5):
                res = u64(sx(_div(a32, b32, f3 == 4, 32), 32))
            elif f3 in (6, 7):
                res = u64(sx(_rem(a32, b32, f3 == 6, 32), 32))
            else:
                raise Unsupported("op-32 %#x" % word)
        elif key == (4, 0):
            res = u64(a32 + b)
        elif key == (4, 4) and rs2 == 0:
            res = a & 0xFFFF
        elif f7 == 0x10 and f3 in (2, 4, 6):
            res = u64((a32 << (f3 >> 1)) + b)
        elif key == (0x30, 1):
            res = u64(sx(_rol(a32, sh, 32), 32))
        elif key == (0x30, 5):
            res = u64(sx(_rol(a32, 32 - sh, 32), 32))
        else:
            raise Unsupported("op-32 %#x" % word)
    else:
        raise Unsupported("opcode %#x (word %#x)" % (op, word))
    if res is not None and rd:
        x[rd] = u64(res)
    return nxt


def rv64_run(code, entry, regs, mem, fuel=1_000_000):
    """code: dict addr -> 32-bit word. regs: dict name -> value. mem: Memory (stack included)."""
    x = [0] * 32
    for k, v in regs.items():
        x[RV_NUM[k]] = u64(v)
    x[1] = RET_SENTINEL
    pc, steps = entry, 0
    error = None
    try:
        while pc != RET_SENTINEL:
            if steps >= fuel:
                raise Fault("fuel")
            if pc not in code:
                raise Fault("pc outside code %#x" % pc)
            pc = rv64_step(x, pc, code[pc], mem)
            x[0] = 0
            steps += 1
    except (Fault, Unsupported) as e:
        error = str(e)
    return Result({RV_ABI[i]: x[i] for i in range(32)}, mem.snapshot(), steps, error)


# ---------------------------------------------------------------- AArch64 (unicorn)

def a64_run(code, entry, regs, mem, fuel=1_000_000, vregs=None):
    """code: dict addr -> 32-bit word. regs: dict 'x0'.. / 'sp' -> value. vregs: dict n -> int
    (128-bit). Memory regions are mapped page-aligned; accesses outside the declared regions
    still fault because only whole declared pages are mapped (regions are placed on their own
    pages by the caller)."""
    from unicorn import Uc, UcError, UC_ARCH_ARM64, UC_MODE_ARM, UC_HOOK_CODE
    from unicorn import arm64_const as A

    uc = Uc(UC_ARCH_ARM64, UC_MODE_ARM)
    uc.ctl_set_cpu_model(A.UC_CPU_ARM64_MAX)  # dotprod, crc32 and the other v8.x extensions
    page = 0x1000
    pages = set()

    def need(base, n):
        for p in range(base & ~(page - 1), base + n, page):
            pages.add(p)

    need(min(code), max(code) + 4 - min(code))
    need(RET_SENTINEL, 4)
    for base, data, _ in mem.regions:
        need(base, len(data))
    for p in sorted(pages):
        uc.mem_map(p, page)
    for addr, w in code.items():
        uc.mem_write(addr, struct.pack("<I", w))
    for base, data, _ in mem.regions:
        uc.mem_write(base, bytes(data))
    # enable FP/SIMD (CPACR_EL1.FPEN)
    uc.reg_write(A.UC_ARM64_REG_CPACR_EL1, 0x300000)
    for k, v in regs.items():
        if k == "sp":
            uc.reg_write(A.UC_ARM64_REG_SP, u64(v))
        else:
            uc.reg_write(getattr(A, "UC_ARM64_REG_X%d" % int(k[1:])), u64(v))
    for n, v in (vregs or {}).items():
        uc.reg_write(getattr(A, "UC_ARM64_REG_Q%d" % n), v)
    uc.reg_write(A.UC_ARM64_REG_X30, RET_SENTINEL)
    error = None
    try:
        uc.emu_start(entry, RET_SENTINEL, count=fuel)
        if uc.reg_read(A.UC_ARM64_REG_PC) != RET_SENTINEL:
            error = "fuel or stop at %#x" % uc.reg_read(A.UC_ARM64_REG_PC)
    except UcError as e:
        error = "%s at %#x" % (e, uc.reg_read(A.UC_ARM64_REG_PC))
    out = {"x%d" % i: uc.reg_read(getattr(A, "UC_ARM64_REG_X%d" % i)) for i in range(31)}
    out["sp"] = uc.reg_read(A.UC_ARM64_REG_SP)
    for i in range(32):
        out["q%d" % i] = uc.reg_read(getattr(A, "UC_ARM64_REG_Q%d" % i))
    snap = {}
    for base, data, _ in mem.regions:
        snap[base] = bytes(uc.mem_read(base, len(data)))
    # writes outside declared regions but inside their pages are not visible in snap; corpus
    # functions only write declared buffers and their own frame (checked by the caller via
    # guard bytes around each region)
    return Result(out, snap, None, error)
