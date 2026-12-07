#!/usr/bin/env python3
"""Generate the context table of unzip's .text (Unzip/Prog/Table*.lean, Unzip/Prog/Seg*.lean).

The table is the certificate `Ctx.relSim` checks (NoCompiler/Rel/Replacement/Context.lean): for
every covered pc (both files hold the same instruction there), the registers that may differ
(`pending`, here x9/x10 after crc32 returns), and for every dynamic jump its declared targets
(`jt`) or a declared exit (`ret`). This script only proposes the table; the Lean kernel checks
every row (`segOk`), so a mistake here makes the build fail, not the proof wrong.

Usage: gen/ctx.py lean/elf/unzip.orig lean/elf/unzip.patched Unzip/Prog
"""
import os
import re
import struct
import subprocess
import sys
from collections import defaultdict

ORIG, PATCHED, OUT = sys.argv[1], sys.argv[2], sys.argv[3]

TEXT_LO, TEXT_HI = 0x21B300, 0x233FE0          # .text
DOM_LO = 0x21B404                               # main: the CRT stubs before it are outside
FILE_OFF = 0xB300 - 0x21B300                     # vaddr -> file offset (ET_EXEC, one R E load)
CRC, CRC_END = 0x21CB0C, 0x21CC30                # crc32 in the original (Z)
ENTRY_A, ENTRY_B = 0x21CB0C, 0x21CB30            # the cbz; the pc after `bl get_crc_table`
REGION_L = {ENTRY_A, 0x21CC28, 0x21CC2C} | set(range(0x21CB30, 0x21CC28, 4))
SEG = 256                                        # pcs per segment
DATA = [(0x0, 0xB2CC), (0x244A0, 0x24828), (0x24828, 0x24AC0)]   # R and RW load segments
X9X10 = {9, 10}


def words(path):
    b = open(path, "rb").read()
    n = (TEXT_HI - TEXT_LO) // 4
    return b, list(struct.unpack("<%dI" % n, b[TEXT_LO + FILE_OFF:TEXT_HI + FILE_OFF]))


bL, wL = words(ORIG)
bR, wR = words(PATCHED)


def disasm(path):
    out = subprocess.run(["llvm-objdump", "-d", "--no-show-raw-insn", path],
                         capture_output=True, text=True, check=True).stdout
    ins, fn, starts, cur = {}, {}, {}, None
    for line in out.splitlines():
        m = re.match(r"^([0-9a-f]+) <(.*)>:", line)
        if m:
            cur = m.group(2)
            starts[cur] = int(m.group(1), 16)
            continue
        m = re.match(r"^\s+([0-9a-f]+):\s+(\S+)\s*(.*)$", line)
        if m:
            a = int(m.group(1), 16)
            ins[a] = (m.group(2), m.group(3).split("//")[0].strip())
            fn[a] = cur
    return ins, fn, starts


ins, fnOf, fstart = disasm(ORIG)
startFn = {v: k for k, v in fstart.items()}
funcs = sorted(fstart.values())


def tgt(args):
    m = re.search(r"0x([0-9a-f]+)", args)
    return int(m.group(1), 16) if m else None


def gpr(tok):
    m = re.fullmatch(r"[xw](\d+)", tok)
    return int(m.group(1)) if m else None


def operands(args):
    return [p.strip() for p in re.split(r",(?![^\[]*\])", args) if p.strip()]


def regsIn(s):
    return {int(r) for r in re.findall(r"\b[xw](\d+)\b", s)}


def vecIn(s):
    return re.search(r"\b[qdshbv]\d+\b", s) is not None


FLAG_SET = ("adds", "subs", "ands", "bics", "cmp", "cmn", "tst", "ccmp", "ccmn", "negs", "adcs",
            "sbcs", "fcmp", "fcmpe", "fccmp", "fccmpe")
FLAG_USE = ("csel", "csinc", "csinv", "csneg", "cset", "csetm", "cinc", "cinv", "cneg", "adc",
            "sbc", "ngc", "ccmp", "ccmn", "fcsel", "adcs", "sbcs", "fccmp", "fccmpe")
NO_DEST = ("cmp", "cmn", "tst", "ccmp", "ccmn", "fcmp", "fcmpe", "fccmp", "fccmpe", "b", "br",
           "blr", "bl", "ret", "cbz", "cbnz", "tbz", "tbnz", "nop", "prfm", "dmb", "dsb", "isb",
           "hint", "brk", "udf", "svc", "msr")
# instructions that read their destination (semantically)
PARTIAL = ("movk", "bfi", "bfxil", "bfm", "bfc")
# UBFM/SBFM and their aliases: the lowering reads the destination (`value (.bitfield ..) rd
# [rd, rn]`), the instruction does not; where the destination may differ such a pc is a
# one-instruction region (`Unzip/Prog/Bitfield.lean`) instead of a row
BF = ("ubfx", "sbfx", "ubfiz", "sbfiz", "ubfm", "sbfm", "uxtb", "uxth", "sxtb", "sxth", "sxtw")
SHIFT_IMM = ("lsl", "lsr", "asr")


def effect(op, args):
    """(gpr reads, gpr writes, reads flags, writes flags, store, mem base regs, vector-dest)."""
    ops = operands(args)
    base = op.split(".")[0]
    rd, wr = set(), set()
    mem = set()
    for o in ops:
        if o.startswith("["):
            mem |= regsIn(o)
    wb = bool(re.search(r"\]!$", args) or re.search(r"\],\s*#", args))
    store = base.startswith(("st", "stl", "stx")) and not base.startswith("stur") or base.startswith("stur")
    if base.startswith("st"):
        # stores: every operand is read; exclusive stores write the status register
        rd |= regsIn(args)
        if base.startswith(("stxr", "stlxr", "stxp", "stlxp")):
            wr |= regsIn(ops[0])
            rd -= set()
    elif base in NO_DEST or base.startswith("b."):
        rd |= regsIn(args)
        if base in ("bl", "blr"):
            wr.add(30)
    elif base.startswith("ld"):
        nd = 2 if base.startswith(("ldp", "ldnp", "ldxp", "ldaxp")) else 1
        for o in ops[:nd]:
            g = gpr(o)
            if g is not None:
                wr.add(g)
        rd |= mem
    else:
        if ops:
            g = gpr(ops[0])
            if g is not None:
                wr.add(g)
            rd |= regsIn(",".join(ops[1:]))
            if g is not None and base in PARTIAL:
                rd.add(g)
        store = False
    if wb:
        m = re.search(r"\[(x\d+)", args)
        if m:
            wr.add(int(m.group(1)[1:]))
            rd.add(int(m.group(1)[1:]))
    rd.discard(31)
    wr.discard(31)
    fr = base in FLAG_USE or op.startswith("b.")
    fw = base in FLAG_SET
    vdest = bool(ops) and vecIn(ops[0]) and not base.startswith("st")
    return rd, wr, fr, fw, base.startswith("st"), mem, vdest


# ---------------------------------------------------------------- call graph and dynamic targets
callersOf = defaultdict(set)      # function start -> return sites (pc after bl)
tailFrom = defaultdict(set)       # function start -> functions that tail-call it (b)
blrSites = set()
brTail = set()                    # functions whose body ends in `br xN` tail calls through a pointer
for a, (op, args) in ins.items():
    if not (TEXT_LO <= a < TEXT_HI):
        continue
    if op == "bl":
        callersOf[tgt(args)].add(a + 4)
    elif op == "b":
        t = tgt(args)
        if t in startFn and startFn[t] != fnOf[a]:
            tailFrom[t].add(fstart[fnOf[a]])
    elif op == "blr":
        blrSites.add(a)

# address-taken functions: adrp+add / adr pairs and 8-byte data words naming a function start
fnSet = set(fstart.values())
taken = set()
page = {}
for a in sorted(ins):
    op, args = ins[a]
    ops = operands(args)
    if op == "adrp" and len(ops) == 2:
        page[ops[0]] = tgt(args)
    elif op == "add" and len(ops) == 3 and ops[1] in page and ops[2].startswith("#"):
        v = page[ops[1]] + int(ops[2][1:], 0)
        if v in fnSet:
            taken.add(v)
    elif op == "adr":
        v = tgt(args)
        if v in fnSet:
            taken.add(v)
for lo, hi in DATA:     # the loaded, non-executable file ranges
    for off in range(lo, hi - 7, 4):
        v = struct.unpack_from("<Q", bL, off)[0]
        if v in fnSet and TEXT_LO <= v < TEXT_HI:
            taken.add(v)

# qsort comparators (x3 at `bl qsort@plt`): called by libc, return into libc
qsortAt = [a for a, (op, args) in ins.items() if op == "bl" and "qsort@plt" in args]
libcCalled = {fstart["main"]}
for a in qsortAt:
    for back in range(a - 4, a - 80, -4):
        op, args = ins.get(back, ("", ""))
        ops = operands(args)
        if op == "add" and ops and ops[0] == "x3":
            for back2 in range(back - 4, back - 40, -4):
                op2, args2 = ins.get(back2, ("", ""))
                if op2 == "adrp" and operands(args2)[0] == "x3":
                    v = tgt(args2) + int(ops[2][1:], 0)
                    if v in fnSet:
                        libcCalled.add(v)
                    break
            break
blrTargets = sorted(t for t in taken if t not in libcCalled and DOM_LO <= t < TEXT_HI)

# functions whose `ret` returns into libc: called by libc, or tail-called (`b`) from one
libcRet = set(libcCalled)
grow = True
while grow:
    grow = False
    for f in fnSet:
        if f not in libcRet and tailFrom[f] & libcRet:
            libcRet.add(f)
            grow = True

# return targets of each function: bl callers; blr sites if address-taken; through tail calls
retT = defaultdict(set)
for f in fnSet:
    retT[f] |= callersOf[f]
    if f in blrTargets:
        retT[f] |= {s + 4 for s in blrSites}
tailBr = {}   # br xN after an epilogue: tail call of an address-taken function
for a, (op, args) in ins.items():
    prev = ins.get(a - 4, ("", ""))
    # a switch computes its target (`add xN, …; br xN`); anything else is a tail call
    if op == "br" and DOM_LO <= a < TEXT_HI and not (
            prev[0] == "add" and operands(prev[1])[:1] == operands(args)[:1]):
        tailBr[a] = fstart[fnOf[a]]
changed = True
while changed:
    changed = False
    for f in fnSet:
        new = set()
        for g in tailFrom[f]:
            new |= retT[g]
        if f in blrTargets:
            for a, g in tailBr.items():
                new |= retT[g]
        if not new <= retT[f]:
            retT[f] |= new
            changed = True


def inDom(p):
    return DOM_LO <= p < TEXT_HI


def regionL(p):
    return p in REGION_L


def decodable(k):
    return wL[k] != 0


covered = {}
for k in range((TEXT_HI - TEXT_LO) // 4):
    p = TEXT_LO + 4 * k
    if not inDom(p) or regionL(p) or (CRC <= p < CRC_END and not (0x21CB10 <= p < 0x21CB30)):
        continue
    if wL[k] != wR[k] or p not in ins or ins[p][0] in ("udf", ".word", "<unknown>"):
        continue
    covered[p] = ins[p]

# dynamic jumps: declared targets or declared exits
jt, exits = {}, set()
problems0 = []
for p, (op, args) in covered.items():
    f = fstart[fnOf[p]]
    if op == "ret":
        if f in libcRet:
            if retT[f]:
                problems0.append((hex(p), "returns both into libc and inside"))
            exits.add(p)
        else:
            jt[p] = sorted(t for t in retT[f] if inDom(t))
    elif op == "blr":
        jt[p] = blrTargets
    elif op == "br":
        if p in tailBr:
            jt[p] = blrTargets
        else:   # a switch: the pcs of its own function
            end = min([s for s in funcs if s > f] + [TEXT_HI])
            jt[p] = [q for q in range(f, end, 4) if q in covered]
for p, ts in jt.items():
    if not ts:
        exits.add(p)
for p in exits:
    jt.pop(p, None)


def static_succ(p):
    op, args = covered[p]
    if op == "b":
        return [tgt(args)]
    if op.startswith("b.") or op in ("cbz", "cbnz", "tbz", "tbnz"):
        return [p + 4, tgt(args)]
    if op == "bl":   # into libc (the PLT): x9/x10 may still differ where it returns
        return [tgt(args)] if inDom(tgt(args)) else [p + 4]
    if op in ("ret", "br", "blr"):
        return None
    return [p + 4]


# ---------------------------------------------------------------- pending (may-differ) fixpoint
returnSites = sorted(callersOf[CRC])
pend = defaultdict(int)          # pc -> bitmask (bit r: gpr r may differ; bit 31: flags)
# Where the environment (libc, ld.so, the kernel) may enter .text: every return site of a call
# (libc returns there, directly or through a tail call), and the functions libc calls. x9/x10 may
# differ there (H-libc keeps the two processes equal but x9, x10 and crc32's bytes).
pltTail = {fstart[fnOf[a]] for a, (op, args) in ins.items()
           if op == "b" and inDom(a) and not (TEXT_LO <= tgt(args) < TEXT_HI)}
reentry = sorted({a + 4 for a, (op, args) in ins.items()
                  if op == "bl" and inDom(a) and not (TEXT_LO <= tgt(args) < TEXT_HI)}
                 | {q for f in pltTail for q in retT[f] if inDom(q)}
                 | set(libcCalled))
X = (1 << 9) | (1 << 10)
work = [(s, X) for s in returnSites] + [(0x21CB10, X)] + [(q, X) for q in reentry]
problems = list(problems0)
while work:
    p, d = work.pop()
    if (pend[p] | d) == pend[p] and p in pend:
        continue
    pend[p] |= d
    if p not in covered:
        continue          # an entry, an exit, or outside: dflt covers x9/x10 only
    d = pend[p]
    op, args = covered[p]
    rd, wr, fr, fw, st, mem, vdest = effect(op, args)
    regs = {r for r in range(31) if d >> r & 1}
    flags = bool(d >> 31 & 1)
    tainted = bool(regs & rd) or (fr and flags)
    if st and tainted:
        problems.append((hex(p), op, args, "store of a differing value"))
    if mem & regs:
        problems.append((hex(p), op, args, "address from a differing register"))
    if (op.startswith("b.") or op in ("cbz", "cbnz", "tbz", "tbnz", "br", "blr", "ret")) and tainted:
        problems.append((hex(p), op, args, "branch on a differing value"))
    if vdest and tainted:
        problems.append((hex(p), op, args, "vector from a differing value"))
    post = set(regs) - wr
    if tainted:
        post |= wr
    pflags = (flags and not fw) or (fw and tainted)
    m = sum(1 << r for r in post) | ((1 << 31) if pflags else 0)
    succ = static_succ(p)
    if succ is None:
        succ = jt.get(p, [])
    for q in succ:
        work.append((q, m))

bad = [p for p in pend if p in covered and pend[p] & ~((1 << 9) | (1 << 10))]



def isBF(op, args):
    ops = operands(args)
    return op in BF or (op in SHIFT_IMM and len(ops) == 3 and ops[2].startswith("#"))


bfEntries = []
for p in sorted(covered):
    op, args = covered[p]
    if isBF(op, args):
        ops = operands(args)
        g, src = gpr(ops[0]), regsIn(",".join(ops[1:]))
        if g is not None and pend.get(p, 0) >> g & 1:
            if pend[p] & sum(1 << r for r in src):
                problems.append((hex(p), op, args, "bitfield from a differing register"))
            bfEntries.append(p)
for p in bfEntries:
    del covered[p]


# ---------------------------------------------------------------- known values (Ctx.Cert.kv)
# An `adrp xB, page` row makes xB = page known at the next pcs while they fall through and do not
# write xB. A pc gets a known value only if its one predecessor is that row: no branch or declared
# target lands there, and it is no re-entry or return site (where the region proofs and the
# environment start, with no known values). The kernel checks every one (`kvSub` in `rowOk`).
def _writes(op, args):
    ops = operands(args)
    w = set()
    if op.startswith("st") or op in ("cmp", "cmn", "tst", "ccmp", "ccmn", "fcmp", "fccmp", "prfm", "nop"):
        pass
    elif ops and gpr(ops[0]) is not None:
        w.add(gpr(ops[0]))
    if op in ("ldp", "ldpsw", "ldnp") and len(ops) > 1 and gpr(ops[1]) is not None:
        w.add(gpr(ops[1]))
    m = re.search(r"\[(\w+)", args)
    if m and ("]!" in args or re.search(r"\],\s*#", args)) and gpr(m.group(1)) is not None:
        w.add(gpr(m.group(1)))
    return w


kvTargets = set(returnSites) | set(reentry) | {0x21CB10}
for a, (op, args) in ins.items():
    if inDom(a) and (op in ("b", "bl") or op.startswith("b.") or op in ("cbz", "cbnz", "tbz", "tbnz")):
        try:
            kvTargets.add(tgt(args))
        except Exception:
            pass
for _p, _ts in jt.items():
    kvTargets |= set(_ts)
kvAt = defaultdict(dict)
for p, (op, args) in sorted(covered.items()):
    if op != "adrp":
        continue
    B, page = gpr(operands(args)[0]), tgt(args)
    q = p + 4
    while q in covered and q not in kvTargets:
        kvAt[q][B] = page
        op2, a2 = covered[q]
        if op2 in ("b", "br", "ret", "blr", "bl") or op2.startswith("b.") or \
                op2 in ("cbz", "cbnz", "tbz", "tbnz") or B in _writes(op2, a2):
            break
        q += 4
print(f"known-value pcs {len(kvAt)}", file=sys.stderr)
print(f"bitfield entries {len(bfEntries)}", file=sys.stderr)
print(f"covered {len(covered)}  pending pcs {sum(1 for p in pend if p in covered and pend[p])}"
      f"  jt rows {len(jt)}  exits {len(exits)}  blr targets {len(blrTargets)}"
      f"  libc-called {sorted(hex(x) for x in libcCalled)}", file=sys.stderr)
print(f"problems {problems[:10]}  other-tainted {[hex(p) for p in bad[:10]]}", file=sys.stderr)
if "DBG" in __import__("os").environ:
    for q in sorted(pend):
        if 0x2321d0 <= q < 0x232310: print(hex(q), bin(pend[q]), file=sys.stderr)
if problems or bad:
    sys.exit(1)

# ---------------------------------------------------------------- Lean output
def itree(xs):
    if not xs:
        return ".nil"
    if len(xs) == 1:
        return xs[0]
    return "(.node %s %s)" % (itree(xs[0::2]), itree(xs[1::2]))


def row(p):
    if p not in covered:
        return None
    return "(.leaf %d)" % pend.get(p, 0)


nseg = ((TEXT_HI - DOM_LO) // 4 + SEG - 1) // SEG
segs = []
for s in range(nseg):
    base = DOM_LO + 4 * SEG * s
    n = min(SEG, (TEXT_HI - base) // 4)
    rows = [row(base + 4 * i) or ".nil" for i in range(n)]
    kL = (base - TEXT_LO) // 4
    segs.append((s, base, n, rows, wL[kL:kL + n], wR[kL:kL + n]))


def stree(lo, hi):
    if lo >= hi:
        return ".leaf"
    mid = (lo + hi) // 2
    return "(.node seg%d %s %s)" % (mid, stree(lo, mid), stree(mid + 1, hi))


def ktree(items):
    if not items:
        return ".leaf"
    mid = len(items) // 2
    k, v = items[mid]
    return "(.node 0x%x#64 [%s] %s %s)" % (k, ", ".join("(.gpr %d#5, 0x%x#64)" % (b, pg) for b, pg in sorted(v.items())),
                                          ktree(items[:mid]), ktree(items[mid + 1:]))


def jtree(items):
    if not items:
        return ".leaf"
    mid = len(items) // 2
    k, v = items[mid]
    return "(.node 0x%x#64 [%s] %s %s)" % (k, ", ".join("0x%x#64" % q for q in v),
                                         jtree(items[:mid]), jtree(items[mid + 1:]))


hdr = "-- Generated by benchmarks/optimization/unzip/lean/gen/ctx.py; do not edit.\n"
# The kernel's binding of the words to the files (opt-in Lake target `UnzipBind`, next to `Unzip/`).
BOUT = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(OUT))), "UnzipBind")
os.makedirs(BOUT, exist_ok=True)


def write(path, text):
    """Write only if changed (keeps the file untouched, and lake's cache valid, otherwise)."""
    try:
        if open(path).read() == text:
            return
    except FileNotFoundError:
        pass
    open(path, "w").write(text)

for s, base, n, rows, ws, vs in segs:
    same = ws == vs
    wl = ", ".join("0x%08x#32" % w for w in ws)
    code = f"def wordsL{s} : Array (BitVec 32) := #[{wl}]\n"
    if not same:
        code += "def wordsR%d : Array (BitVec 32) := #[%s]\n" % (s, ", ".join("0x%08x#32" % w for w in vs))
    # the words alone (W*): what Bind* and ProfAll check, independent of the certificate
    write(f"{OUT}/W{s}.lean",
          hdr + "namespace NoCompiler.Unzip.Prog\n\n" + code + "\nend NoCompiler.Unzip.Prog\n")
    write(f"{OUT}/S{s}.lean",
        hdr + f"import Unzip.Prog.Defs\nimport Unzip.Prog.W{s}\n\nnamespace NoCompiler.Unzip.Prog\nopen NoCompiler NoCompiler.Rel.Replace\n\n"
        + f"def seg{s} : Seg L Nat :=\n  ⟨0x{base:x}#64, {n}, {itree(rows)},\n"
        + f"    A64.instrAt ⟨0x{base:x}#64, wordsL{s}⟩, A64.instrAt ⟨0x{base:x}#64, wordsR{s if not same else ''}{'' if not same else 'L' + str(s)}⟩⟩\n"
        .replace("wordsRL", "wordsL")
        + "\nend NoCompiler.Unzip.Prog\n")

imports = "".join(f"import Unzip.Prog.S{s}\n" for s, *_ in segs)
jtItems = sorted(jt.items())
write(f"{OUT}/Table.lean",
    hdr + "import Unzip.Prog.Known\n" + imports + "\nnamespace NoCompiler.Unzip.Prog\nopen NoCompiler NoCompiler.Rel.Replace\n\n"
    + f"def tree : STree L Nat := {stree(0, nseg)}\n\n"
    + f"def jtTree : JTree := {jtree(jtItems)}\n\n"
    + "def exits : List Word := [%s]\n\n" % ", ".join("0x%x#64" % p for p in sorted(exits))
    + "def returnSites : List Word := [%s]\n\n" % ", ".join("0x%x#64" % p for p in returnSites)
    + "/-- Where the environment may enter `.text` (H-reenter): call return sites, libc's callbacks. -/\n"
    + "def reentry : List Word := [%s]\n\n" % ", ".join("0x%x#64" % p for p in reentry)
    + f"def kvTree : KTree := {ktree(sorted(kvAt.items()))}\n\n"
    + "def bfEntries : List Word := [%s]\n\n" % ", ".join("0x%x#64" % p for p in bfEntries)
    + "/-- What may differ at each bitfield entry (the default row there). -/\n"
    + "def bfMask : List (Word × Nat) := [%s]\n\n" % ", ".join("(0x%x#64, %d)" % (p, pend[p]) for p in bfEntries)
    + "end NoCompiler.Unzip.Prog\n")

CHUNK = 10
checks = []
for c in range(0, nseg, CHUNK):
    body = "".join(
        f"theorem ok{k} : 4 * seg{k}.n < 2 ^ 64 ∧ segOkC seg{k} = true ∧ T.codeOk cWL cWR seg{k} = true := by\n"
        f"  decide +kernel\n\n" for k in range(c, min(c + CHUNK, nseg)))
    name = f"Check{c // CHUNK}"
    checks.append(name)
    write(f"{OUT}/{name}.lean",
        hdr + "import Unzip.Prog.Cert\n\nnamespace NoCompiler.Unzip.Prog\nopen NoCompiler NoCompiler.Rel.Replace\n\n"
        + body + "end NoCompiler.Unzip.Prog\n")


binds = []
ELFOPEN = "open NoCompiler NoCompiler.Deployment NoCompiler.Rel.ReplaceMixedElf NoCompiler.Unzip.Elf\n\n"
for c in range(0, nseg, CHUNK):
    body = ""
    for k in range(c, min(c + CHUNK, nseg)):
        _, base, n, rows, ws, vs = segs[k]
        wr = f"wordsL{k}" if ws == vs else f"wordsR{k}"
        body += (f"theorem bw{k} : Image.rvBind Orig.image (0x{base:x}#64 : BitVec 64).toNat ⟨0x{base:x}#64, wordsL{k}⟩ = true ∧\n"
                 f"    Image.rvBind Patched.image (0x{base:x}#64 : BitVec 64).toNat ⟨0x{base:x}#64, {wr}⟩ = true :=\n"
                 f"  ⟨bindL _ _ (by decide +kernel) (wordsOk_of_win (by decide +kernel) (by decide +kernel)),\n"
                 f"   bindR _ _ (by decide +kernel) (wordsOk_of_win (by decide +kernel) (by decide +kernel))⟩\n\n")
    name = f"Bind{c // CHUNK}"
    binds.append(name)
    write(f"{BOUT}/{name}.lean",
        hdr + "import UnzipBind.Win\n" + "".join(f"import Unzip.Prog.W{k}\n" for k in range(c, min(c + CHUNK, nseg)))
        + "\nnamespace NoCompiler.Unzip.Prog\n" + ELFOPEN
        + body + "end NoCompiler.Unzip.Prog\n")

write(f"{OUT}/ProfAll.lean",
    hdr + "import Unzip.Prog.Prof\n" + "".join(f"import Unzip.Prog.W{k}\n" for k in range(nseg))
    + "\n/-! The profile check of `Prof.lean`, one segment's words a theorem (kernel). -/\n"
    + "namespace NoCompiler.Unzip.Prog\n\n"
    + "".join(f"theorem pf{k} : profW 0x{segs[k][1]:x}#64 wordsL{k} {segs[k][2]} = true := by decide +kernel\n"
              for k in range(nseg))
    + "\nend NoCompiler.Unzip.Prog\n")


def allTerm(lo, hi, nm="ok"):
    if lo >= hi:
        return "All.leaf'"
    mid = (lo + hi) // 2
    return "(All.node' %s%d %s %s)" % (nm, mid, allTerm(lo, mid, nm), allTerm(mid + 1, hi, nm))


write(f"{OUT}/All.lean",
    hdr + "".join(f"import Unzip.Prog.{c}\n" for c in checks)
    + "\nnamespace NoCompiler.Unzip.Prog\nopen NoCompiler NoCompiler.Rel.Replace\n\n"
    + "/-- Every segment checked (kernel `decide`, one theorem per segment). -/\n"
    + "theorem allOk : tree.All (fun s => 4 * s.n < 2 ^ 64 ∧ segOkC s = true ∧\n"
    + "    T.codeOk cWL cWR s = true) :=\n  " + allTerm(0, nseg) + "\n\n"
    + "end NoCompiler.Unzip.Prog\n")


def wR(k):
    return f"wordsL{k}" if segs[k][4] == segs[k][5] else f"wordsR{k}"


write(f"{BOUT}/All.lean",
    hdr + "import Unzip.Prog.Loaded\n" + "".join(f"import UnzipBind.{c}\n" for c in binds)
    + "\nnamespace NoCompiler.Unzip.Prog\n" + ELFOPEN
    + "".join(f"theorem bd{k} : BoundL seg{k} ∧ BoundR seg{k} := ⟨⟨wordsL{k}, rfl, bw{k}.1⟩, ⟨{wR(k)}, rfl, bw{k}.2⟩⟩\n"
              for k in range(nseg))
    + "\n/-- **H-bind, by the kernel**: every segment's words are the files' (one theorem per segment's words). -/\n"
    + "theorem hbind : HBind :=\n  " + allTerm(0, nseg, "bd") + "\n\n"
    + "end NoCompiler.Unzip.Prog\n")
write(f"{OUT}/ProfSegs.lean",
    hdr + "import Unzip.Prog.ProfText\nimport Unzip.Prog.ProfAll\n"
    + "\nnamespace NoCompiler.Unzip.Prog\nopen NoCompiler NoCompiler.Rel.Replace\n\n"
    + "".join(f"theorem ps{k} : ProfSeg seg{k} := ⟨wordsL{k}, rfl, pf{k}⟩\n" for k in range(nseg))
    + "\ntheorem allProf : tree.All ProfSeg :=\n  " + allTerm(0, nseg, "ps") + "\n\n"
    + "/-- **Every aligned pc of `.text` holds an instruction of the profile** (in the original). -/\n"
    + "theorem prof_text {p : Word} (ht : inText p = true) (ha : p.toNat % 4 = 0) :\n"
    + "    ∃ i, cWL p = some i ∧ profOk i = true :=\n  prof_text_of allProf ht ha\n\n"
    + "end NoCompiler.Unzip.Prog\n")
print(f"segments {nseg}", file=sys.stderr)
