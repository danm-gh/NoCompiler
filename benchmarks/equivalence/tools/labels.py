"""Validate the labels of corpus pairs with the reference emulators (refemu.py), independently of
the checker under evaluation.

For every pair of a manifest (corpus/**/pairs.json, format in benchmarks/equivalence/README.md):
  * `equivalent`: both sides run on N inputs drawn from the pair's precondition (random values and
    boundary values; registers that are not arguments random); every run must return and the
    observations (`outs`, every buffer with its guard bytes, the callee-saved registers and sp)
    must agree. This is testing evidence, not a proof.
  * `semantic-negative`: some input satisfying the precondition must give different
    observations. The stored `witness` (if any) is re-checked first; otherwise one is searched
    for and, with --write-witness, stored in the manifest.

    ~/.local/opt/nc-eval-venv/bin/python benchmarks/equivalence/tools/labels.py [-n N]
        [--write-witness] [FILTER...]

Exit 1 if any label is not confirmed.
"""

import argparse
import glob
import json
import os
import random
import sys
import zlib

sys.path.insert(0, os.path.dirname(__file__))
import build  # noqa: E402
import refemu  # noqa: E402

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
CORPUS = os.path.join(ROOT, "corpus")
BUF0 = 0x100000          # buffer i at BUF0 + i * BUFSTEP
BUFSTEP = 0x100000
GUARD = 32
SP = 0x7FF000            # entry sp (16-aligned); [SP - STACK, SP) is mapped
STACK = 0x4000
EDGE = [0, 1, 2, 3, 7, 8, 15, 16, 31, 32, 63, 64, 127, 128, 255, 256, 0x7FFF, 0x8000, 0xFFFF,
        0x7FFFFFFF, 0x80000000, 0xFFFFFFFF, 1 << 63, (1 << 63) - 1, (1 << 64) - 1, (1 << 64) - 2]


def arg_regs(isa):
    return ["a%d" % i for i in range(8)] if isa == "rv64" else ["x%d" % i for i in range(8)]


def draw_scalar(t, rng, edge):
    """A value of type t: u64 i64 u32 i32 u16 u8 i16 i8 bool, count:N, range:LO:HI."""
    if t.startswith("count:"):
        n = int(t.split(":")[1])
        return rng.choice([0, 1, 2, 3, n, n - 1, rng.randint(0, n), rng.randint(0, min(n, 8))]) \
            if edge else rng.randint(0, n)
    if t.startswith("range:"):
        _, lo, hi = t.split(":")
        lo, hi = int(lo, 0), int(hi, 0)
        return rng.choice([lo, hi, 0 if lo <= 0 <= hi else lo, rng.randint(lo, hi)]) if edge \
            else rng.randint(lo, hi)
    bits = {"u64": 64, "i64": 64, "u32": 32, "i32": 32, "u16": 16, "i16": 16, "u8": 8, "i8": 8,
            "bool": 1}[t]
    if edge:
        v = rng.choice(EDGE + [rng.getrandbits(bits)])
    else:
        v = rng.getrandbits(bits) if rng.random() < 0.7 else rng.getrandbits(rng.randint(1, bits))
    v &= (1 << bits) - 1
    if t[0] == "i" and v >> (bits - 1):
        v -= 1 << bits
    return v


def reg_value(isa, t, v, rng):
    """Register image of a C value under the ABI (see selftest.abi_arg)."""
    small = {"u32": 32, "i32": 32, "u16": 16, "i16": 16, "u8": 8, "i8": 8, "bool": 1}
    if t in small:
        bits = small[t]
        if isa == "rv64":
            # LP64: 32-bit values sign-extended; narrower ones extended to 32 by their signedness
            if bits == 32:
                return refemu.u64(refemu.sx(v, 32))
            return refemu.u64(v)
        # AAPCS64: the bits above the type's width are unspecified
        return (rng.getrandbits(64) & ~((1 << bits) - 1) & refemu.MASK) | (v & ((1 << bits) - 1))
    return refemu.u64(v)


class Inputs:
    def __init__(self, regs, buffers):
        self.regs = regs          # register -> value
        self.buffers = buffers    # [(name, base, bytes, writable)]


def draw(pair, isa, rng, edge):
    """Inputs satisfying the precondition: scalar arguments by type, rejection sampling for the
    `where` facts (Python expressions over the C values of the argument registers)."""
    for _ in range(10000):
        inp, env = draw1(pair, isa, rng, edge)
        if all(eval(w, {}, dict(env)) for w in pair.get("where", [])):
            return inp, env
    raise RuntimeError("%s: precondition unsatisfiable by sampling" % pair["id"])


CALLEE_SAVED = {"rv64": ["s%d" % i for i in range(12)],
                "a64": ["x%d" % i for i in range(19, 30)]}
OTHER = {"rv64": ["t%d" % i for i in range(7)] + ["s%d" % i for i in range(12)] + ["gp", "tp"],
         "a64": ["x%d" % i for i in range(8, 30)]}


def draw1(pair, isa, rng, edge):
    env = {}
    # every register that is not an argument starts with a random value
    regs = {r: rng.getrandbits(64) for r in OTHER[isa]}
    for i in range(8):
        regs[arg_regs(isa)[i]] = rng.getrandbits(64)
    for a in pair.get("args", []):
        t = a["type"]
        if t.startswith("ptr:"):
            continue
        v = draw_scalar(t, rng, edge)
        env[a["reg"]] = v
        regs[a["reg"]] = reg_value(isa, t, v, rng)
    bufs = []
    may_alias = {tuple(x) for x in pair.get("may_alias", [])}
    for i, b in enumerate(pair.get("buffers", [])):
        n = int(eval(str(b["bytes"]), {}, dict(env)))  # corpus manifests are ours
        data = bytes(rng.getrandbits(8) for _ in range(n + 2 * GUARD))
        base = BUF0 + i * BUFSTEP
        align = b.get("align", 8)
        bufs.append([b["name"], base, data, b.get("access", "rw") == "rw", n, align])
    # aliasing allowed by the precondition: sometimes place the second buffer inside the first
    for p, q in may_alias:
        bp = next(x for x in bufs if x[0] == p)
        bq = next(x for x in bufs if x[0] == q)
        if rng.random() < 0.5 and bp[4] > 0:
            off = rng.randrange(0, bp[4], bq[5]) if bp[4] > bq[5] else 0
            bq[1] = None
            bq.append(bp[1] + GUARD + off)
    ptrs = {}
    for b in bufs:
        ptrs[b[0]] = b[6] if b[1] is None else b[1] + GUARD
    for a in pair.get("args", []):
        if a["type"].startswith("ptr:"):
            regs[a["reg"]] = ptrs[a["type"][4:]]
    return Inputs(regs, [(b[0], b[1], b[2], b[3]) for b in bufs if b[1] is not None]), env


def run_side(isa, img, fn, inp, stack=None, vregs=None):
    mem = refemu.Memory()
    for base, data in img.data:
        mem.map(base, data, writable=False)
    for _, base, data, w in inp.buffers:
        mem.map(base, data, writable=w)
    # only the declared stack is mapped (exactly on RV64, rounded to pages by unicorn on AArch64)
    size = STACK if stack is None else stack
    if size:
        mem.map(SP - size, bytes(size))
    regs = dict(inp.regs)
    regs["sp"] = SP
    if isa == "rv64":
        return refemu.rv64_run(img.code, img.entry(fn), regs, mem)
    return refemu.a64_run(img.code, img.entry(fn), regs, mem, vregs=vregs)


def observe(pair, isa, inp, res):
    """The observation: outs (masked to their width) and every buffer (with guards)."""
    obs = []
    for o in pair.get("outs", []):
        reg, _, w = o.partition(":")
        v = res.regs[reg]
        if w:
            v &= (1 << int(w)) - 1
        obs.append((o, v))
    for name, base, _, _ in inp.buffers:
        obs.append((name, res.mem[base]))
    # the ABI's callee-saved registers and sp are always observed
    for r in CALLEE_SAVED[isa] + ["sp"]:
        obs.append((r, res.regs[r]))
    return obs


def compare(pair, isa, imgs, inp):
    st = pair.get("stack")
    rl = run_side(isa, imgs[0], pair["left"].split(":")[1], inp, st)
    rr = run_side(isa, imgs[1], pair["right"].split(":")[1], inp, st)
    if rl.error or rr.error:
        return "error", "left: %s; right: %s" % (rl.error, rr.error)
    ol, orr = observe(pair, isa, inp, rl), observe(pair, isa, inp, rr)
    if ol != orr:
        diff = [k for (k, a), (_, b) in zip(ol, orr) if a != b]
        return "differ", "differ on " + ", ".join(diff)
    return "same", ""


def witness_of(inp, env):
    """The stored form of a distinguishing input: every register and buffer, so that it does not
    depend on how inputs are drawn."""
    return {"args": {k: hex(v) for k, v in env.items()},
            "regs": {k: hex(v) for k, v in sorted(inp.regs.items())},
            "buffers": [{"name": n, "base": hex(b), "data": d.hex(), "rw": w}
                        for n, b, d, w in inp.buffers]}


def witness_inputs(pair, isa, w):
    return Inputs({k: int(v, 16) for k, v in w["regs"].items()},
                  [(x["name"], int(x["base"], 16), bytes.fromhex(x["data"]), x["rw"])
                   for x in w["buffers"]])


IMAGES = {}


def image(dirpath, spec, isa):
    f = os.path.join(dirpath, spec.split(":")[0])
    if f not in IMAGES:
        IMAGES[f] = build.link(f, isa)
    return IMAGES[f]


def check_pair(pair, isa, dirpath, n):
    imgs = (image(dirpath, pair["left"], isa), image(dirpath, pair["right"], isa))
    label = pair["label"]
    if label == "semantic-negative" and "regs" in pair.get("witness", {}):
        st, why = compare(pair, isa, imgs, witness_inputs(pair, isa, pair["witness"]))
        if st == "differ":
            return True, "stored witness: " + why, None
        return False, "stored witness does not distinguish (%s %s)" % (st, why), None
    errors = 0
    for i in range(n):
        seed = zlib.crc32(("%s/%d" % (pair["id"], i)).encode())
        edge = i % 3 == 0
        inp, env = draw(pair, isa, random.Random(seed), edge)
        st, why = compare(pair, isa, imgs, inp)
        if st == "error":
            errors += 1
            if label == "equivalent":
                return False, "run %d: %s (inputs %s)" % (i, why, env), None
            continue
        if st == "differ":
            if label == "equivalent":
                return False, "run %d: %s (inputs %s)" % (i, why, env), None
            return True, "%s with %s" % (why, env), witness_of(inp, env)
    if label == "equivalent":
        return True, "%d runs agree" % n, None
    return False, "no distinguishing input in %d runs (%d errors)" % (n, errors), None


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("-n", type=int, default=1000)
    ap.add_argument("--write-witness", action="store_true")
    ap.add_argument("filter", nargs="*")
    a = ap.parse_args()
    bad = total = 0
    for man in sorted(glob.glob(os.path.join(CORPUS, "**", "pairs.json"), recursive=True)):
        dirpath = os.path.dirname(man)
        doc = json.load(open(man))
        changed = False
        for pair in doc["pairs"]:
            if a.filter and not any(f in pair["id"] for f in a.filter):
                continue
            total += 1
            ok, why, wit = check_pair(pair, doc["isa"], dirpath, a.n)
            print("%-4s %-48s %-17s %s" % ("ok" if ok else "FAIL", pair["id"], pair["label"], why))
            if not ok:
                bad += 1
            if wit and a.write_witness:
                pair["witness"] = wit
                changed = True
        if changed:
            with open(man, "w") as f:
                json.dump(doc, f, indent=1)
                f.write("\n")
    print("labels: %d pairs, %d not confirmed" % (total, bad))
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
