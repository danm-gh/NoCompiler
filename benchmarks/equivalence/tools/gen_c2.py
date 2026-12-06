"""Generate the C2 class (compiler pairs): corpus/src/kernels.c compiled by clang 15 and GCC 15 at
-O0, -O1, -O2, -O3, -Os and with target variants, one assembly file per configuration. Every
kernel's clang -O0 build is paired with each other build of it, and its GCC -O2 build with its
clang -O2 build. All pairs are labelled equivalent (the source is the same and its preconditions
exclude undefined behaviour); labels.py tests the labels.

    python3 benchmarks/equivalence/tools/gen_c2.py

GCC: the xPack bare-metal toolchains (riscv-none-elf-gcc 15.2.0, aarch64-none-elf-gcc 15.2.1),
paths from GCC_RV64 / GCC_A64 or ~/.local/opt/xpack-*. GCC's output is assembled by clang (as the
checker's driver does): the `.attribute arch` line, which clang 15 cannot parse, is dropped (the
driver's -march says the same) and `.base64` data is rewritten as `.byte`.
"""

import base64
import glob
import json
import os
import re
import sys

sys.path.insert(0, os.path.dirname(__file__))
import build  # noqa: E402
import gen_c0  # noqa: E402

ROOT = gen_c0.ROOT
SRC = gen_c0.SRC
HOME = os.path.expanduser("~")


def gcc(isa):
    env = {"rv64": "GCC_RV64", "a64": "GCC_A64"}[isa]
    pat = {"rv64": "xpack-riscv-none-elf-gcc-*/bin/riscv-none-elf-gcc",
           "a64": "xpack-aarch64-none-elf-gcc-*/bin/aarch64-none-elf-gcc"}[isa]
    if os.environ.get(env):
        return os.environ[env]
    found = sorted(glob.glob(os.path.join(HOME, ".local", "opt", pat)))
    if not found:
        raise SystemExit("no GCC for %s: set %s" % (isa, env))
    return found[-1]


COMMON = ["-S", "-ffreestanding", "-fno-builtin", "-fno-asynchronous-unwind-tables",
          "-fno-stack-protector"]
GCC_FLAGS = {"rv64": ["-march=rv64im_zba_zbb", "-mabi=lp64", "-mno-relax"],
             "a64": ["-march=armv8.2-a+dotprod+crc"]}
LEVELS = ["-O0", "-O1", "-O2", "-O3", "-Os"]

# name -> (compiler, flags, description)
def configs(isa):
    c = {}
    for lv in LEVELS:
        c["clang" + lv] = ("clang", [lv], "clang 15.0.7 " + lv)
        c["gcc" + lv] = ("gcc", [lv], "GCC 15.2 " + lv)
    if isa == "rv64":
        c["clang-O2-rv64im"] = ("clang", ["-O2", "-march=rv64im"],
                                "clang 15.0.7 -O2 -march=rv64im (no Zba/Zbb)")
        c["gcc-O2-rv64im"] = ("gcc", ["-O2", "-march=rv64im"], "GCC 15.2 -O2 -march=rv64im (no Zba/Zbb)")
    else:
        c["clang-O2-a53"] = ("clang", ["-O2", "-mcpu=cortex-a53"], "clang 15.0.7 -O2 -mcpu=cortex-a53")
        c["gcc-O3-n1"] = ("gcc", ["-O3", "-mtune=neoverse-n1"], "GCC 15.2 -O3 -mtune=neoverse-n1")
    return c


def b64_to_bytes(m):
    data = base64.b64decode(m.group(1))
    return "\t.byte\t" + ", ".join(str(x) for x in data)


def compile_cfg(isa, comp, flags, out):
    if comp == "clang":
        fl = [f for f in build.FLAGS[isa] if not (f.startswith("-march") and
                                                   any(g.startswith("-march") for g in flags))]
        build.run([build.CLANG] + fl + COMMON + flags + [SRC, "-o", out])
        return
    fl = [f for f in GCC_FLAGS[isa] if not (f.startswith("-march") and
                                             any(g.startswith("-march") for g in flags))]
    build.run([gcc(isa)] + fl + COMMON + ["-fno-tree-loop-distribute-patterns"] + flags +
              [SRC, "-o", out])
    text = open(out).read()
    text = re.sub(r"^\s*\.attribute\s+arch,.*\n", "", text, flags=re.M)
    text = re.sub(r'^\s*\.base64\s+"([^"]*)"', b64_to_bytes, text, flags=re.M)
    open(out, "w").write(text)


def main():
    for isa in ("rv64", "a64"):
        d = os.path.join(ROOT, "corpus", isa, "c2-kernels")
        os.makedirs(d, exist_ok=True)
        cfgs = configs(isa)
        for name, (comp, flags, _) in cfgs.items():
            compile_cfg(isa, comp, flags, os.path.join(d, "kernels_%s.s" % name))
        for name in cfgs:
            f = os.path.join(d, "kernels_%s.s" % name)
            build.link(f, isa)  # assembles and links the way the checker's driver does
            calls = re.findall(r"^\s+(?:call|tail|bl|b)\s+([A-Za-z_]\w*)\s*$", open(f).read(), re.M)
            if [c for c in calls if not c.startswith(".")]:
                raise SystemExit("%s %s calls %s" % (isa, name, calls))
        pairs = []
        kern = gen_c0.K(isa)
        cmp = [("clang-O0", n) for n in cfgs if n != "clang-O0"] + [("clang-O2", "gcc-O2")]
        for fn, (args, bufs, outs, where, ub) in kern.items():
            for l, r in cmp:
                pairs.append({
                    "id": "%s-c2-%s-%s-vs-%s" % (isa, fn[2:], l, r),
                    "class": "C2", "transformation": "compiler/%s-vs-%s" % (l, r),
                    "level": "advanced" if r.endswith(("-O3", "-n1")) else "medium",
                    "left": "kernels_%s.s:%s" % (l, fn), "right": "kernels_%s.s:%s" % (r, fn),
                    "label": "equivalent",
                    "args": args, "buffers": bufs, "where": where, "outs": outs, "stack": 512,
                    "pre": {"abi": gen_c0.ABI[isa], "ub": ub, "fp": "none"},
                    "source": "corpus/src/kernels.c: %s against %s" % (cfgs[l][2], cfgs[r][2]),
                    "notes": "stack: an upper bound on the bytes below the entry sp either side uses",
                })
        with open(os.path.join(d, "pairs.json"), "w") as f:
            json.dump({"isa": isa, "group": "c2-kernels", "pairs": pairs}, f, indent=1)
            f.write("\n")
        print(isa, len(cfgs), "builds,", len(pairs), "pairs")


if __name__ == "__main__":
    main()
