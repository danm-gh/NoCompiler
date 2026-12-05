"""What the film shows on its blocks, sheets and the bench screen.

Everything here is read from the repository at build time, so the code on
screen is the code in the repo:

- block faces: RISC-V assembly from examples/ (`asm_lines`);
- source sheets: C and Rust from examples/ (`source_lines`);
- the bench screen: the checker's output, as recorded in
  examples/rust-typed/fixtures/borrowck_uaf/README.md and by running
  `nocompiler equiv prove` on examples/rel/fixmath (see README.md);
- the engraving: the statement of `Fn.check_sound` in lean/.

No bpy here: textures.py and scene.py both import it.
"""

import os
import re

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.abspath(os.path.join(HERE, "..", "..", ".."))


def repo(*p):
    return os.path.join(REPO, *p)


def asm_lines(path, func=None, keep_comments=False, limit=None):
    """Instructions and labels of one function, re-indented for a block face."""
    out, inside = [], func is None
    for raw in open(repo(path)):
        line = raw.rstrip("\n")
        s = line.strip()
        if func and s == f"{func}:":
            inside = True
            out.append(s)
            continue
        if not inside or not s:
            continue
        if s.startswith(".Lfunc_end") or s.startswith(".size"):
            break
        if s.startswith("#:"):
            continue
        if s.startswith("#"):
            if keep_comments:
                out.append("  " + s)
            continue
        if s.startswith(".") and not s.endswith(":"):
            continue  # directives
        if s.endswith(":"):
            out.append(s)
            continue
        s = re.sub(r"\s+#.*$", "", s)
        op, _, rest = s.partition("\t") if "\t" in s else s.partition(" ")
        out.append(f"  {op.strip():<7}{', '.join(a.strip() for a in rest.split(','))}" if rest else f"  {op.strip()}")
        if limit and len(out) >= limit:
            break
    return out


def source_lines(path, start=None, end=None, limit=40):
    lines = open(repo(path)).read().splitlines()
    if start:
        i = next(k for k, l in enumerate(lines) if start in l)
        lines = lines[i:]
    if end:
        j = next(k for k, l in enumerate(lines) if end in l)
        lines = lines[: j + 1]
    return [l.replace("\t", "    ") for l in lines[:limit]]


# ---------------------------------------------------------------- blocks
# Each block: name, title (the function), lines. Height follows the line count.

BUG_LINES = [  # rustc's code for the safe function, from the fixture's README
    "  sw     s0, 0(a0)     # Box::new(value)",
    "  call   ...dealloc    # drop(row)",
    "  lw     a0, 0(s1)     # **alias",
]
BUG_DEALLOC, BUG_LW = 1, 2   # line indices

# TFLite Micro's RoundingDivideByPOT: clang 15 -O3 and gpt-6.2-sol's rewrite
# (examples/rel/tflm/README.md: 12 -> 8 instructions, 7.04 -> 5.03 modeled
# cycles on the SiFive U74)
RD = "rounding_divide_by_pot"
O3_FILE = "examples/rel/tflm/rdpot_O3.s"
AI_FILE = "examples/rel/tflm/rdpot_widened.s"


def blocks():
    b = {
        "bug": ("borrowck_soundness_bug", BUG_LINES),
        "o3": ("RoundingDivideByPOT  ·  clang -O3", asm_lines(O3_FILE, RD)[1:]),
        "ai": ("RoundingDivideByPOT  ·  AI agent", asm_lines(AI_FILE, RD)[1:]),
    }
    # the workshop's everyday blocks: other functions from examples/
    generic = [
        ("examples/rel/sum.s", "sum"),
        ("examples/rel/alias_l.s", None),
        ("examples/rel/copysum_l.s", None),
        ("examples/rel/diamonds_l.s", None),
        ("examples/rel/sumalign_l.s", None),
        ("examples/rel/tflm/requant_O3.s", None),
    ]
    for i, (p, fn) in enumerate(generic):
        lines = asm_lines(p, fn)
        if fn is None:
            labels = [l for l in lines if l.endswith(":") and not l.startswith(".")]
            fn = labels[0][:-1] if labels else os.path.basename(p)[:-2]
            lines = asm_lines(p, fn)
        lines = lines[1:9]
        b[f"g{i}"] = (fn, lines)
    return b


# ---------------------------------------------------------------- sheets

RUST_BUG = source_lines("examples/rust-typed/fixtures/borrowck_uaf/src/main.rs",
                        start="pub fn borrowck_soundness_bug", end="**alias")


def sheets():
    s = {
        "rust": ("borrowck_uaf/src/main.rs", RUST_BUG + ["}"]),
        "c0": ("fix16_mul.c", source_lines("examples/rel/fixmath/fix16_mul.c", start="fix16_t fix16_mul", limit=22)),
        "c1": ("rdpot.c", source_lines("examples/rel/tflm/rdpot.c", start="rounding_divide_by_pot", limit=22)),
        "c2": ("requant.c", source_lines("examples/rel/tflm/requant.c", start="MultiplyByQuantizedMultiplier", limit=22)),
        "c3": ("set.rs", source_lines("examples/rust-typed/set.rs", start="fn ", limit=22)),
    }
    return s


# ---------------------------------------------------------------- the engraving

def theorem():
    """`Fn.check_sound`'s statement, up to `:= by`."""
    src = open(repo("lean/NoCompiler/Typed/Sound/Main.lean")).read().splitlines()
    i = next(k for k, l in enumerate(src) if l.startswith("theorem Fn.check_sound "))
    out = []
    for l in src[i:]:
        out.append(l.replace(":= by", "").rstrip())
        if ":= by" in l:
            break
    return out


# ---------------------------------------------------------------- the bench screen

REJECT_CMD = [
    "$ nocompiler compile \\",
    "    --manifest-path examples/rust-typed/fixtures/borrowck_uaf/Cargo.toml \\",
    "    --function borrowck_soundness_bug -o /tmp/borrowck_uaf",
]
REJECT_OUT = [
    ("red", "borrowck_soundness_bug: REJECTED .../annotated.s:193:"),
    ("red", "  [mem-bounds] no capability provably covers"),
    ("red", "  the 4-byte access at q2"),
]

# A real run in examples/rel/tflm (README.md, "What is real"); the timing is
# the one that run printed.
EQUIV_CMD = [
    "$ L=$(nocompiler equiv link rdpot_O3.s:rounding_divide_by_pot o3)",
    "$ R=$(nocompiler equiv link rdpot_widened.s:rounding_divide_by_pot ai)",
    "$ nocompiler equiv check --left $L --right $R \\",
    "    --sext a0,a1 --range a1:0:31",
]
EQUIV_OUT = [
    ("green", "equal by the Rust checker (45 atoms, 54 values, 508.645971ms)"),
    ("dim", ""),
    ("dim", "Lean: theorem widened_equiv :"),
    ("dim", "  PartialEquiv baseline (dom baseline) entry"),
    ("dim", "    widened (dom widened) entry pre ⟨[Reg.a0], 0⟩"),
    ("dim", "  (examples/rel/tflm/rdpot_Proof.lean)"),
]

if __name__ == "__main__":
    for k, (t, ls) in blocks().items():
        print(f"== {k}: {t} ({len(ls)} lines)")
        print("\n".join(ls))
    for k, (t, ls) in sheets().items():
        print(f"== sheet {k}: {t} ({len(ls)} lines)")
    print("\n".join(theorem()))
