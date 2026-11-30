#!/usr/bin/env python3
"""A text format for relational certificates (docs/typed/relational.md), and its conversion to
and from the Lean `Rel.Cert` terms.

    relcert.py to-text  CERT.lean > cert.txt      # a Lean `Cert` term as text
    relcert.py to-lean  cert.txt  > cert.lean     # text as a Lean `Cert` term

The text is what a person or a language model edits when inference fails (`relcheck.py` writes
the last candidate as `cert.txt` and accepts it back with `--cert cert.txt`). Nothing in it is
trusted: the checker decides, the kernel re-checks.

    # comments
    outs a0                    result registers (default: relcheck's --outs)
    zone 16                    stack bytes below the entry sp not compared
    pre  a1 <u 2**61           an entry fact (over the entry registers)
    cut L .LBB0_1 R .LBB0_1    a cut: the left and right program points, each a label of its
                               file (.Lxxx or a symbol), label+offset, or an address (0x...)
      k 1 1                    visits that end a segment on each side (default 1 1)
      vars k s                 the cut's variables (names; v43 is variable 43)
      mem 1                    the common memory's variable (default: the cut's index + 1)
      L a0 = a0 + 8*a1 - 8*k   left register a0 at the cut (a0 alone: its entry value)
      L free t0 t1             left registers whose values do not matter at the cut (any other
                               register not given holds its entry value, which is checked)
      R a3 = s
      fact k != 0              a fact at the cut (proved on arrival, assumed after); the `pre`
                               facts are facts of every cut too
      slot L sp - 8 8 = s      a left stack slot: address, width, value
      uni L L.a0 & 7 == 0      a unary fact of the left side (L.a0: register a0 at the cut),
                               justified by the type at the point, not proved inductive
      flags baseR retL ...     baseR baseC retL nostepL nostepR
      carry v1000 = a0         a ghost variable's value from the previous node

Expressions: integers (decimal, 0x.., 2**k, negative), registers by ABI name (entry values),
L.reg / R.reg (registers at the cut, in unary facts), variables, + - * & | ^ ~, comparisons
== != <u <=u >u >=u <s <=s >s >=s, ! && || for conditions, and functions for the other
operations: sll(x, y) srl sra slt sltu min max minu maxu mulh mulhu div divu rem remu andn orn
xnor rol ror sh1add sh2add sh3add, addw(x, y) subw ... (32-bit), slli(x, n) srli srai rori,
slliw(x, n) ..., clz(x) ctz cpop sextb sexth zexth rev8 orcb, ld(M1, addr) lw(...) ...,
st8(M, addr, v), b2w(c), ite(c, x, y), M0 (entry memory), M1 ... (memory variables).
"""
import re
import sys

REGS = ["zero", "ra", "sp", "gp", "tp", "t0", "t1", "t2", "s0", "s1", "a0", "a1", "a2", "a3", "a4",
        "a5", "a6", "a7", "s2", "s3", "s4", "s5", "s6", "s7", "s8", "s9", "s10", "s11", "t3", "t4",
        "t5", "t6"]
REGIDX = {n: i for i, n in enumerate(REGS)}
REGIDX["fp"] = 8
REGIDX.update({f"x{i}": i for i in range(32)})

ROPS = ["add", "sub", "sll", "slt", "sltu", "xor", "srl", "sra", "or", "and", "mul", "mulh",
        "mulhsu", "mulhu", "div", "divu", "rem", "remu", "sh1add", "sh2add", "sh3add", "andn", "orn",
        "xnor", "max", "maxu", "min", "minu", "rol", "ror"]
RWOPS = ["addw", "subw", "sllw", "srlw", "sraw", "mulw", "divw", "divuw", "remw", "remuw", "adduw",
         "sh1adduw", "sh2adduw", "sh3adduw", "rolw", "rorw"]
UOPS = ["clz", "ctz", "cpop", "clzw", "ctzw", "cpopw", "sextb", "sexth", "zexth", "rev8", "orcb"]
SHOPS = ["slli", "srli", "srai", "rori", "slliuw"]
SHWOPS = ["slliw", "srliw", "sraiw", "roriw"]
LDOPS = ["lb", "lh", "lw", "ld", "lbu", "lhu", "lwu"]
BROPS = ["beq", "bne", "blt", "bge", "bltu", "bgeu"]
INFIX = {"add": "+", "sub": "-", "mul": "*", "and": "&", "or": "|", "xor": "^"}
M64 = 1 << 64

# ---------------------------------------------------------------- Lean terms -> trees


class LeanParser:
    """The subset of Lean that `Cert.toLean` prints."""

    def __init__(self, s):
        self.toks = re.findall(r"0x[0-9a-fA-F]+#64|:=|[{}\[\](),]|[A-Za-z_.][A-Za-z0-9_.']*|-?\d+", s)
        self.i = 0

    def peek(self):
        return self.toks[self.i] if self.i < len(self.toks) else None

    def take(self, t=None):
        tok = self.toks[self.i]
        if t is not None and tok != t:
            raise SyntaxError(f"expected {t}, got {tok}")
        self.i += 1
        return tok

    def value(self):
        t = self.peek()
        if t == "{":
            self.take("{")
            rec = {}
            while self.peek() != "}":
                k = self.take()
                self.take(":=")
                rec[k] = self.value()
                if self.peek() == ",":
                    self.take(",")
            self.take("}")
            return rec
        if t == "[":
            self.take("[")
            xs = []
            while self.peek() != "]":
                xs.append(self.value())
                if self.peek() == ",":
                    self.take(",")
            self.take("]")
            return xs
        if t == "(":
            self.take("(")
            if self.peek().startswith("."):
                name = self.take()[1:]
                args = []
                while self.peek() != ")":
                    args.append(self.value())
                self.take(")")
                return ("tm", name, args)
            xs = []
            while self.peek() != ")":
                xs.append(self.value())
                if self.peek() == ",":
                    self.take(",")
            self.take(")")
            return tuple(xs)
        self.take()
        if t.endswith("#64"):
            return int(t[:-3], 16)
        if t in ("true", "false"):
            return t == "true"
        if re.fullmatch(r"-?\d+", t):
            return int(t)
        return t.split(".")[-1]  # NoCompiler.ROp.add -> add


def tm_of_lean(v):
    """A parsed Lean term as a tree (tidied for printing)."""
    return tidy(tm_raw(v))


def tm_raw(v):
    """A parsed Lean term as a tree: ('var', i), ('hv', side, r), ('lit', w), (op, ...)."""
    _, name, args = v
    if name == "var":
        return ("var", args[0])
    if name == "hv":
        return ("hv", args[0], args[1])
    if name == "lit":
        return ("lit", args[0] % M64)
    if name == "blit":
        return ("blit", args[0])
    if name == "mvar":
        return ("mvar", args[0])
    if name in ("rop", "rwop", "br"):
        return (name, args[0], tm_raw(args[1]), tm_raw(args[2]))
    if name == "uop":
        return ("uop", args[0], tm_raw(args[1]))
    if name in ("sh", "shw"):
        return (name, args[0], tm_raw(args[1]), args[2])
    if name == "ld":
        return ("ld", args[0], tm_raw(args[1]), tm_raw(args[2]))
    if name in ("b2w", "bnot"):
        return (name, tm_raw(args[0]))
    if name == "ite":
        return ("ite", tm_raw(args[0]), tm_raw(args[1]), tm_raw(args[2]))
    if name == "st":
        return ("st", args[0], tm_raw(args[1]), tm_raw(args[2]), tm_raw(args[3]))
    raise ValueError(f"unknown term constructor {name}")


# ---------------------------------------------------------------- trees -> text


def lit_text(w):
    if w >= 1 << 63 and M64 - w <= 1 << 32:
        return f"-{M64 - w}"
    if w >= 1 << 16:
        for k in range(16, 64):
            if w == 1 << k:
                return f"2**{k}"
        return hex(w)
    return str(w)


def var_text(i, names):
    if i < 32:
        return REGS[i]
    return names.get(i, f"v{i}")


PREC = {"||": 1, "&&": 2, "cmp": 4, "|": 5, "^": 6, "&": 7, "+": 8, "-": 8, "*": 9}
CMP = {"beq": "==", "bne": "!=", "blt": "<s", "bge": ">=s", "bltu": "<u", "bgeu": ">=u"}


def tidy(t):
    """Cosmetic: drop `0 +` and `1 *` (the checker normalises anyway)."""
    if not isinstance(t, tuple):
        return t
    t = tuple(tidy(x) if isinstance(x, tuple) else x for x in t)
    if t[0] == "rop" and t[1] == "add":
        if t[2] == ("lit", 0):
            return t[3]
        if t[3] == ("lit", 0):
            return t[2]
    if t[0] == "rop" and t[1] == "mul":
        if t[2] == ("lit", 1):
            return t[3]
        if t[3] == ("lit", 1):
            return t[2]
    return t


def neg_small(t):
    """`k` when the term is the literal −k for a small k."""
    if t[0] == "lit" and t[1] >= 1 << 63 and M64 - t[1] <= 1 << 32:
        return M64 - t[1]
    return None


def text(t, names=None, prec=0):
    names = names or {}
    k = t[0]

    def wrap(s, p):
        return f"({s})" if p < prec else s

    if k == "var":
        return var_text(t[1], names)
    if k == "hv":
        return ("R." if t[1] else "L.") + REGS[t[2]]
    if k == "lit":
        s = lit_text(t[1])
        return f"({s})" if s.startswith("-") and prec > 0 else s
    if k == "blit":
        return "true" if t[1] else "false"
    if k == "mvar":
        return f"M{t[1]}"
    if k == "rop" and t[1] == "add":  # x + (−k) and x + (−k)·y as subtractions
        b = t[3]
        n = neg_small(b)
        if n is not None:
            return wrap(f"{text(t[2], names, 8)} - {n}", 8)
        if b[0] == "rop" and b[1] == "mul":
            n = neg_small(b[2])
            if n is not None:
                rhs = text(b[3], names, 10) if n == 1 else f"{n} * {text(b[3], names, 10)}"
                return wrap(f"{text(t[2], names, 8)} - {rhs}", 8)
    if k == "rop" and t[1] in INFIX:
        op = INFIX[t[1]]
        p = PREC[op]
        return wrap(f"{text(t[2], names, p)} {op} {text(t[3], names, p + 1)}", p)
    if k in ("rop", "rwop"):
        return f"{t[1]}({text(t[2], names)}, {text(t[3], names)})"
    if k == "uop":
        return f"{t[1]}({text(t[2], names)})"
    if k in ("sh", "shw"):
        return f"{t[1]}({text(t[2], names)}, {t[3]})"
    if k == "ld":
        return f"{t[1]}({text(t[2], names)}, {text(t[3], names)})"
    if k == "st":
        return f"st{t[1]}({text(t[2], names)}, {text(t[3], names)}, {text(t[4], names)})"
    if k == "b2w":
        return f"b2w({text(t[1], names)})"
    if k == "br":
        p = PREC["cmp"]
        return wrap(f"{text(t[2], names, p + 1)} {CMP[t[1]]} {text(t[3], names, p + 1)}", p)
    if k == "bnot":
        c = t[1]
        if c[0] == "br" and c[1] in ("bltu", "blt"):  # !(a < b) is b <= a
            p = PREC["cmp"]
            op = "<=u" if c[1] == "bltu" else "<=s"
            return wrap(f"{text(c[3], names, p + 1)} {op} {text(c[2], names, p + 1)}", p)
        return f"!{text(c, names, 10)}"
    if k == "ite":
        c, a, b = t[1], t[2], t[3]
        if a == ("blit", True):
            return wrap(f"{text(c, names, 1)} || {text(b, names, 2)}", 1)
        if b == ("blit", False):
            return wrap(f"{text(c, names, 2)} && {text(a, names, 3)}", 2)
        return f"ite({text(c, names)}, {text(a, names)}, {text(b, names)})"
    raise ValueError(k)


# ---------------------------------------------------------------- text -> trees


class ExprParser:
    def __init__(self, s, names):
        self.toks = re.findall(r"\*\*|<=u|>=u|<=s|>=s|<u|>u|<s|>s|==|!=|&&|\|\||[LR]\.[a-z0-9]+|"
                               r"0x[0-9a-fA-F]+|\d+|[A-Za-z_][A-Za-z0-9_]*|[-+*&|^~!(),]", s)
        if "".join(self.toks).replace(" ", "") != re.sub(r"\s+", "", s):
            raise SyntaxError(f"cannot read the expression: {s}")
        self.i = 0
        self.names = names

    def peek(self):
        return self.toks[self.i] if self.i < len(self.toks) else None

    def take(self, t=None):
        tok = self.peek()
        if tok is None or (t is not None and tok != t):
            raise SyntaxError(f"expected {t or 'more'}, got {tok}")
        self.i += 1
        return tok

    def parse(self):
        e = self.orx()
        if self.peek() is not None:
            raise SyntaxError(f"unexpected {self.peek()}")
        return e

    def orx(self):
        a = self.andx()
        while self.peek() == "||":
            self.take()
            a = ("ite", a, ("blit", True), self.andx())
        return a

    def andx(self):
        a = self.notx()
        while self.peek() == "&&":
            self.take()
            a = ("ite", a, self.notx(), ("blit", False))
        return a

    def notx(self):
        if self.peek() == "!":
            self.take()
            return ("bnot", self.notx())
        return self.cmp()

    def cmp(self):
        a = self.bor()
        op = self.peek()
        # (operator, swapped, negated): a <=u b is !(b <u a), as inference writes it
        table = {"==": ("beq", 0, 0), "!=": ("bne", 0, 0), "<s": ("blt", 0, 0), ">s": ("blt", 1, 0),
                 "<u": ("bltu", 0, 0), ">u": ("bltu", 1, 0), "<=s": ("blt", 1, 1),
                 ">=s": ("blt", 0, 1), "<=u": ("bltu", 1, 1), ">=u": ("bltu", 0, 1)}
        if op in table:
            self.take()
            b = self.bor()
            name, swap, neg = table[op]
            t = ("br", name, b, a) if swap else ("br", name, a, b)
            return ("bnot", t) if neg else t
        return a

    def binl(self, nxt, ops):
        a = nxt()
        while self.peek() in ops:
            op = self.take()
            a = ("rop", ops[op], a, nxt())
        return a

    def bor(self):
        return self.binl(self.bxor, {"|": "or"})

    def bxor(self):
        return self.binl(self.band, {"^": "xor"})

    def band(self):
        return self.binl(self.add, {"&": "and"})

    def add(self):
        return self.binl(self.mul, {"+": "add", "-": "sub"})

    def mul(self):
        return self.binl(self.unary, {"*": "mul"})

    def unary(self):
        t = self.peek()
        if t == "-":
            self.take()
            e = self.unary()
            if e[0] == "lit":
                return ("lit", (-e[1]) % M64)
            return ("rop", "sub", ("lit", 0), e)
        if t == "~":
            self.take()
            return ("rop", "xor", self.unary(), ("lit", M64 - 1))
        return self.atom()

    def atom(self):
        t = self.take()
        if t == "(":
            e = self.orx()
            self.take(")")
            return e
        if re.fullmatch(r"0x[0-9a-fA-F]+|\d+", t):
            v = int(t, 0)
            if self.peek() == "**":
                self.take()
                v = v ** int(self.take(), 0)
            return ("lit", v % M64)
        if re.fullmatch(r"[LR]\.[a-z0-9]+", t):
            return ("hv", t[0] == "R", REGIDX[t[2:]])
        if t in ("true", "false"):
            return ("blit", t == "true")
        if self.peek() == "(":
            self.take("(")
            args = []
            while self.peek() != ")":
                args.append(self.orx())
                if self.peek() == ",":
                    self.take(",")
            self.take(")")
            return self.call(t, args)
        if re.fullmatch(r"M\d+", t):
            return ("mvar", int(t[1:]))
        if t in REGIDX:
            return ("var", REGIDX[t])
        if t in self.names:
            return ("var", self.names[t])
        if re.fullmatch(r"v\d+", t):
            return ("var", int(t[1:]))
        raise SyntaxError(f"unknown name {t} (declare cut variables with `vars`)")

    def call(self, f, a):
        n = lambda e: e[1] if e[0] == "lit" else (_ for _ in ()).throw(SyntaxError(f"{f}: constant expected"))
        if f in ROPS:
            return ("rop", f, a[0], a[1])
        if f in RWOPS:
            return ("rwop", f, a[0], a[1])
        if f in UOPS:
            return ("uop", f, a[0])
        if f in SHOPS:
            return ("sh", f, a[0], n(a[1]))
        if f in SHWOPS:
            return ("shw", f, a[0], n(a[1]))
        if f in LDOPS:
            return ("ld", f, a[0], a[1])
        if re.fullmatch(r"st\d+", f):
            return ("st", int(f[2:]), a[0], a[1], a[2])
        if f == "b2w":
            return ("b2w", a[0])
        if f == "ite":
            return ("ite", a[0], a[1], a[2])
        raise SyntaxError(f"unknown function {f}")


def lean(t):
    k = t[0]
    if k == "var":
        return f"(.var {t[1]})"
    if k == "hv":
        return f"(.hv {'true' if t[1] else 'false'} {t[2]})"
    if k == "lit":
        return f"(.lit 0x{t[1]:x}#64)"
    if k == "blit":
        return f"(.blit {'true' if t[1] else 'false'})"
    if k == "mvar":
        return f"(.mvar {t[1]})"
    if k in ("rop", "rwop", "br"):
        return f"(.{k} .{t[1]} {lean(t[2])} {lean(t[3])})"
    if k == "uop":
        return f"(.uop .{t[1]} {lean(t[2])})"
    if k in ("sh", "shw"):
        return f"(.{k} .{t[1]} {lean(t[2])} {t[3]})"
    if k == "ld":
        return f"(.ld .{t[1]} {lean(t[2])} {lean(t[3])})"
    if k == "st":
        return f"(.st {t[1]} {lean(t[2])} {lean(t[3])} {lean(t[4])})"
    if k in ("b2w", "bnot"):
        return f"(.{k} {lean(t[1])})"
    if k == "ite":
        return f"(.ite {lean(t[1])} {lean(t[2])} {lean(t[3])})"
    raise ValueError(k)


# ---------------------------------------------------------------- certificates


def point_text(pc, labels):
    """A program point: its label when it has one (the address as a comment), else the address."""
    names = sorted(n for n, a in (labels or {}).items() if a == pc)
    local = [n for n in names if n.startswith(".")]
    return (local or names or [None])[0] or hex(pc)


def resolve_point(tok, labels):
    """A program point written as a hex address, a label, or label+offset."""
    if re.fullmatch(r"0x[0-9a-fA-F]+|\d+", tok):
        return int(tok, 0)
    m = re.fullmatch(r"([^+]+)(?:\+(0x[0-9a-fA-F]+|\d+))?", tok)
    name = m.group(1)
    if not labels or name not in labels:
        known = ", ".join(sorted(labels or {})) or "none"
        raise SyntaxError(f"unknown label {name} (labels: {known})")
    return labels[name] + (int(m.group(2), 0) if m.group(2) else 0)


def cert_to_text(s, labelsL=None, labelsR=None):
    """A Lean `Cert` term (as `Cert.toLean` prints it) as text. The table is left out: the
    driver rebuilds it."""
    c = LeanParser(s).value()
    out = ["# relational certificate (lean/scripts/relcert.py); the checker decides, the kernel re-checks"]
    out.append("outs " + " ".join(REGS[r] for r in c.get("outs", [])))
    out.append(f"zone {c.get('zone', 0)}")
    for f in c.get("pre", []):
        out.append("pre  " + text(tm_of_lean(f)))
    for k, C in enumerate(c.get("cuts", [])):
        names = {}
        pcL = "ret" if C.get("retL") else point_text(C["pcL"], labelsL)
        pcR = point_text(C["pcR"], labelsR)
        out.append("")
        note = f"    # {hex(C['pcL'])} ~ {hex(C['pcR'])}" if not C.get("retL") else f"    # ~ {hex(C['pcR'])}"
        out.append(f"cut L {pcL} R {pcR}{note}")
        if (C.get("kL", 1), C.get("kR", 1)) != (1, 1):
            out.append(f"  k {C['kL']} {C['kR']}")
        if C.get("vars"):
            out.append("  vars " + " ".join(f"v{v}" for v in C["vars"]))
        if C.get("mem", 0) != k + 1:
            out.append(f"  mem {C['mem']}")
        for side, key in (("L", "regsL"), ("R", "regsR")):
            regs = dict(C.get(key, []))
            free = [r for r in range(1, 32) if r not in regs]
            if free:
                out.append(f"  {side} free " + " ".join(REGS[r] for r in free))
            for r, e in C.get(key, []):
                if tm_of_lean(e) != ("var", r):
                    out.append(f"  {side} {REGS[r]} = {text(tm_of_lean(e), names)}")
        for side, key in (("L", "slotsL"), ("R", "slotsR")):
            for a, w, v in C.get(key, []):
                out.append(f"  slot {side} {text(tm_of_lean(a), names)} {w} = {text(tm_of_lean(v), names)}")
        pres = [tm_of_lean(f) for f in c.get("pre", [])]
        for f in C.get("facts", []):
            if tm_of_lean(f) not in pres:  # the entry facts hold at every cut (added back on reading)
                out.append("  fact " + text(tm_of_lean(f), names))
        for side, key in (("L", "uniL"), ("R", "uniR")):
            for f in C.get(key, []):
                out.append(f"  uni {side} " + text(tm_of_lean(f), names))
        flags = [f for f in ("baseR", "baseC") if C.get(f)]
        flags += [f"no{f}" for f in ("stepL", "stepR") if C.get(f, True) is False]
        if flags:
            out.append("  flags " + " ".join(flags))
        for v, e in C.get("carry", []):
            out.append(f"  carry v{v} = {text(tm_of_lean(e), names)}")
    return "\n".join(out) + "\n"


def text_to_cert(src, outs=None, zone=None, labelsL=None, labelsR=None):
    """Text as a Lean `Cert` term. `outs`/`zone` are the defaults when the text has none."""
    c = {"outs": outs, "zone": zone, "pre": [], "cuts": []}
    cut = None
    names = {}
    nxt = [200]

    def expr(s):
        return ExprParser(s, names).parse()

    for ln, raw in enumerate(src.splitlines(), 1):
        line = raw.split("#", 1)[0].rstrip()
        if not line.strip():
            continue
        try:
            w = line.split()
            head = w[0]
            rest = line.strip()[len(head):].strip()
            if head == "outs":
                c["outs"] = [REGIDX[r] for r in w[1:]]
            elif head == "zone":
                c["zone"] = int(w[1], 0)
            elif head == "pre":
                c["pre"].append(expr(rest))
            elif head == "cut":
                m = re.fullmatch(r"L\s+(\S+)\s+R\s+(\S+)", rest)
                if not m:
                    raise SyntaxError("cut L <pc|ret> R <pc>")
                names = {}
                cut = {"pcL": 0 if m.group(1) == "ret" else resolve_point(m.group(1), labelsL),
                       "retL": m.group(1) == "ret", "pcR": resolve_point(m.group(2), labelsR), "kL": 1, "kR": 1, "vars": [], "mem": len(c["cuts"]) + 1,
                       "regsL": [], "regsR": [], "slotsL": [], "slotsR": [], "facts": [], "uniL": [],
                       "uniR": [], "baseR": False, "baseC": False, "stepL": True, "stepR": True, "carry": []}
                c["cuts"].append(cut)
            elif cut is None:
                raise SyntaxError(f"`{head}` outside a cut")
            elif head == "k":
                cut["kL"], cut["kR"] = int(w[1]), int(w[2])
            elif head == "vars":
                for v in w[1:]:
                    if v in REGIDX:
                        raise SyntaxError(f"{v} is a register name")
                    if re.fullmatch(r"v\d+", v) and int(v[1:]) >= 32:
                        i = int(v[1:])
                    else:
                        i = nxt[0]
                        nxt[0] += 1
                    if i < 32:
                        raise SyntaxError("cut variables are at least 32")
                    names[v] = i
                    cut["vars"].append(i)
            elif head == "mem":
                cut["mem"] = int(w[1])
            elif head in ("L", "R") and w[1] == "keep":
                pass  # the default
            elif head in ("L", "R") and w[1] == "free":
                cut["free" + head] = cut.get("free" + head, set()) | {REGIDX[r] for r in w[2:]}
            elif head in ("L", "R"):
                r, e = rest.split("=", 1)
                cut["regs" + head].append((REGIDX[r.strip()], expr(e)))
            elif head == "slot":
                m = re.fullmatch(r"([LR])\s+(.*)\s+(\d+)\s*=\s*(.*)", rest)
                if not m:
                    raise SyntaxError("slot L|R <address> <width> = <value>")
                cut["slots" + m.group(1)].append((expr(m.group(2)), int(m.group(3)), expr(m.group(4))))
            elif head == "fact":
                cut["facts"].append(expr(rest))
            elif head == "uni":
                cut["uni" + w[1]].append(expr(rest[1:].strip()))
            elif head == "flags":
                for f in w[1:]:
                    if f in ("baseR", "baseC"):
                        cut[f] = True
                    elif f in ("nostepL", "nostepR"):
                        cut[f[2:]] = False
                    elif f == "retL":
                        cut["retL"] = True
                    else:
                        raise SyntaxError(f"unknown flag {f}")
            elif head == "carry":
                v, e = rest.split("=", 1)
                v = v.strip()
                i = names[v] if v in names else int(v[1:])
                cut["carry"].append((i, expr(e)))
            else:
                raise SyntaxError(f"unknown line `{head}`")
        except (SyntaxError, KeyError, ValueError, IndexError) as e:
            raise SyntaxError(f"line {ln}: {e}: {raw.strip()}") from None

    for C in c["cuts"]:
        # registers not mentioned keep their entry values (proved on arrival), unless `free`
        for side in ("L", "R"):
            have = {r for r, _ in C["regs" + side]}
            C["regs" + side] += [(r, ("var", r)) for r in range(1, 32)
                                 if r not in have and r not in C.get("free" + side, set())]
        # the entry facts hold at every cut (they speak of the entry values only)
        C["facts"] = c["pre"] + [f for f in C["facts"] if f not in c["pre"]]

    def lst(xs, f):
        return "[" + ", ".join(f(x) for x in xs) + "]"

    def cut_lean(C):
        return ("{ " + f"pcL := 0x{C['pcL']:x}#64, pcR := 0x{C['pcR']:x}#64, kL := {C['kL']}, kR := {C['kR']}, "
                f"vars := {lst(C['vars'], str)}, mem := {C['mem']}, "
                f"regsL := {lst(C['regsL'], lambda q: f'(({q[0]} : Reg), ({lean(q[1])} : Tm))')}, "
                f"regsR := {lst(C['regsR'], lambda q: f'(({q[0]} : Reg), ({lean(q[1])} : Tm))')}, "
                f"facts := {lst(C['facts'], lambda t: f'({lean(t)} : Tm)')}, "
                f"slotsL := {lst(C['slotsL'], lambda q: f'(({lean(q[0])} : Tm), {q[1]}, ({lean(q[2])} : Tm))')}, "
                f"slotsR := {lst(C['slotsR'], lambda q: f'(({lean(q[0])} : Tm), {q[1]}, ({lean(q[2])} : Tm))')}, "
                f"baseR := {str(C['baseR']).lower()}, baseC := {str(C['baseC']).lower()}, "
                f"retL := {str(C['retL']).lower()}, stepL := {str(C['stepL']).lower()}, "
                f"stepR := {str(C['stepR']).lower()}, "
                f"carry := {lst(C['carry'], lambda q: f'({q[0]}, {lean(q[1])})')}, "
                f"uniL := {lst(C['uniL'], lean)}, uniR := {lst(C['uniR'], lean)} " + "}")

    outs = c["outs"] if c["outs"] is not None else [10]
    zone = c["zone"] if c["zone"] is not None else 0
    typed = lambda t: f"({lean(t)} : Tm)"  # long list literals lose the expected type
    return ("{ " + f"outs := {lst(outs, str)}, zone := {zone}, pre := {lst(c['pre'], typed)}, "
            f"cuts := {lst(c['cuts'], cut_lean)} " + "}")


def explain_text(line):
    """A rejection reason with its Lean terms written as text."""
    out, i = [], 0
    while i < len(line):
        j = line.find("(.", i)
        if j < 0:
            out.append(line[i:])
            break
        out.append(line[i:j])
        d, k = 0, j
        while k < len(line):
            d += {"(": 1, ")": -1}.get(line[k], 0)
            if d == 0:
                break
            k += 1
        try:
            out.append(text(tm_of_lean(LeanParser(line[j:k + 1]).value())))
        except Exception:  # noqa: BLE001  (a truncated term: leave it as it is)
            out.append(line[j:k + 1])
        i = k + 1
    return "".join(out)


def main():
    if len(sys.argv) != 3 or sys.argv[1] not in ("to-text", "to-lean"):
        print(__doc__)
        return 2
    src = open(sys.argv[2], encoding="utf-8").read()
    print(cert_to_text(src) if sys.argv[1] == "to-text" else text_to_cert(src), end="")
    return 0


if __name__ == "__main__":
    sys.exit(main())
