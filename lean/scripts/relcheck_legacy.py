#!/usr/bin/env python3
"""The former Python implementation of relcheck.py, kept for comparison
(`REL_PYTHON=1 lean/scripts/relcheck.py ...`); relcheck.py now runs `nocompiler-rel prove`.

Prove two RISC-V functions equivalent (docs/typed/relational.md).

    lean/scripts/relcheck.py LEFT.s[:fn] RIGHT.s[:fn] [--outs a0,a1] [--zone N]
                             [--pre LEAN_TERM ...] [--cert FILE] [--prove] [--keep DIR]

Each side is assembled and linked as the corpus harness does (clang, ld.lld), and its code
image, entry and size are read from the linked ELF. When the file carries a typed signature
for the function (`#: fn NAME ...`) and the Rust checker accepts it, its record is exported
against the image too.

Stage 1 (compiled `#eval`, seconds): a certificate is inferred (`Rel.infer`: cut points at the
loop heads, invariants from symbolic samples, facts by Houdini; untrusted) unless `--cert` gives
one, and the relational checker runs on it. Entry facts: `--pre`, plus, for a typed left side,
the bounds its signature implies (`Rel.sigBounds`). On a rejection the checker's reasons are
printed (`Rel.explain`).

Stage 2 (`--prove`): a module with the certificate states, and the kernel checks,

    theorem rel_ok : check codeL DL eL codeR DR eR cert = true      -- by decide +kernel
    theorem partial_equiv : PartialEquiv codeL DL eL codeR DR eR cert.Pre cert.obs

and, when both sides are typed,

    theorem chkL : fnL.check codeL = true   theorem chkR : fnR.check codeR = true
    theorem pre_ok : sigPreOk2 sigL sigR cert.pre = true
    theorem total_equiv : ... (Rel.equiv_of_sig: both runs finish, meet their signatures,
                              and agree on the observed registers and memory)

followed by `#print axioms`. Prints one JSON line with the verdicts and timings.

Straight-line pairs (no branch or jump but the final `ret`, untyped) go to the shared-graph
checker (`Rel.Dag`) first: one module proves, by native_decide,

    theorem dag_ok : dagCheck codeL DL eL codeR DR eR C = true
    theorem partial_equiv : PartialEquiv codeL DL eL codeR DR eR (RegionsOk C.regions) obs

where the precondition is that the regions are pairwise disjoint at entry: the left function's
`#:` signature's byte capabilities (or `--region REG:OFF:LEN`, which overrides them), plus the
stack zone `sp:-zone:zone`. When it fails, the general checker runs. `--no-dag` skips it. Typed
straight-line pairs take this path with `--dag`, or when both have more than 64 instructions.
"""
import argparse
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time

if "LD_LLD" not in os.environ:
    os.environ["LD_LLD"] = shutil.which("ld.lld-20") or shutil.which("ld.lld") or "ld.lld"
sys.path.insert(0, os.path.dirname(__file__))
import corpus  # noqa: E402
import relcert  # noqa: E402

ROOT = corpus.ROOT
LEAN = os.path.join(ROOT, "lean")
CHECKER = os.environ.get("NOCOMPILER_TYPED", os.path.join(ROOT, "target", "release", "nocompiler-typed"))
REGS = {"zero": 0, "ra": 1, "sp": 2, "gp": 3, "tp": 4, "t0": 5, "t1": 6, "t2": 7, "s0": 8, "fp": 8,
        "s1": 9, **{f"a{i}": 10 + i for i in range(8)}, **{f"s{i}": 16 + i for i in range(2, 12)},
        **{f"t{i}": 25 + i for i in range(3, 7)}}


def reg(name):
    name = name.strip()
    if name in REGS:
        return REGS[name]
    if re.fullmatch(r"x\d+", name):
        return int(name[1:])
    raise SystemExit(f"unknown register {name}")


def symbol(elf, fn):
    """Address and size of `fn` in the linked image."""
    out = subprocess.run([corpus.NM, "-S", "--defined-only", elf], capture_output=True, text=True).stdout
    syms = []
    for line in out.splitlines():
        f = line.split()
        if len(f) == 4:
            syms.append((int(f[0], 16), int(f[1], 16), f[2], f[3]))
        elif len(f) == 3:
            syms.append((int(f[0], 16), 0, f[1], f[2]))
    hit = [s for s in syms if s[3] == fn]
    if not hit:
        raise SystemExit(f"{fn}: not in {elf}")
    addr, size, _, _ = hit[0]
    if size == 0:  # no .size: up to the next code symbol
        later = sorted(a for a, _, t, n in syms if a > addr and t.lower() == "t" and not n.startswith("__rl_"))
        size = (later[0] - addr) if later else 0
    return addr, size


def labels(elf, addr, size):
    """The labels inside the function [addr, addr + size): name -> address."""
    out = subprocess.run([corpus.NM, "--defined-only", elf], capture_output=True, text=True).stdout
    labs = {}
    for line in out.splitlines():
        f = line.split()
        if len(f) == 3:
            a, name = int(f[0], 16), f[2]
            if name.startswith("__rl_"):
                name = "." + name[len("__rl_"):]
            if addr <= a < addr + max(size, 4):
                labs.setdefault(name, a)
    return labs


def side(spec, tag, tmp):
    src, _, fn = spec.partition(":")
    text = open(src, encoding="utf-8").read()
    if not fn:
        m = re.search(r"^#:\s*(?:\w+\s+)*fn\s+(\S+)", text, re.M) or re.search(r"^([A-Za-z_.$][\w.$]*):", text, re.M)
        if not m:
            raise SystemExit(f"{src}: name the function (FILE.s:fn)")
        fn = m.group(1)
    local = os.path.join(tmp, tag + ".s")
    # each assembler-local label (.Lxxx, not kept in the symbol table) gets a local symbol next to
    # it, so a certificate can name program points by label
    open(local, "w", encoding="utf-8").write(re.sub(
        r"^(\s*)(\.L[\w.$]+):", lambda m: f"{m.group(1)}{m.group(2)}:\n__rl_{m.group(2)[1:]}:", text, flags=re.M))
    obj = os.path.join(tmp, tag + ".o")
    r = subprocess.run([corpus.CLANG, *corpus.CFLAGS, local, "-o", obj], capture_output=True, text=True)
    if r.returncode:
        raise SystemExit(f"{src}: assembly failed\n{r.stderr}")
    elf, _ = corpus.link(local, obj, tmp, tag)
    if not elf:
        raise SystemExit(f"{src}: link failed")
    words = corpus.section_words(elf, ".text", tmp)
    base = corpus.section_addr(elf, ".text")
    addr, size = symbol(elf, fn)
    info = {"src": src, "fn": fn, "base": base, "words": words, "entry": addr, "size": size, "export": None,
            "elf": elf,
            "labels": labels(elf, addr, size)}
    signed = re.search(r"^#:\s*fn\s+" + re.escape(fn) + r"\b", text, re.M)
    if signed and not os.path.exists(CHECKER):
        print(f"warning: {src} has a signature for {fn} but {CHECKER} is missing "
              "(cargo build --release -p nocompiler-typed); treating it as untyped", file=sys.stderr)
    if signed and os.path.exists(CHECKER):
        exp = os.path.join(tmp, tag + ".export.lean")
        subprocess.run([CHECKER, "check", local, "--export-lean", exp, "--image", elf], capture_output=True)
        if os.path.exists(exp):
            body = open(exp, encoding="utf-8").read()
            ident = re.sub(r"[^A-Za-z0-9_]", "_", fn)
            if re.search(rf"^def fn_{ident} : Fn", body, re.M):
                ns = re.search(r"^namespace (\S+)", body, re.M).group(1)
                info["export"] = {"text": re.sub(r"^import .*$", "", body, flags=re.M), "ns": ns, "ident": ident}
    return info


def split_table(cert):
    """The certificate with its table entries as separate definitions `ref_i`."""
    i = cert.index("table := [") + len("table := ")
    depth, j, start, ents = 0, i, None, []
    while True:
        ch = cert[j]
        if ch in "([":
            depth += 1
            if depth == 2 and ch == "(":
                start = j
        elif ch in ")]":
            depth -= 1
            if depth == 1 and ch == ")" and start is not None:
                ents.append(cert[start:j + 1])
                start = None
            if depth == 0:
                break
        j += 1
    names = [f"ref_{k}" for k in range(len(ents))]
    return cert[:i] + "[" + ", ".join(names) + "]" + cert[j + 1:], ents


def code_def(name, s, typed):
    ws = ", ".join(f"0x{w:08x}#32" for w in s["words"])
    if typed:  # the region and entry the type checker's theorem is about
        dom = (f"def D{name} : Dom := [(fn{name}.entry, 4 * fn{name}.size)]\n"
               f"def e{name} : Word := fn{name}.entry\n")
    else:
        dom = (f"def D{name} : Dom := [(0x{s['entry']:x}, {s['size']})]\n"
               f"def e{name} : Word := 0x{s['entry']:x}\n")
    return f"def code{name} : Code := ⟨0x{s['base']:x}#64, #[{ws}]⟩\n" + dom


def header(L, R, typed):
    parts = ["import NoCompiler.Rel.InferTyped"]
    if typed:
        parts.append("import NoCompiler.Typed.Sound.Main")
    parts.append("set_option maxRecDepth 200000")
    parts.append("set_option maxHeartbeats 0")
    for s in (L, R):
        if s["export"] and typed:
            parts.append(s["export"]["text"])
    parts += ["namespace RelCheck", "open NoCompiler NoCompiler.Rel", ""]
    if typed:
        parts.append(f"open {L['export']['ns']} in\ndef sigL : Typed.Sig := sig_{L['export']['ident']}")
        parts.append(f"open {L['export']['ns']} in\ndef fnL : Typed.Fn := fn_{L['export']['ident']}")
        parts.append(f"open {R['export']['ns']} in\ndef sigR : Typed.Sig := sig_{R['export']['ident']}")
        parts.append(f"open {R['export']['ns']} in\ndef fnR : Typed.Fn := fn_{R['export']['ident']}")
    parts += [code_def("L", L, typed), code_def("R", R, typed)]
    return "\n".join(parts) + "\n"


MEM = os.environ.get("REL_MEM", "8G")


def run_lean(path, native, secs=None):
    """Run Lean on `path` in its own memory scope (REL_MEM, default 8G): a runaway inference or
    kernel check is killed instead of exhausting the machine. With `secs`, the scope (Lean and
    all its children) is also stopped after that many seconds."""
    t0 = time.time()
    cmd = ["lake", "lean", path] if native else ["lake", "env", "lean", path]
    limit = int(os.environ.get("REL_TIMEOUT", "3600"))
    if shutil.which("systemd-run"):
        props = ["-p", f"MemoryMax={MEM}", "-p", "MemorySwapMax=0"]
        if secs:
            props += ["-p", f"RuntimeMaxSec={secs}"]
        cmd = ["systemd-run", "--user", "--scope", "--quiet", *props,
               f"--setenv=PATH={os.environ.get('PATH', '')}", "--", *cmd]
    elif secs:
        cmd = ["timeout", "-k", "5", str(secs), *cmd]
    if secs:
        limit = secs + 60
    try:
        r = subprocess.run(cmd, cwd=LEAN, capture_output=True, text=True, timeout=limit)
    except subprocess.TimeoutExpired:
        return 124, f"error: timed out after {limit} s", round(time.time() - t0, 1)
    out = r.stdout + r.stderr
    if r.returncode in (137, -9) and "REL verdict" not in out:
        out += f"\nerror: out of memory (REL_MEM={MEM})"
    return r.returncode, out, round(time.time() - t0, 1)


RET = 0x00008067  # jalr x0, 0(ra)


def straight(s):
    """No branch or jump in the function but `ret` (the DAG checker's fragment)."""
    lo = (s["entry"] - s["base"]) // 4
    for w in s["words"][lo:lo + s["size"] // 4]:
        if (w & 0x7f) in (0x63, 0x6f) or ((w & 0x7f) == 0x67 and w != RET):
            return False
    return True


def region(text):
    r, off, n = text.split(":")
    return f"({reg(r)}, {int(off, 0)}, {int(n, 0)})"


def sig_regions(s):
    """The byte capabilities of the side's `#:` signature, as DAG regions `(reg, off, len)`
    (`nocompiler-rel sig`), and whether more than one of them is read-only (pairwise
    disjointness then also excludes aliased inputs, which the signature allows). None without a
    signature."""
    if not re.search(r"^#:\s*(?:\w+\s+)*fn\s+" + re.escape(s["fn"]) + r"\b", open(s["src"], encoding="utf-8").read(), re.M):
        return None
    rel = os.path.join(os.path.dirname(CHECKER), "nocompiler-rel")
    r = subprocess.run([rel, "sig", f"{s['src']}:{s['fn']}"], capture_output=True, text=True)
    if r.returncode:
        return None
    caps = json.loads(r.stdout)["regions"]
    return [f"({r_}, {o}, {n})" for r_, o, n, _ in caps], sum(1 for c in caps if not c[3]) > 1


def sig_inputs(s):
    """The input ranges of the side's `#:` signature, as DagN `Inputs` entries."""
    rel = os.path.join(os.path.dirname(CHECKER), "nocompiler-rel")
    r = subprocess.run([rel, "sig", f"{s['src']}:{s['fn']}"], capture_output=True, text=True)
    if r.returncode:
        return []
    return [f"({r_}, {o}#64, {m})" for r_, o, m in json.loads(r.stdout)["bounds"]]


def lemma_rules(path):
    """The rules of a lemma file (`nocompiler-rel lemmas --lean-rules`): (name, nvars, hyps, Lean
    `Rule` term, Lean statement, whether the file names a Lean proof) each."""
    rel = os.path.join(os.path.dirname(CHECKER), "nocompiler-rel")
    r = subprocess.run([rel, "lemmas", path, "--lean-rules"], capture_output=True, text=True)
    if r.returncode:
        raise SystemExit(f"{path}: {r.stderr.strip()}")
    props, named = {}, set()
    for l in r.stdout.splitlines():
        if l.startswith("PROP "):
            _, name, prop = l.split(" ", 2)
            props[name] = prop
        elif l.startswith("NAMED "):
            named.add(l.split(" ", 1)[1].strip())
    out = []
    for l in r.stdout.splitlines():
        if not l.startswith("RULE "):
            continue
        _, name, term = l.split(" ", 2)
        nvars = int(re.search(r"nvars := (\d+)", term).group(1))
        hs = re.search(r"hyps := \[([^\]]*)\]", term).group(1)
        hyps = re.findall(r"\((\d+), (\d+)\)", hs)
        out.append((name, nvars, hyps, term, props.get(name, ""), name in named))
    return out


# Tactics tried, in order, on a lemma whose file names no Lean proof. `omega` works on the
# statement moved to natural numbers (`bv_omega`); `bv_decide` sees `mulhUU` unfolded.
AUTO_TACTICS = [
    ("bv_decide", "intros\n  try simp only [NoCompiler.mulhUU] at *\n  bv_decide"),
    ("omega", "intros\n  bv_omega"),
]
LEMMA_IMPORTS = ["import NoCompiler.Machine", "import Std.Tactic.BVDecide"]
LEMMA_AXIOMS = {"propext", "Classical.choice", "Quot.sound", "Lean.ofReduceBool", "Lean.trustCompiler"}


def auto_lemma(name, prop, tmp):
    """Try each tactic of AUTO_TACTICS on the lemma (one Lean job at a time, REL_LEMMA_SECS
    seconds each, default 300). The theorem's text and the tactic that proved it, or None and
    the reasons."""
    secs = int(os.environ.get("REL_LEMMA_SECS", "300"))
    why = []
    for tname, tac in AUTO_TACTICS:
        thm = f"theorem RelLemma.{name} : {prop} := by\n  {tac}\n"
        f = os.path.join(tmp, f"lemma_{name}_{tname}.lean")
        open(f, "w", encoding="utf-8").write(
            "\n".join(LEMMA_IMPORTS) + "\nopen NoCompiler\n\n" + thm + f"#print axioms RelLemma.{name}\n")
        rc, out, t = run_lean(f, native=False, secs=secs)
        errs = [l for l in out.splitlines() if re.search(r"(^|: )error", l)]
        axs = re.findall(r"depends on axioms: \[([^\]]*)\]", out)
        bad = [x.strip() for ax in axs for x in ax.split(",") if x.strip() and x.strip() not in LEMMA_AXIOMS
               and not re.fullmatch(r"[\w.']+\._native\.bv_decide\.ax_\d+_\d+", x.strip())]
        if rc == 0 and not errs and axs and not bad and "sorry" not in out:
            return thm, tname, why
        if rc == 124:
            reason = f"stopped after {secs} s"
        elif errs:
            reason = re.sub(r"^.*?error: ", "", errs[0])[:160]
        else:
            reason = f"axioms {bad}" if bad else f"exit {rc}"
        why.append(f"{tname}: {reason}")
    return None, None, why


def write_slots(lemfile, open_lemmas, tmp):
    """A Lean file with a `sorry` slot per lemma no tactic proved, for a person or a language
    model to fill."""
    f = os.path.join(tmp, os.path.splitext(os.path.basename(lemfile))[0] + ".slots.lean")
    parts = ["\n".join(LEMMA_IMPORTS), "",
             f"/-! Proof slots for the lemmas of `{os.path.basename(lemfile)}` that have no Lean proof and",
             "that `bv_decide` and `omega` did not prove. Replace each `sorry` with a proof, put this",
             f"file next to `{os.path.basename(lemfile)}`, and add `(proof lean {os.path.basename(f)} NAME)`",
             "to each lemma; `nocompiler-rel lemmas FILE.lem --lean-check` checks the statements. -/",
             "", "open NoCompiler", ""]
    for name, prop, why in open_lemmas:
        parts.append(f"-- {name}: tried " + "; ".join(why))
        parts.append(f"theorem {name} : {prop} := by\n  sorry\n")
    open(f, "w", encoding="utf-8").write("\n".join(parts))
    return f


def lemma_proofs(path, tmp):
    """The lemmas' Lean proofs (`nocompiler-rel lemmas --emit-lean`): the imports, the text that
    states each proved lemma as `RelLemma.NAME`, and the names. None if there are none."""
    rel = os.path.join(os.path.dirname(CHECKER), "nocompiler-rel")
    out = os.path.join(tmp, "lemmas.lean")
    r = subprocess.run([rel, "lemmas", path, "--emit-lean", out], capture_output=True, text=True)
    if r.returncode or not os.path.exists(out):
        return None
    text = open(out, encoding="utf-8").read()
    lines = text.splitlines()
    imports = [l for l in lines if l.startswith("import ")]
    body = "\n".join(l for l in lines if not l.startswith("import ") and not l.startswith("#print axioms"))
    names = set(re.findall(r"^theorem RelLemma\.(\S+) :", text, re.M))
    return imports, body, names


def rules_valid(rules):
    """A Lean proof that each rule is valid, from its lemma's Lean proof `RelLemma.NAME`."""
    if not rules:
        return "theorem rules_valid : ∀ r ∈ rules, r.Valid := by\n  intro r hr; simp [rules] at hr\n"
    cases = []
    for name, nvars, hyps, *_ in rules:
        args = " ".join(f"(env {i})" for i in range(nvars))
        hs = " ".join(f"(h ({v}, {n}) (by simp))" for v, n in hyps)
        cases.append(f"  · intro env h; exact RelLemma.{name} {args} {hs}")
    pat = " | ".join(["rfl"] * len(rules))
    return ("theorem rules_valid : ∀ r ∈ rules, r.Valid := by\n"
            "  intro r hr\n"
            "  simp only [rules, List.mem_cons, List.not_mem_nil, or_false] at hr\n"
            f"  rcases hr with {pat}\n" + "\n".join(cases) + "\n")


def check_dagn(a, L, R, outs, zone, regs, tmp, result):
    """The normalizing shared-graph checker (`Rel.DagN`), for pairs the plain one rejects: column
    splits, overflow atoms, rules from `--lemmas`, input ranges from the signature. Proves
    `dagCheckN … = true` natively and, when every rule's lemma has a Lean proof, the theorem
    `partial_equiv` through `dagN_sound` (else the verdict is the checker's only)."""
    ins = sig_inputs(L)
    rules = lemma_rules(a.lemmas) if a.lemmas else []
    proofs = (lemma_proofs(a.lemmas, tmp) if any(r[5] for r in rules) else None) or ([], "", set())
    # who proves each lemma: its named Lean proof, else bv_decide or omega, else an open slot
    auto, open_lemmas, how = [], [], {}
    for name, _, _, _, prop, named in rules:
        if name in proofs[2]:
            how[name] = "named Lean proof"
            continue
        thm, tac, why = auto_lemma(name, prop, tmp)
        if thm:
            auto.append(thm)
            how[name] = tac
        else:
            open_lemmas.append((name, prop, why))
            how[name] = "open"
    if rules:
        result["lemma_proofs"] = how
    if open_lemmas:
        result["lemma_slots"] = write_slots(a.lemmas, open_lemmas, tmp)
    theorem = not open_lemmas
    head = header(L, R, False).replace("import NoCompiler.Rel.InferTyped", "import NoCompiler.Rel.DagNRun")
    if theorem and rules:
        # the lemmas' proofs go before RelCheck's namespace; their imports at the top
        imps = [l for l in dict.fromkeys(proofs[0] + (LEMMA_IMPORTS if auto else [])) if l not in head]
        head = "\n".join(imps) + "\n" + head
        text = proofs[1] + "\n\nopen NoCompiler\n\n" + "\n".join(auto)
        head = head.replace("namespace RelCheck", text + "\n\nnamespace RelCheck", 1)
    body = head + f"""open NoCompiler.Rel.DagN

def rules : List Rule := [{', '.join(r[3] for r in rules)}]
def C : DagCertN := {{ outs := {outs}, zone := {zone}, regions := [{', '.join(regs)}], inputs := [{', '.join(ins)}], rules := rules }}

theorem dagN_ok : dagCheckN codeL DL eL codeR DR eR C = true := by native_decide
"""
    if theorem:
        body += rules_valid(rules) + """
/-- Any two finished runs from the same entry state, where the regions are disjoint and the input
    words are within their bounds, end observably equal (results `outs`, memory outside the
    stack zone). -/
theorem partial_equiv : PartialEquiv codeL DL eL codeR DR eR (PreN C) ⟨C.outs, C.zone⟩ :=
  dagN_sound rules_valid dagN_ok
#print axioms partial_equiv
"""
    body += "end RelCheck\n"
    f = os.path.join(tmp, "DagN.lean")
    open(f, "w", encoding="utf-8").write(body)
    rc, out, secs = run_lean(f, native=True)
    errs = [l for l in out.splitlines() if re.search(r":\d+:\d+: error", l)]
    result["dagn_seconds"] = secs
    result["dagn_inputs"] = len(ins)
    result["dagn_rules"] = len(rules)
    result["dagn_module"] = f
    if errs:
        result["dagn_error"] = errs[0]
    ok = rc == 0 and not errs
    if ok and theorem:
        axs = re.findall(r"depends on axioms: \[([^\]]*)\]", out)
        std = {"propext", "Classical.choice", "Quot.sound", "Lean.ofReduceBool", "Lean.trustCompiler"}
        def allowed(x):
            return x in std or re.fullmatch(r"[\w.']+\._native\.(native_decide|bv_decide)\.ax_\d+_\d+", x)
        bad = [x.strip() for ax in axs for x in ax.split(",") if x.strip() and not allowed(x.strip())]
        if axs and not bad:
            result["dagn"] = "proved"
            result.update(proof="partial", mode="native", module=f,
                          pre=f"regions disjoint: [{', '.join(regs)}]; input bounds: [{', '.join(ins)}]")
            return "proved"
        result["dagn"] = "failed"
        result["dagn_error"] = f"unexpected axioms: {bad}" if bad else "no axioms line"
        return None
    result["dagn"] = "accepted" if ok else "rejected"
    if ok:
        result["dagn_note"] = ("dagCheckN accepts; lemmas without a Lean proof: "
                               + ", ".join(n for n, _, _ in open_lemmas)
                               + f"; fill the slots in {result['lemma_slots']} for a theorem")
    return "accepted" if ok else None


BV_SIMPS = ("List.cons.injEq, and_true, evalR, evalRW, evalSh, evalShW, evalBr, evalU, w32, bool64, "
            "sext32, zext32, Bv.iteW_eq, Bv.iteB_eq, Bv.sll_bv, Bv.srl_bv, Bv.sra_bv, Bv.sll32_bv, "
            "Bv.srl32_bv, Bv.sra32_bv, Bv.ror_bv, Bv.rol_bv, Bv.ror32_bv, Bv.rol32_bv")


EVP_SIMPS = ", ".join(f"Bv.evp_{c}" for c in ("var", "hv", "lit", "rop", "rwop", "uop", "sh", "shw", "ld", "b2w",
                                                "blit", "br", "bnot", "ite", "mvar", "st"))


class BvUnsupported(Exception):
    pass


def tm_parse(text):
    """Parse the `repr` of a `Tm` (or a list / list of pairs of them) into nested tuples."""
    toks = re.findall(r"\(|\)|\[|\]|,|[^\s()\[\],]+", text)
    pos = [0]

    def peek():
        return toks[pos[0]]

    def take():
        pos[0] += 1
        return toks[pos[0] - 1]

    def op():
        t = take()
        if t == "(":
            t = take()
            assert take() == ")"
        return t.split(".")[-1]

    def tm():
        t = take()
        if t == "(":
            x = tm()
            assert take() == ")"
            return x
        c = t.split(".")[-1]
        if c in ("var", "mvar"):
            return (c, int(take()))
        if c == "hv":
            return (c, take(), int(take()))
        if c == "lit":
            return (c, take())
        if c == "blit":
            return (c, take())
        if c in ("rop", "rwop", "br"):
            return (c, op(), tm(), tm())
        if c == "uop":
            return (c, op(), tm())
        if c in ("sh", "shw"):
            return (c, op(), tm(), int(take()))
        if c == "ld":
            return (c, op(), tm(), tm())
        if c in ("b2w", "bnot"):
            return (c, tm())
        if c == "ite":
            return (c, tm(), tm(), tm())
        if c == "st":
            return (c, int(take()), tm(), tm(), tm())
        raise BvUnsupported(c)

    def value():
        if peek() == "[":
            take()
            out = []
            while peek() != "]":
                out.append(value())
                if peek() == ",":
                    take()
            take()
            return out
        if peek() == "(" and "," in toks[pos[0]:pos[0] + 2000] and is_pair():
            take()
            a = value()
            assert take() == ","
            b = take()
            assert take() == ")"
            return (a, b)
        return tm()

    def is_pair():
        # a parenthesised `(term, bool)`: find the matching close paren and see a top-level comma
        depth, i = 0, pos[0]
        while i < len(toks):
            t = toks[i]
            if t in "([":
                depth += 1
            elif t in ")]":
                depth -= 1
                if depth == 0:
                    return False
            elif t == "," and depth == 1:
                return True
            i += 1
        return False

    v = value()
    return v


def tm_sort_b(t):
    return t[0] in ("blit", "br", "bnot") or (t[0] == "ite" and tm_sort_b(t[2]))


def tm_lean(t, rho="(entryEnv s)"):
    """The bit-vector (or Bool) expression `Tm.eval` computes for `t`, as Lean text."""
    c = t[0]
    f = lambda u: tm_lean(u, rho)
    if c == "var":
        return f"({rho}.w {t[1]})"
    if c == "lit":
        return f"({t[1]} : Word)"
    if c == "blit":
        return t[1]
    if c == "rop":
        return f"(evalR .{t[1]} {f(t[2])} {f(t[3])})"
    if c == "rwop":
        return f"(evalRW .{t[1]} {f(t[2])} {f(t[3])})"
    if c == "uop":
        return f"(evalU .{t[1]} {f(t[2])})"
    if c == "sh":
        return f"(evalSh .{t[1]} {f(t[2])} {t[3]})"
    if c == "shw":
        return f"(evalShW .{t[1]} {f(t[2])} {t[3]})"
    if c == "b2w":
        return f"(bool64 {f(t[1])})"
    if c == "br":
        return f"(evalBr .{t[1]} {f(t[2])} {f(t[3])})"
    if c == "bnot":
        return f"(!{f(t[1])})"
    if c == "ite":
        return f"(bif {f(t[1])} then {f(t[2])} else {f(t[3])})"
    raise BvUnsupported(c)


def bv_pre(a):
    """The precondition of `--bv`, as Lean on `entryEnv s` (registers of the entry state):
    `--sext r` (r = sext32 r) and `--range r:lo:hi` (signed)."""
    facts = []
    for x in [x for x in a.sext.split(",") if x]:
        w = f"((entryEnv s).w {reg(x)})"
        facts.append(f"{w} = sext32 {w}")
    for x in a.range:
        r, lo, hi = x.split(":")
        w = f"((entryEnv s).w {reg(r)})"
        facts.append(f"(BitVec.ofInt 64 ({int(lo, 0)})).sle {w} = true")
        facts.append(f"{w}.sle (BitVec.ofInt 64 ({int(hi, 0)})) = true")
    return " ∧ ".join(facts) if facts else "True"


def prove_bv(a, L, R, outs, tmp, result):
    """Loop-free functions (forward branches) by symbolic execution and `bv_decide`
    (`Rel/BvEquiv.lean`): explore both sides, then prove the observed registers equal on every
    pair of paths whose conditions hold under the precondition, one `bv_decide` per pair; the
    theorem through `bv_equiv`. Updates `result`; True if proved."""
    fuel = 4096
    olist = "[" + ", ".join(str(o) for o in outs) + "]"
    head = header(L, R, False).replace("import NoCompiler.Rel.InferTyped", "import NoCompiler.Rel.BvEquiv")
    # pass 1: the explored paths, printed
    pr = ""
    for side in ("L", "R"):
        pr += f"""#eval match Bv.exploreOut code{side} D{side} e{side} {fuel} {olist} with
  | some S => S.forM (m := IO) fun o => IO.println s!"BVPATH {side} {{Std.Format.pretty (repr o.1) 1000000}} @@ {{Std.Format.pretty (repr o.2) 1000000}}"
  | none => IO.println "BVNONE {side}"
"""
    f1 = os.path.join(tmp, "BvPaths.lean")
    open(f1, "w", encoding="utf-8").write(head + pr + "end RelCheck\n")
    rc, out, secs = run_lean(f1, native=False)
    result["bv_explore_seconds"] = secs
    if "BVNONE" in out or rc != 0:
        result["bv"] = "not applicable"
        result["bv_note"] = ("a side has a path that does not return with the entry memory (stores, loops, "
                             "unsupported instructions) or exploration failed")
        return False
    paths = {"L": [], "R": []}
    for l in out.splitlines():
        m = re.match(r"BVPATH ([LR]) (.*) @@ (.*)$", l)
        if m:
            paths[m.group(1)].append((m.group(2), m.group(3)))
    result["bv_paths"] = [len(paths["L"]), len(paths["R"])]
    if not paths["L"] or not paths["R"]:
        result["bv"] = "not applicable"
        return False
    pre = bv_pre(a)
    body = "open NoCompiler.Rel.Bv\n\n"
    for side in ("L", "R"):
        # each path its own definitions, so that case analyses move names, not terms
        for k, (o, c) in enumerate(paths[side]):
            body += f"def o{side}{k} : List Tm := {o}\ndef c{side}{k} : Path := {c}\n"
        items = ", ".join(f"(o{side}{k}, c{side}{k})" for k in range(len(paths[side])))
        body += f"def S{side} : List (List Tm × Path) := [{items}]\n"
        body += f"theorem explore{side} : exploreOut code{side} D{side} e{side} {fuel} {olist} = some S{side} := by native_decide\n"
    body += f"\ndef pre (s : State) : Prop := {pre}\n\n"
    names = []
    try:
        parsed = {k: [(tm_parse(o), tm_parse(c)) for o, c in v] for k, v in paths.items()}
        exprs = {k: [([tm_lean(t) for t in o], [(tm_lean(q[0]), q[1]) for q in c]) for o, c in v]
                 for k, v in parsed.items()}
    except (BvUnsupported, AssertionError, IndexError) as e:
        result["bv"] = "not applicable"
        result["bv_note"] = f"a term the bit-vector translation does not cover: {e}"
        return False

    def mem(k):
        p = "(.head _)"
        for _ in range(k):
            p = f"(.tail _ {p})"
        return p

    for i, (oL, cL) in enumerate(paths["L"]):
        for j, (oR, cR) in enumerate(paths["R"]):
            n = f"pair_{i}_{j}"
            names.append(n)
            eoL, ecL = exprs["L"][i]
            eoR, ecR = exprs["R"][j]
            # the conditions and the results through `evp` (Tm.rec: the kernel unfolds it cheaply)
            hs = [f"  have hL{k} := (Bv.B_evp _ _).symm.trans (hL _ {mem(k)})" for k in range(len(ecL))]
            hs += [f"  have hR{k} := (Bv.B_evp _ _).symm.trans (hR _ {mem(k)})" for k in range(len(ecR))]
            body += f"""theorem {n} (s : State) (hpre : pre s)
    (hL : Path.Holds (entryEnv s) cL{i}) (hR : Path.Holds (entryEnv s) cR{j}) :
    (oL{i}).map (·.W (entryEnv s)) = (oR{j}).map (·.W (entryEnv s)) := by
  unfold cL{i} cR{j} at *
  unfold oL{i} oR{j}
{chr(10).join(hs)}
  clear hL hR
  -- a step may already close the goal (contradicting path conditions): the rest runs on what is left
  all_goals (try simp only [List.map_cons, List.map_nil, Bv.W_evp, {EVP_SIMPS}] at *)
  all_goals (try simp only [pre] at hpre)
  all_goals (try simp only [{BV_SIMPS}] at *)
  all_goals bv_decide (config := {{ timeout := {int(os.environ.get("REL_SAT_SECS", "300"))} }})

"""
    nl, nr = len(paths["L"]), len(paths["R"])
    pat = lambda k: "rfl" if k == 1 else " | ".join(["rfl"] * k)
    body += f"""theorem agree : PairsAgree pre SL SR := by
  intro s hpre oL hoL oR hoR hpL hpR
  simp only [SL, SR, List.mem_cons, List.mem_nil_iff, or_false] at hoL hoR
  rcases hoL with {pat(nl)} <;> rcases hoR with {pat(nr)}
{chr(10).join(f'  · exact {n} s hpre hpL hpR' for n in names)}

/-- Any two finished runs from the same entry state satisfying `pre` return equal registers
    {olist} (and leave memory unchanged). -/
theorem partial_equiv : PartialEquiv codeL DL eL codeR DR eR pre ⟨{olist}, 0⟩ :=
  bv_equiv exploreL exploreR agree
#print axioms partial_equiv
"""
    f2 = os.path.join(tmp, "Bv.lean")
    open(f2, "w", encoding="utf-8").write(head + body + "end RelCheck\n")
    rc, out, secs = run_lean(f2, native=False, secs=int(os.environ.get("REL_BV_SECS", "1200")))
    result["bv_seconds"] = secs
    result["bv_module"] = f2
    errs = [l for l in out.splitlines() if re.search(r":\d+:\d+: error", l)]
    axs = re.findall(r"depends on axioms: \[([^\]]*)\]", out)
    std = {"propext", "Classical.choice", "Quot.sound", "Lean.ofReduceBool", "Lean.trustCompiler"}
    bad = [x.strip() for ax in axs for x in ax.split(",") if x.strip() and x.strip() not in std
           and not re.fullmatch(r"[\w.']+\._native\.(native_decide|bv_decide)\.ax_\d+_\d+", x.strip())]
    if rc == 0 and not errs and axs and not bad:
        result.update(bv="proved", proof="partial", mode="native", module=f2, pre=pre)
        return True
    result["bv"] = "failed"
    if errs:
        result["bv_error"] = errs[0][:400]
    elif rc == 124:
        result["bv_error"] = "timed out (REL_BV_SECS)"
    elif bad:
        result["bv_error"] = f"unexpected axioms {bad}"
    return False


def prove_dag(a, L, R, outs, zone, tmp, result):
    """The shared-graph checker and its theorem (`Rel.Dag.dag_sound`), natively. Updates `result`."""
    regs = [region(x) for x in a.region]
    if not a.region:
        got = sig_regions(L)
        if got:
            regs, ro_pairs = got
            result["regions_from"] = "signature"
            if ro_pairs:
                result["regions_note"] = ("the regions are taken pairwise disjoint, so read-only inputs "
                                          "that alias (allowed by the signature) are not covered")
    if zone:
        regs.append(f"(2, -{zone}, {zone})")
    dec = "decide +kernel" if a.kernel else "native_decide"
    head = header(L, R, False).replace("import NoCompiler.Rel.InferTyped", "import NoCompiler.Rel.DagSound")
    body = head + f"""open NoCompiler.Rel.Dag

def C : DagCert := {{ outs := {outs}, zone := {zone}, regions := [{', '.join(regs)}] }}

theorem dag_ok : dagCheck codeL DL eL codeR DR eR C = true := by {dec}

/-- Any two finished runs from the same entry state, where the regions are disjoint, end
    observably equal (results `outs`, memory outside the stack zone). -/
theorem partial_equiv : PartialEquiv codeL DL eL codeR DR eR (RegionsOk C.regions) ⟨C.outs, C.zone⟩ :=
  dag_sound dag_ok
#print axioms partial_equiv
end RelCheck
"""
    f = os.path.join(tmp, "Dag.lean")
    open(f, "w", encoding="utf-8").write(body)
    rc, out, secs = run_lean(f, native=not a.kernel)
    axs = re.findall(r"depends on axioms: \[([^\]]*)\]", out)
    errs = [l for l in out.splitlines() if re.search(r":\d+:\d+: error", l)]
    std = {"propext", "Classical.choice", "Quot.sound"}
    if not a.kernel:
        std |= {"Lean.ofReduceBool", "Lean.trustCompiler"}
    def allowed(x):
        return x in std or (not a.kernel and re.fullmatch(r"[\w.']+\._native\.native_decide\.ax_\d+_\d+", x))
    good = rc == 0 and not errs and axs and all(allowed(x.strip()) for ax in axs for x in ax.split(",") if x.strip())
    result["dag_seconds"] = secs
    result["dag"] = "proved" if good else "failed"
    if good:
        result.update(proof="partial", mode="kernel" if a.kernel else "native", module=f,
                      pre=f"regions disjoint: [{', '.join(regs)}]")
    elif errs:
        result["dag_error"] = errs[0]
    return good


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("left")
    ap.add_argument("right")
    ap.add_argument("--outs", default="a0", help="result registers compared on return (default a0)")
    ap.add_argument("--zone", type=int, default=None,
                    help="stack bytes below the entry sp not compared (default: the larger `stack` of the signatures, else 0)")
    ap.add_argument("--pre", action="append", default=[], help="an entry fact, a Lean `Tm` term")
    ap.add_argument("--sext", default="",
                    help="argument registers holding C `int`s, sign-extended by the LP64 ABI (e.g. a0,a1)")
    ap.add_argument("--range", action="append", default=[],
                    help="REG:LO:HI, a signed range of an argument register at entry (e.g. a2:-31:31)")
    ap.add_argument("--bv", action="store_true",
                    help="loop-free functions (forward branches, no stores): explore both sides and prove "
                         "the results equal per pair of paths with bv_decide (Rel/BvEquiv.lean)")
    ap.add_argument("--cert", help="a certificate to use instead of inferring one: text "
                    "(lean/scripts/relcert.py; e.g. the cert.txt a rejection leaves) or a Lean `Cert` term")
    ap.add_argument("--prove", action="store_true", help="prove the theorems (the certificate's check, the typed ones)")
    ap.add_argument("--kernel", action="store_true",
                    help="prove by the kernel alone (decide +kernel, the refutations as a table checked entry by "
                         "entry; axioms propext, Classical.choice, Quot.sound); default: native_decide, which "
                         "also trusts the Lean compiler (Lean.ofReduceBool)")
    ap.add_argument("--infer", choices=["rust", "lean"], default="rust",
                    help="who proposes a certificate when none is given: nocompiler-rel (sample runs, "
                         "default) or the Lean inference (symbolic samples)")
    ap.add_argument("--paths", action="store_true",
                    help="keep the segment-level certificate (do not split it into basic blocks)")
    ap.add_argument("--no-sty", action="store_true",
                    help="do not use the types at the cut points (unary facts)")
    ap.add_argument("--no-cap", action="store_true",
                    help="do not use the separation of the capabilities")
    ap.add_argument("--keep", help="keep the generated files in this directory")
    ap.add_argument("--region", action="append", default=[],
                    help="REG:OFF:LEN, a region the DAG checker's precondition declares disjoint from the "
                         "others (e.g. a0:0:40); the stack zone is added")
    ap.add_argument("--no-dag", action="store_true", help="do not try the straight-line (DAG) checker")
    ap.add_argument("--lemmas", help="a rewrite-lemma file (crates/nocompiler-rel) whose rules the "
                    "normalizing DAG checker may use")
    ap.add_argument("--dag", action="store_true",
                    help="use the DAG checker for a typed straight-line pair too (automatic when both have "
                         "more than 64 instructions)")
    a = ap.parse_args()

    # The DAG, normalizing-DAG (lemmas) and --bv paths run in Rust (`nocompiler-rel prove`, same
    # flags, same JSON). It answers "general" (exit 3) for pairs that need the path-based checker,
    # with the sides it built; that checker still runs here. REL_PYTHON=1: all in Python.
    rust = os.path.join(os.path.dirname(CHECKER), "nocompiler-rel")
    pre_result = {}
    sides = None
    if not os.environ.get("REL_PYTHON") and os.path.exists(rust):
        args = sys.argv[1:]
        if not a.keep:
            a.keep = tempfile.mkdtemp(prefix="relcheck-")
            args = args + ["--keep", a.keep]
        r = subprocess.run([rust, "prove", *args], capture_output=True, text=True)
        if r.returncode != 3:
            sys.stdout.write(r.stdout)
            sys.stderr.write(r.stderr)
            return r.returncode
        pre_result = json.loads(r.stdout.strip().splitlines()[-1])
        sides = pre_result.pop("sides")
        pre_result.pop("verdict", None)
        a.no_dag = True  # done in Rust

    tmp = a.keep or tempfile.mkdtemp(prefix="relcheck-")
    os.makedirs(tmp, exist_ok=True)
    if sides:
        L, R = sides["L"], sides["R"]
        for s_ in (L, R):
            s_["labels"] = {k: int(v) for k, v in s_["labels"].items()}
    else:
        L = side(a.left, "left", tmp)
        R = side(a.right, "right", tmp)
    typed = bool(L["export"] and R["export"])
    outs = [reg(x) for x in a.outs.split(",") if x]
    zone = a.zone
    if zone is None:
        zone = 0
        for s in (L, R):
            m = re.search(r"^#:\s*stack\s+(\d+)", open(s["src"], encoding="utf-8").read(), re.M)
            if m:
                zone = max(zone, int(m.group(1)))
            if s["export"]:
                m = re.search(r"stack := (\d+)", s["export"]["text"].split(f"def sig_{s['export']['ident']} : Sig", 1)[-1])
                if m:
                    zone = max(zone, int(m.group(1)))
    head = header(L, R, typed)
    sext = [f"(.br .beq (.var {reg(x)}) (.rwop .addw (.var {reg(x)}) (.lit 0)))" for x in a.sext.split(",") if x]
    rng = []
    for x in a.range:
        r, lo, hi = x.split(":")
        rng += [f"(.br .bge (.var {reg(r)}) (.lit (BitVec.ofInt 64 ({int(lo, 0)}))))",
                f"(.br .bge (.lit (BitVec.ofInt 64 ({int(hi, 0)}))) (.var {reg(r)}))"]
    pre = "[" + ", ".join(a.pre + sext + rng) + "]"
    auto_pre = "[]"
    if typed:
        caps = "" if a.no_cap else " ++ sigCapSeps sigL ++ sigCapSeps sigR"
        auto_pre = f"(sigBounds sigL ++ sigBounds sigR{caps}).eraseDups"
        pre = f"({pre} ++ {auto_pre})"
    result = {"left": f"{L['src']}:{L['fn']}", "right": f"{R['src']}:{R['fn']}", "typed": typed, "dir": tmp}
    result.update({k: v for k, v in pre_result.items() if k not in result})
    if a.bv:
        ok = prove_bv(a, L, R, outs, tmp, result)
        result["verdict"] = "accept" if ok else "reject"
        print(json.dumps(result))
        return 0 if ok else 1

    def prove(cert, weaker):
        """Stage 2: the theorems, proved by the kernel or natively. Updates `result`."""
        # stage 2: the kernel
        dec = "decide +kernel" if a.kernel else "native_decide"
        if a.kernel:
            cert_main, ents = split_table(cert)
            thms = "".join(f"def ref_{k} : List (Tm × Bool) × List Typed.Cert := {e}\n" for k, e in enumerate(ents))
            thms += f"""
    def cert : Cert := {cert_main}

    """
            thms += "".join(f"theorem tab_{k} : (refuteQuery ref_{k}.1).check ref_{k}.2 = true := by decide +kernel\n"
                            for k in range(len(ents)))
            tab = "⟨" + ", ".join([f"tab_{k}" for k in range(len(ents))] + ["trivial"]) + "⟩" if ents else "trivial"
            thms += f"""theorem tab_ok : TableOk cert.table := {tab}
    theorem rel_ok : checkV codeL DL eL codeR DR eR cert = true := by decide +kernel
    theorem rel_equiv : PartialEquiv codeL DL eL codeR DR eR
        (fun s => cert.Pre s ∧ cert.Uni codeL DL codeR DR eR s) cert.obs := checkV_soundU rel_ok tab_ok
    """
        else:
            thms = f"""
    @[irreducible] def cert : Cert := {cert}

    """ + ("" if typed else """theorem rel_ok : check codeL DL eL codeR DR eR cert = true := by native_decide
    theorem rel_equiv : PartialEquiv codeL DL eL codeR DR eR
        (fun s => cert.Pre s ∧ cert.Uni codeL DL codeR DR eR s) cert.obs := check_soundU rel_ok
    """)
        if not typed:
            thms += f"""theorem partial_equiv : PartialEquiv codeL DL eL codeR DR eR cert.Pre cert.obs :=
      rel_equiv.noUni (by {dec})
    #print axioms partial_equiv
    """
        if typed and not a.kernel:
            # one compiled evaluation for all the checks (each native_decide has a fixed cost)
            thms += """
    theorem all_ok : ((((fnL.check codeL && fnR.check codeR) && check codeL DL eL codeR DR eR cert) &&
        sigPreOk2 fnL.sig fnR.sig cert.pre) && cert.uniOkWith fnL fnR) = true := by native_decide
    theorem chkL : fnL.check codeL = true := (and5 all_ok).1
theorem chkR : fnR.check codeR = true := (and5 all_ok).2.1
theorem rel_ok' : check codeL DL eL codeR DR eR cert = true := (and5 all_ok).2.2.1
theorem pre_ok : sigPreOk2 fnL.sig fnR.sig cert.pre = true := (and5 all_ok).2.2.2.1
theorem uni_ok : cert.uniOkWith fnL fnR = true := (and5 all_ok).2.2.2.2
    theorem rel_equiv : PartialEquiv codeL DL eL codeR DR eR
        (fun s => cert.Pre s ∧ cert.Uni codeL DL codeR DR eR s) cert.obs := check_soundU rel_ok'
    """
        if typed:
            if a.kernel:
                thms += f"""
    theorem chkL : fnL.check codeL = true := by {dec}
    theorem chkR : fnR.check codeR = true := by {dec}
    theorem pre_ok : sigPreOk2 fnL.sig fnR.sig cert.pre = true := by {dec}
    theorem uni_ok : cert.uniOkWith fnL fnR = true := by {dec}
    """
            thms += f"""

    /-- Both functions finish, meet their signatures, and agree on what the caller observes. -/
    theorem total_equiv (T : Typed.TokEnv) (s : State) (a b : Typed.Val × Typed.TokFp)
        (heL : Entry DL eL s) (hpL : fnL.sig.Pre T a.1 a.2 s)
        (heR : Entry DR eR (s.setPc eR)) (hpR : fnR.sig.Pre T b.1 b.2 (s.setPc eR)) :
        (∃ sL sR, Run codeL DL s sL ∧ Run codeR DR (s.setPc eR) sR) ∧
        (∀ sL, Run codeL DL s sL → (fnL.sig.spec T).Done a s sL) ∧
        (∀ sR, Run codeR DR (s.setPc eR) sR → (fnR.sig.spec T).Done b (s.setPc eR) sR) ∧
        (∀ sL sR, Run codeL DL s sL → Run codeR DR (s.setPc eR) sR → cert.obs.Eq s sL sR) :=
      equiv_of_typed chkL chkR rfl rfl (by decide) (by decide) rel_equiv pre_ok uni_ok s a b heL hpL heR hpR
    #print axioms total_equiv
    """
            if weaker:
                thms += f"""
    theorem weaker_ok : sigWeaker fnL.sig fnR.sig = true := by {dec}

    /-- On every input of the left function: the right one asks no more. -/
    theorem total_equiv_left (T : Typed.TokEnv) (s : State) (a : Typed.Val × Typed.TokFp)
        (heL : Entry DL eL s) (hpL : fnL.sig.Pre T a.1 a.2 s) (heR : Entry DR eR (s.setPc eR)) :
        (∃ sL sR, Run codeL DL s sL ∧ Run codeR DR (s.setPc eR) sR) ∧
        (∀ sL, Run codeL DL s sL → (fnL.sig.spec T).Done a s sL) ∧
        (∀ sR, Run codeR DR (s.setPc eR) sR → (fnR.sig.spec T).Done a (s.setPc eR) sR) ∧
        (∀ sL sR, Run codeL DL s sL → Run codeR DR (s.setPc eR) sR → cert.obs.Eq s sL sR) :=
      equiv_of_typed_left chkL chkR rfl rfl (by decide) (by decide) rel_equiv pre_ok uni_ok weaker_ok s a
        heL hpL heR
    #print axioms total_equiv_left
    """
        f2 = os.path.join(tmp, "Stage2.lean")
        if not a.kernel:
            thms += '#eval IO.println s!"REL cert {cert.toLean}"\n#eval IO.println "REL end"\n'
        if typed:
            thms += '#eval IO.println s!"REL weaker {sigWeaker fnL.sig fnR.sig}"\n'
        open(f2, "w", encoding="utf-8").write(head + thms + "\nend RelCheck\n")
        rc, out, secs = run_lean(f2, native=not a.kernel)
        result["kernel_seconds"] = secs
        mc = re.search(r"^REL cert (.*?)^REL end", out, re.M | re.S)
        if mc:
            try:
                open(os.path.join(tmp, "cert.txt"), "w", encoding="utf-8").write(
                    relcert.cert_to_text(mc.group(1).strip(), L["labels"], R["labels"]))
                result["cert_text"] = os.path.join(tmp, "cert.txt")
            except Exception as e:  # noqa: BLE001
                result["cert_text_error"] = str(e)
        mw2 = re.search(r"^REL weaker (\w+)", out, re.M)
        if typed and mw2:
            result["pre_weaker"] = mw2.group(1) == "true"
        axs = re.findall(r"depends on axioms: \[([^\]]*)\]", out)
        errs = [l for l in out.splitlines() if re.search(r":\d+:\d+: error", l)]
        std = {"propext", "Classical.choice", "Quot.sound"}
        if not a.kernel:
            std |= {"Lean.ofReduceBool", "Lean.trustCompiler"}
        result["mode"] = "kernel" if a.kernel else "native"
        def allowed(x):
            return x in std or (not a.kernel and re.fullmatch(r"[\w.']+\._native\.native_decide\.ax_\d+_\d+", x))
        good = rc == 0 and not errs and axs and all(allowed(x.strip()) for ax in axs for x in ax.split(",") if x.strip())
        result["proof"] = ("total" if typed else "partial") if good else "failed"
        result["module"] = f2
        if errs:
            result["error"] = errs[0]
        return good

    # straight-line pairs: the DAG checker; for typed ones only on request (--dag) or when both
    # are large (the path checker's typed route is meant for loops)
    big = L["size"] > 256 and R["size"] > 256
    if not a.no_dag and not a.cert and (not typed or a.dag or big) and straight(L) and straight(R):
        if prove_dag(a, L, R, outs, zone, tmp, result):
            result["verdict"] = "accept"
            print(json.dumps(result))
            return 0
        regs = [region(x) for x in a.region] if a.region else (sig_regions(L) or ([], False))[0]
        if zone:
            regs = regs + [f"(2, -{zone}, {zone})"]
        got = check_dagn(a, L, R, outs, zone, regs, tmp, result)
        if got:
            result["verdict"] = "accept" if got == "proved" else "accept (checker)"
            print(json.dumps(result))
            return 0

    given = None
    if a.cert:
        given = open(a.cert, encoding="utf-8").read().strip()
        if not given.startswith("{"):
            try:
                given = relcert.text_to_cert(given, outs, zone, L["labels"], R["labels"])
            except SyntaxError as e:
                result.update(verdict="cert-error", error=str(e))
                print(json.dumps(result))
                return 2
    if a.cert and a.prove and not a.kernel:
        # annotations given: straight to the proof (one compiled check); stage 1 only for the
        # reasons of a rejection
        fast = (f"(let X0 : Cert := {given}\n  let A := {auto_pre}\n"
                f"  {{ X0 with pre := X0.pre ++ A, cuts := X0.cuts.map fun (C : Cut) => {{ C with facts := A ++ C.facts }} }})")
        if prove(fast, False):
            result["verdict"] = "accept"
            print(json.dumps(result))
            return 0
        result["proof"] = "failed"

    # stage 1
    if a.cert:
        # the signatures' entry facts are added; the table of refutations is built here
        make = (f"let X0 : Cert := {given}\n"
                f"  let A := {auto_pre}\n"
                f"  let X0 := {{ X0 with pre := X0.pre ++ A, cuts := X0.cuts.map fun (C : Cut) => {{ C with facts := A ++ C.facts }} }}\n"
                + (f"  let X := if check codeL DL eL codeR DR eR X0 then withTable codeL DL eL codeR DR eR X0 else X0\n"
                   if a.kernel else "  let X := X0\n") +
                f"  let ok := check codeL DL eL codeR DR eR X")
    elif a.infer == "rust":
        rel = os.path.join(os.path.dirname(CHECKER), "nocompiler-rel")
        if not os.path.exists(rel):
            raise SystemExit(f"{rel} is missing (cargo build --release -p nocompiler-rel)")
        t0 = time.time()
        rr = subprocess.run([rel, "infer", "--left", f"{L['elf']}:{L['entry']:#x}:{L['size']:#x}",
                             "--right", f"{R['elf']}:{R['entry']:#x}:{R['size']:#x}",
                             "--outs", ",".join(map(str, outs)), "--zone", str(zone)]
                            # a typed pair's precondition must follow from the signatures (sigPreOk2):
                            # no sample-based buffer facts, the signatures' bounds instead
                            + (["--no-buffer-facts"] if typed else []),
                            capture_output=True, text=True)
        result["propose_seconds"] = round(time.time() - t0, 2)
        differs = [l[2:] for l in rr.stderr.splitlines() if l.startswith("# differs")]
        texts = [t for t in rr.stdout.split("---\n") if t.strip()]
        cands = []
        for t in texts:
            try:
                cands.append(relcert.text_to_cert(t, outs, zone, L["labels"], R["labels"]))
            except SyntaxError:
                pass
        result["candidates"] = len(cands)
        if not cands:
            # nothing to check: the sample runs disagree, or no alignment of the loops was found
            result["verdict"] = "reject"
            result["why"] = differs or ["no certificate proposed (no alignment of the loops fits the sample runs)"]
            print(json.dumps(result))
            return 1
        uni = (f"(uniFor fnL fnR {'false' if a.no_cap else 'true'})"
               if typed and not a.no_sty else "(fun _ _ => [])")
        base = f"{{ outs := {outs}, zone := {zone} }}"
        if a.prove and not a.kernel:
            # one Lean run: the proof module picks the candidate (Houdini, check) and proves it
            pick = (f"(pickCert codeL DL eL codeR DR eR {auto_pre} {uni} {'true' if typed and not a.no_sty else 'false'} "
                    f"[{', '.join(cands)}] {base}).1")
            if prove(pick, False):
                result["verdict"] = "accept"
                print(json.dumps(result))
                return 0
            result["proof"] = "failed"
        # each candidate with the signatures' entry facts, the facts that are not inductive
        # dropped (Houdini), then the checker; then again with the types' unary facts
        make = (f"let A := {auto_pre}\n"
                f"  let U := {uni}\n"
                f"  let cands : List Cert := [{', '.join(cands)}]\n"
                f"  let prep := fun (u : Bool) (X0 : Cert) => houdini {{ X0 with pre := X0.pre ++ A, cuts := X0.cuts.map fun (C : Cut) => "
                f"{{ C with facts := A ++ C.facts, uniL := if u then U false C.pcL else [], uniR := if u then U true C.pcR else [] }} }} "
                f"codeL DL eL codeR DR eR 8\n"
                f"  let first := fun (u : Bool) => cands.foldl (fun (acc : Cert × Bool) (Y0 : Cert) => if acc.2 then acc else "
                f"let Y := prep u Y0; (Y, check codeL DL eL codeR DR eR Y)) ({base}, false)\n"
                f"  let r := first false\n"
                f"  let (X, ok) := if r.2 || !{'true' if typed and not a.no_sty else 'false'} then r else first true\n"
                # the kernel checks refutations from a table (only for kernel proofs)
                + (f"  let X := if ok then withTable codeL DL eL codeR DR eR X else X" if a.kernel else "  let X := X"))
    else:
        uni = (f"(uniFor fnL fnR {'false' if a.no_cap else 'true'})"
               if typed and not a.no_sty else "(fun _ _ => [])")
        blocks = "false" if a.paths else "true"
        table = "true" if a.kernel else "false"
        make = (f"let (X, ok, blk) := inferBlocks codeL DL eL codeR DR eR {outs} {zone} {pre} {uni} {blocks} {table}\n"
                f"  IO.println s!\"REL blocks {{blk}}\"")
    stage1 = head + f"""
#eval do
  {make}
  IO.println s!"REL verdict {{ok && {'checkV codeL DL eL codeR DR eR X' if a.kernel else 'true'}}}"
  {'IO.println s!"REL weaker {sigWeaker sigL sigR}"' if typed else 'pure ()'}
  {'IO.println s!"REL uniok {X.uniOkWith fnL fnR}"' if typed else 'pure ()'}
  if !X.cuts.isEmpty || ((loopCands codeL DL).isEmpty && (loopCands codeR DR).isEmpty) then
    IO.println s!"REL paths {{pathCount X codeL DL eL codeR DR eR}}"
  IO.println s!"REL unis {{(X.cuts.map fun (C : Cut) => C.uniL.length + C.uniR.length).foldl (· + ·) 0}}"
  IO.println s!"REL cert {{X.toLean}}"
  IO.println "REL end"
  -- (without cuts a loop cannot be explored: no reasons then)
  if !ok && (!X.cuts.isEmpty || ((loopCands codeL DL).isEmpty && (loopCands codeR DR).isEmpty)) then
    for l in explain codeL DL eL codeR DR eR X do IO.println s!"REL why {{l}}"
"""
    f1 = os.path.join(tmp, "Stage1.lean")
    open(f1, "w", encoding="utf-8").write(stage1)
    rc, out, secs = run_lean(f1, native=True)
    result["infer_seconds"] = secs
    m = re.search(r"^REL verdict (\w+)", out, re.M)
    if not m:
        err = next((l for l in out.splitlines() if "error" in l), out[-2000:])
        result.update(verdict="lean-error", error=err)
        print(json.dumps(result))
        return 2
    ok = m.group(1) == "true"
    cert = re.search(r"^REL cert (.*?)^REL end", out, re.M | re.S).group(1).strip()
    result["verdict"] = "accept" if ok else "reject"
    mp = re.search(r"^REL paths \((\d+), (\d+)\)", out, re.M)
    if mp:
        result["paths_max"], result["paths"] = int(mp.group(1)), int(mp.group(2))
    mu = re.search(r"^REL unis (\d+)", out, re.M)
    if mu:
        result["uni_facts"] = int(mu.group(1))
    muo = re.search(r"^REL uniok (\w+)", out, re.M)
    if typed and muo and muo.group(1) != "true":
        result["verdict"] = "reject"
        result["why"] = ["the types at the cuts do not entail the unary facts"]
        print(json.dumps(result))
        return 1
    mw = re.search(r"^REL weaker (\w+)", out, re.M)
    weaker = bool(mw and mw.group(1) == "true")
    if typed:
        result["pre_weaker"] = weaker
    mb = re.search(r"^REL blocks (\w+)", out, re.M)
    result["blocks"] = bool(mb and mb.group(1) == "true")
    result["nodes"] = cert.count("pcL :=")
    result["why"] = [relcert.explain_text(w) for w in re.findall(r"^REL why (.*)$", out, re.M)]
    open(os.path.join(tmp, "cert.lean"), "w", encoding="utf-8").write(cert + "\n")
    # the certificate as text: what to edit when it is rejected (then `--cert cert.txt`)
    try:
        open(os.path.join(tmp, "cert.txt"), "w", encoding="utf-8").write(
            relcert.cert_to_text(cert, L["labels"], R["labels"]))
        result["cert_text"] = os.path.join(tmp, "cert.txt")
    except Exception as e:  # noqa: BLE001
        result["cert_text_error"] = str(e)
    if not ok or not a.prove:
        if ok:
            result["cert"] = os.path.join(tmp, "cert.lean")
        print(json.dumps(result))
        return 0 if ok else 1

    good = prove(cert, weaker)
    print(json.dumps(result))
    return 0 if good else 1


if __name__ == "__main__":
    sys.exit(main())
