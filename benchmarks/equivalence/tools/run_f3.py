"""F3 runner: run the relational checker on corpus pairs and record one JSON line per
(pair, mode, stage) in a results file. Heavy stages run through nc-lean (memory cap, timeout),
one at a time. The checker is not changed; this only drives `nocompiler equiv`.

    python3 benchmarks/equivalence/tools/run_f3.py --out RESULTS.jsonl [--subset FILE]
        [--modes automatic,assisted] [--stages rust,native,kernel] [--timeout S] [FILTER...]

Modes (benchmarks/equivalence/F3.md):
  automatic  the pair's own precondition as checker flags (outs, stack zone, RV64 sign-extended
             32-bit arguments and argument ranges, fixed-size disjoint buffers as regions);
             nothing else.
  assisted   when automatic did not reach a native theorem for an `equivalent` pair: the same
             flags plus, in turn, each alternative the checker offers (other route, other
             inference, a supplied certificate corpus/<isa>/<group>/assist/<pair id>.cert);
             the first that reaches a theorem is recorded.
  typed      only on request (`--modes typed`), never mixed with the two above: the same flags as
             automatic, on the annotated copies corpus/<isa>/<group>/typed/<file> (`#:` signatures
             and loop invariants, checked by the typed checker; typed-annotations.md lists them).
             A pair runs when both sides have a signature there.
  reference  not run here: tools/reference.py classifies whether the pair's statement is
             expressible in the checker's logic.

Stages:
  rust    `equiv check` (RV64 straight-line Rust checker, not part of the trusted path)
  native  `equiv prove --prove`: inference, Lean checker, theorem by native_decide
  kernel  `equiv prove --prove --kernel` (only after a native theorem)

A results file is appended to; records already in it (same pair, mode, stage, variant) are
skipped, so an interrupted run resumes.
"""

import argparse
import glob
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time

TOOLS = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(TOOLS)
REPO = os.path.dirname(os.path.dirname(ROOT))
CORPUS = os.path.join(ROOT, "corpus")
NC = os.environ.get("NOCOMPILER", os.path.join(REPO, "target", "release", "nocompiler"))
NC_LEAN = os.environ.get("NC_LEAN", os.path.expanduser("~/.local/bin/nc-lean"))
TIME = "/usr/bin/time"


def load_pairs(filters, subset):
    want = None
    if subset:
        want = [x.split("#")[0].strip() for x in open(subset)]
        want = [x for x in want if x]
    out = []
    for man in sorted(glob.glob(os.path.join(CORPUS, "**", "pairs.json"), recursive=True)):
        doc = json.load(open(man))
        for p in doc["pairs"]:
            if want is not None and p["id"] not in want:
                continue
            if filters and not any(f in p["id"] for f in filters):
                continue
            p = dict(p, isa=doc["isa"], group=doc["group"], dir=os.path.dirname(man))
            out.append(p)
    if want is not None:
        missing = set(want) - {p["id"] for p in out}
        if missing:
            raise SystemExit("subset names unknown pairs: %s" % sorted(missing))
    return out


def side(p, which, typed=False):
    f, fn = p[which].split(":")
    path = os.path.join(p["dir"], "typed", f) if typed else os.path.join(p["dir"], f)
    return "%s:%s" % (os.path.relpath(path, REPO), fn)


def annotated(p):
    """Both sides have a signature in the pair's annotated copies (typed mode)."""
    for which in ("left", "right"):
        f, fn = p[which].split(":")
        path = os.path.join(p["dir"], "typed", f)
        if not os.path.exists(path):
            return False
        if not re.search(r"^#:\s*fn\s+%s\b" % re.escape(fn), open(path).read(), re.M):
            return False
    return True


def flags(p):
    """The pair's precondition and observation as checker flags, and the differences between
    what the manifest states and what the flags can say (`mismatch`)."""
    isa = p["isa"]
    fl, mismatch, facts = [], [], []
    outs = []
    for o in p.get("outs", []):
        reg, _, w = o.partition(":")
        outs.append(reg)
        if w:
            mismatch.append("out %s observed in full (manifest: low %s bits)" % (reg, w))
    fl += ["--outs", ",".join(outs)]
    if p.get("stack"):
        fl += ["--zone", str(p["stack"])]
    if isa == "rv64":
        mismatch.append("callee-saved registers not observed (manifest: observed)")
        sext = [a["reg"] for a in p.get("args", []) if a["type"] in ("i32", "u32")]
        if sext:
            fl += ["--sext", ",".join(sext)]
        for a in p.get("args", []):
            t = a["type"]
            if t.startswith("count:"):
                fl += ["--range", "%s:0:%s" % (a["reg"], t.split(":")[1])]
            elif t.startswith("range:"):
                _, lo, hi = t.split(":")
                fl += ["--range", "%s:%d:%d" % (a["reg"], int(lo, 0), int(hi, 0))]
            elif t in ("u8", "u16", "i8", "i16", "bool"):
                bits = {"u8": 8, "u16": 16, "i8": 8, "i16": 16, "bool": 1}[t]
                lo, hi = (0, (1 << bits) - 1) if t[0] in "ub" else (-(1 << (bits - 1)), (1 << (bits - 1)) - 1)
                fl += ["--range", "%s:%d:%d" % (a["reg"], lo, hi)]
    else:
        # AAPCS64: the bits above a narrow argument are unspecified, as the checker assumes
        for a in p.get("args", []):
            t = a["type"]
            if t.startswith("count:"):
                facts.append("%s <=u %s" % (a["reg"], t.split(":")[1]))
            elif t.startswith("range:"):
                _, lo, hi = t.split(":")
                facts += ["%s >=s %d" % (a["reg"], int(lo, 0)), "%s <=s %d" % (a["reg"], int(hi, 0))]
    # buffers: no wraparound, pairwise disjoint unless in may_alias (entry facts for the path
    # checker); fixed-size ones also as DAG regions
    alias = {frozenset(pr) for pr in p.get("may_alias", [])}
    aliased = {n for pr in p.get("may_alias", []) for n in pr}
    ptr = {a["type"][4:]: a["reg"] for a in p.get("args", []) if a["type"].startswith("ptr:")}
    bufs = [b for b in p.get("buffers", []) if b["name"] in ptr]
    for b in bufs:
        facts.append("%s <=u %s + %s" % (ptr[b["name"]], ptr[b["name"]], b["bytes"]))
    for i, b in enumerate(bufs):
        for c in bufs[i + 1:]:
            if frozenset((b["name"], c["name"])) in alias:
                continue
            pb, pc = ptr[b["name"]], ptr[c["name"]]
            facts.append("%s + %s <=u %s || %s + %s <=u %s" % (pb, b["bytes"], pc, pc, c["bytes"], pb))
    for b in bufs:
        if b["name"] in aliased:
            continue
        try:
            n = int(str(b["bytes"]), 0)
        except ValueError:
            continue
        r = "%s:0:%d" % (ptr[b["name"]], n)
        if isa == "a64" and b.get("access") == "ro":
            r += ":ro"
        fl += ["--region", r]
    for w in p.get("where", []):
        fact = where_fact(p, w)
        if fact is None:
            mismatch.append("entry fact %r not given to the checker" % w)
        else:
            facts.append(fact)
    lean = to_checker(p["isa"], facts)
    if lean is None:
        mismatch.append("entry facts %s not translatable" % facts)
    else:
        for f in lean:
            fl += ["--pre", f]
    return fl, mismatch


def to_checker(isa, facts):
    """Certificate-notation facts as `--pre` values: unchanged on AArch64, Lean terms on RV64."""
    if isa == "a64" or not facts:
        return list(facts)
    with tempfile.NamedTemporaryFile("w", suffix=".txt", delete=False) as f:
        f.write("outs a0\nzone 0\n" + "".join("pre %s\n" % x for x in facts))
    try:
        r = subprocess.run([NC, "equiv", "cert", "to-lean", f.name], capture_output=True, text=True)
    finally:
        os.unlink(f.name)
    m = re.search(r"pre := \[(.*)\], cuts", r.stdout)
    if not m:
        return None
    terms = re.findall(r"\((\(.*?\)) : Tm\)", m.group(1))
    return terms if len(terms) == len(facts) else None


def where_fact(p, w):
    """A manifest entry fact in certificate notation, or None. Handles `X % 2**k == 0` and `X <= Y` (signed when both are signed)."""
    types = {a["reg"]: a["type"] for a in p.get("args", [])}
    m = re.fullmatch(r"\s*(\w+)\s*%\s*(\d+)\s*==\s*0\s*", w)
    if m and int(m.group(2)) & (int(m.group(2)) - 1) == 0:
        text = "%s & %d == 0" % (m.group(1), int(m.group(2)) - 1)
    else:
        m = re.fullmatch(r"\s*(\w+)\s*<=\s*(\w+)\s*", w)
        if not m:
            return None
        signed = all(types.get(r, "u")[0] in "ir" for r in m.groups())
        text = "%s <=%s %s" % (m.group(1), "s" if signed else "u", m.group(2))
    return text


def run_cmd(cmd, timeout, heavy):
    """Run under nc-lean (heavy) and /usr/bin/time; return (exit, wall, peak_kb, stdout, stderr)."""
    with tempfile.NamedTemporaryFile("r", suffix=".time") as tf:
        full = [TIME, "-f", "%e %M", "-o", tf.name]
        if heavy:
            full += [NC_LEAN, "-t", str(timeout), "-m", "8G", "--"]
        else:
            full += ["timeout", str(timeout)]
        t0 = time.time()
        r = subprocess.run(full + cmd, capture_output=True, text=True, cwd=REPO)
        wall = time.time() - t0
        peak = None
        try:
            last = open(tf.name).read().strip().splitlines()[-1].split()
            peak = int(last[1])
        except (IndexError, ValueError):
            pass
    return r.returncode, wall, peak, r.stdout, r.stderr


def parse_json(out):
    for line in reversed(out.strip().splitlines()):
        line = line.strip()
        if line.startswith("{"):
            try:
                return json.loads(line)
            except ValueError:
                pass
    return None


def route_of(j):
    if not j:
        return None
    if j.get("dag") == "proved":
        return "dag"
    if j.get("dagn") in ("proved", "accepted"):
        return "dagn"
    if j.get("bv"):
        return "bv"
    m = j.get("module") or ""
    return "path" if m else None


def cert_pre(j):
    f = (j or {}).get("cert_text")
    if f and os.path.exists(f):
        return [l[4:].strip() for l in open(f) if l.startswith("pre ")]
    return []


STUCK = re.compile(r"exploration failed|stuck at|unsupported|not supported|unknown instruction|"
                   r"left the function|jump out", re.I)
NOCERT = re.compile(r"no certificate proposed|no Rust certificate proposed|invariant fails|"
                    r"no alignment", re.I)
DIFFER = re.compile(r"differ|one side returns|memory equal: false|random sample", re.I)


def outcome(rec):
    """One word for the result of a run; failures split by the first reason the checker gives:
    rejected-stuck (an instruction, flag or control transfer the checker cannot follow, or a
    loop in the straight-line Rust checker), rejected-nocert (inference found no certificate),
    rejected-differ (the checker found differing observations on some path), rejected-other."""
    tail = rec.get("stderr_tail", "")
    if rec["exit"] == 124 or "timed out" in tail:
        return "timeout"
    if rec["exit"] in (137, -9) or "out of memory" in tail.lower() or "oom" in tail.lower():
        return "oom"
    st = rec.get("status")
    if st == "proved":
        return "theorem-" + (rec.get("proof_mode") or "native")
    if st == "checker-accepted":
        return "checker-accepted"
    if st == "unknown":
        if rec.get("not_applicable"):
            return "not-applicable"
        why = " ".join(rec.get("why") or [])
        if not why and "cert_text" in rec.get("secs_keys", []):
            return "rejected-nocert"
        for name, rx in (("stuck", STUCK), ("nocert", NOCERT), ("differ", DIFFER)):
            if rx.search(why):
                return "rejected-" + name
        return "rejected-other"
    return st or "tool-error"


def run_stage(p, mode, stage, variant, extra, timeout, keep):
    fl, mismatch = flags(p)
    tmp = tempfile.mkdtemp(prefix="f3-", dir=os.environ.get("F3_TMP"))
    try:
        if stage == "rust":
            if p["isa"] != "rv64":
                return None
            ls = []
            for w, tag in (("left", "l"), ("right", "r")):
                r = subprocess.run([NC, "equiv", "link", side(p, w), tmp, tag], capture_output=True,
                                   text=True, cwd=REPO)
                if r.returncode:
                    return {"exit": r.returncode, "status": "tool-error",
                            "why": [r.stderr.strip()[-300:]], "wall_s": 0, "peak_kb": None}
                ls.append(r.stdout.strip())
            rf = []
            outs = fl[fl.index("--outs") + 1]
            regs = [str(int(o[1:]) + 10) for o in outs.split(",") if o]
            rf += ["--outs", ",".join(regs)] if regs else ["--outs", ""]
            if "--zone" in fl:
                rf += ["--zone", fl[fl.index("--zone") + 1]]
            if "--sext" in fl:
                rf += ["--sext", fl[fl.index("--sext") + 1]]
            for i, x in enumerate(fl):
                if x == "--range":
                    rf += ["--range", fl[i + 1]]
            cmd = [NC, "equiv", "check", "--left", ls[0], "--right", ls[1], "--json"] + rf
            heavy = False
        else:
            ty = mode == "typed"
            cmd = [NC, "equiv", "prove", side(p, "left", ty), side(p, "right", ty), "--prove"] + fl + extra
            if stage == "kernel":
                cmd.append("--kernel")
            cmd += ["--keep", tmp]
            heavy = True
        if "--bv" in extra:
            timeout = min(timeout, 120)
        code, wall, peak, out, err = run_cmd(cmd, timeout, heavy)
        # a timeout kills the checker, not the Lean processes it started: end them here
        subprocess.run(["pkill", "-f", tmp + "/"], capture_output=True)
        j = parse_json(out)
        rec = {
            "exit": code, "wall_s": round(wall, 2), "peak_kb": peak,
            "cmd": " ".join(cmd[2:]).replace(tmp, "$TMP"),
            "status": (j or {}).get("status"), "verdict": (j or {}).get("verdict"),
            "proof": (j or {}).get("proof"), "proof_mode": (j or {}).get("mode"),
            "typed": (j or {}).get("typed"), "route": route_of(j),
            "why": [str(x)[:400] for x in ((j or {}).get("why") or (j or {}).get("reasons") or
                                           [v for k, v in sorted((j or {}).items())
                                            if k == "bv_note" or k.endswith("_error")] or
                                           ([] if j else [out.strip()[-300:] or err.strip()[-300:]]))][:5],
            "not_applicable": (j or {}).get("bv") == "not applicable",
            "cert_pre": cert_pre(j), "dag_pre": (j or {}).get("pre"),
            "axioms": (j or {}).get("axioms"),
            "stderr_tail": err.strip()[-400:],
            "secs": {k: v for k, v in (j or {}).items() if k.endswith("_seconds")},
            "secs_keys": sorted((j or {}).keys()),
        }
        if keep:
            dst = os.path.join(keep, "%s.%s.%s.%s" % (p["id"], mode, stage, variant))
            shutil.copytree(tmp, dst, dirs_exist_ok=True)
        return rec
    finally:
        shutil.rmtree(tmp, ignore_errors=True)


# assisted alternatives, tried in order (name, extra flags, isas)
ALTERNATIVES = [
    ("no-dag", ["--no-dag"], ("rv64", "a64")),
    ("infer-lean", ["--no-dag", "--infer", "lean"], ("rv64",)),
    ("infer-rust", ["--no-dag", "--infer", "rust"], ("a64",)),
    ("paths", ["--no-dag", "--paths"], ("rv64",)),
    ("bv", ["--bv"], ("rv64",)),
]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--out", required=True)
    ap.add_argument("--subset")
    ap.add_argument("--modes", default="automatic,assisted")
    ap.add_argument("--stages", default="rust,native,kernel")
    ap.add_argument("--timeout", type=int, default=600)
    ap.add_argument("--keep", help="copy each run's proof artifacts under DIR")
    ap.add_argument("filter", nargs="*")
    a = ap.parse_args()
    modes, stages = a.modes.split(","), a.stages.split(",")
    done = set()
    prior = {}
    if os.path.exists(a.out):
        for line in open(a.out):
            r = json.loads(line)
            done.add((r["id"], r["mode"], r["stage"], r["variant"]))
            prior[(r["id"], r["mode"], r["stage"], r["variant"])] = r
    pairs = load_pairs(a.filter, a.subset)
    print("run_f3: %d pairs, modes %s, stages %s" % (len(pairs), modes, stages), flush=True)

    def emit(p, mode, stage, variant, rec):
        _, mismatch = flags(p)
        if stage == "rust":
            mismatch = mismatch + ["entry facts (buffers, where) not given to the Rust checker"]
        rec = dict(id=p["id"], isa=p["isa"], cls=p["class"], group=p["group"],
                   transformation=p["transformation"], level=p["level"], label=p["label"],
                   mode=mode, stage=stage, variant=variant,
                   timeout_s=min(a.timeout, 120) if variant == "bv" else a.timeout,
                   obs_mismatch=mismatch, **rec)
        rec["outcome"] = outcome(rec)
        with open(a.out, "a") as f:
            f.write(json.dumps(rec) + "\n")
        prior[(p["id"], mode, stage, variant)] = rec
        print("%-46s %-9s %-6s %-10s %-18s %7.1fs %s" % (
            p["id"], mode, stage, variant, rec["outcome"], rec["wall_s"],
            "%dM" % (rec["peak_kb"] // 1024) if rec["peak_kb"] else "-"), flush=True)
        return rec

    def get(p, mode, stage, variant, extra):
        k = (p["id"], mode, stage, variant)
        if k in done:
            return prior[k]
        rec = run_stage(p, mode, stage, variant, extra, a.timeout, a.keep)
        if rec is None:
            return None
        return emit(p, mode, stage, variant, rec)

    for p in pairs:
        if "automatic" in modes:
            if "rust" in stages:
                get(p, "automatic", "rust", "default", [])
            nat = get(p, "automatic", "native", "default", []) if "native" in stages else None
            if "kernel" in stages and nat and nat["outcome"] == "theorem-native":
                get(p, "automatic", "kernel", "default", [])
        if "typed" in modes and annotated(p):
            nat = get(p, "typed", "native", "default", []) if "native" in stages else None
            if "kernel" in stages and nat and nat["outcome"] == "theorem-native":
                get(p, "typed", "kernel", "default", [])
        if "assisted" in modes and p["label"] == "equivalent":
            auto = prior.get((p["id"], "automatic", "native", "default"))
            if auto and auto["outcome"] == "theorem-native":
                continue
            alts = [x for x in ALTERNATIVES if p["isa"] in x[2]]
            # --bv explores loops until its fuel runs out: skip it when a loop or cut was seen
            seen = " ".join(" ".join(r.get("why") or []) for k, r in prior.items()
                            if k[0] == p["id"] and k[1] == "automatic")
            if re.search(r"a loop|\bcut\b|loop header", seen):
                alts = [x for x in alts if x[0] != "bv"]
            cert = os.path.join(p["dir"], "assist", p["id"] + ".cert")
            if os.path.exists(cert):
                alts = [("cert", ["--cert", os.path.relpath(cert, REPO)], (p["isa"],))] + alts
            for name, extra, _ in alts:
                rec = get(p, "assisted", "native", name, extra)
                if rec and rec["outcome"] == "theorem-native":
                    if "kernel" in stages and name != "bv":
                        get(p, "assisted", "kernel", name, extra)
                    break


if __name__ == "__main__":
    main()
