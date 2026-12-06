"""F3 report tables from run_f3.py results and reference.py classifications (Markdown on stdout).

    python3 benchmarks/equivalence/tools/report_f3.py RESULTS.jsonl [--reference REF.json]
        [--per-pair]
"""

import argparse
import collections
import json
import os
import statistics
import sys

sys.path.insert(0, os.path.dirname(__file__))
import run_f3  # noqa: E402

RANK = ["theorem-kernel", "theorem-native", "checker-accepted", "rejected-differ", "rejected-nocert",
        "rejected-stuck", "rejected-other", "not-applicable", "timeout", "oom", "invalid-input", "resource-limit",
        "tool-error"]


def best(recs):
    """The best outcome over runs (kernel > native > checker-accepted > failures)."""
    if not recs:
        return None
    return min((r["outcome"] for r in recs), key=lambda o: RANK.index(o) if o in RANK else 99)


def table(rows, head):
    out = ["| " + " | ".join(head) + " |", "|" + "---|" * len(head)]
    out += ["| " + " | ".join(str(x) for x in r) + " |" for r in rows]
    return "\n".join(out)


def manifest_pre_extra(rec, pair):
    """Certificate entry facts that the manifest's precondition does not contain (as text)."""
    given = set()
    fl, _ = run_f3.flags(pair)
    facts = [fl[i + 1] for i, x in enumerate(fl) if x == "--pre"]
    for f in facts:
        given.add(f.replace(" ", ""))
    return [c for c in rec.get("cert_pre", []) if c.replace(" ", "") not in given]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("results")
    ap.add_argument("--reference", default=os.path.join(run_f3.ROOT, "results", "reference.json"))
    ap.add_argument("--per-pair", action="store_true")
    a = ap.parse_args()
    recs = [json.loads(l) for l in open(a.results)]
    ref = json.load(open(a.reference)) if os.path.exists(a.reference) else {}
    pairs = {p["id"]: p for p in run_f3.load_pairs([], None)}
    by = collections.defaultdict(list)
    for r in recs:
        by[(r["id"], r["mode"])].append(r)
    ids = sorted({r["id"] for r in recs})

    def auto(i):
        return best([r for r in by[(i, "automatic")] if r["stage"] != "rust"])

    def assisted(i):
        b = best([r for r in by[(i, "automatic")] + by[(i, "assisted")] if r["stage"] != "rust"])
        return b

    def rust(i):
        return best([r for r in by[(i, "automatic")] if r["stage"] == "rust"])

    # 1. equivalent pairs: how far each mode gets
    print("### Equivalent pairs: best result per mode\n")
    rows = []
    groups = collections.defaultdict(list)
    for i in ids:
        p = pairs[i]
        if p["label"] == "equivalent":
            groups[(p["isa"], p["class"])].append(i)
    for (isa, cls), g in sorted(groups.items()):
        n = len(g)
        ex = sum(1 for i in g if ref.get(i, {}).get("expressible"))
        rows.append([isa, cls, n,
                     sum(rust(i) == "checker-accepted" for i in g) if isa == "rv64" else "n/a",
                     sum(auto(i) in ("theorem-native", "theorem-kernel") for i in g),
                     sum(auto(i) == "theorem-kernel" for i in g),
                     sum(assisted(i) in ("theorem-native", "theorem-kernel") for i in g),
                     sum(assisted(i) == "theorem-kernel" for i in g),
                     "%d" % ex if ref else "-"])
    print(table(rows, ["ISA", "class", "pairs", "Rust checker accepts", "automatic: theorem",
                       "automatic: kernel", "assisted: theorem", "assisted: kernel",
                       "reference: expressible"]))

    # 2. failure reasons (automatic, native stage) for equivalent pairs
    print("\n### Equivalent pairs without an automatic theorem: first reason\n")
    c = collections.Counter()
    for i in ids:
        if pairs[i]["label"] == "equivalent" and auto(i) not in ("theorem-native", "theorem-kernel"):
            expr = ref.get(i, {}).get("expressible")
            c[(pairs[i]["isa"], auto(i), "expressible" if expr else ("not expressible" if i in ref else "-"))] += 1
    print(table([[k[0], k[1], k[2], v] for k, v in sorted(c.items())],
                ["ISA", "outcome", "reference", "pairs"]))

    # 2b. Rust checker verdicts that contradict a validated equivalent label
    fa = [i for i in ids if pairs[i]["label"] == "equivalent" and rust(i) == "rejected-differ"]
    if fa:
        print("\nRust checker reports differing samples on %d equivalent pairs (labels validated by "
              "the reference emulators): an operation sampled as an uninterpreted atom, or an entry fact the "
              "Rust checker was not given; it reports output values only, no inputs: %s"
              % (len(fa), ", ".join(fa)))

    # 3. semantic negatives
    print("\n### Semantic negatives\n")
    rows = []
    alarms = []
    for i in ids:
        p = pairs[i]
        if p["label"] != "semantic-negative":
            continue
        rs = [r for r in by[(i, "automatic")] if r["stage"] != "rust"]
        acc = [r for r in rs if r["outcome"] in ("theorem-native", "theorem-kernel", "checker-accepted")]
        if not acc:
            what = "rejected"
        else:
            extra = manifest_pre_extra(acc[0], p)
            refr = ref.get(i, {}).get("reasons", [])
            if extra:
                what = "accepted under inferred entry facts: %s" % "; ".join(extra)
            elif any("not observable" in x for x in refr):
                what = "accepted: difference outside the checker's observation"
            else:
                what = "ACCEPTED, unexplained"
                alarms.append(i)
        rows.append([i, rust(i) or "n/a", best(rs) or "-", what])
    print(table(rows, ["pair", "Rust checker", "automatic", "verdict"]))
    if alarms:
        print("\n**Unexplained acceptances of semantic negatives: %s**" % ", ".join(alarms))

    # 4. by transformation
    print("\n### By transformation (equivalent pairs; automatic / assisted theorems)\n")
    t = collections.defaultdict(lambda: [0, 0, 0])
    for i in ids:
        p = pairs[i]
        if p["label"] != "equivalent":
            continue
        k = (p["isa"], p["transformation"].split("/")[0] if p["class"] == "C2" else p["transformation"])
        t[k][0] += 1
        t[k][1] += auto(i) in ("theorem-native", "theorem-kernel")
        t[k][2] += assisted(i) in ("theorem-native", "theorem-kernel")
    print(table([[k[0], k[1], v[0], v[1], v[2]] for k, v in sorted(t.items())],
                ["ISA", "transformation", "pairs", "automatic", "assisted"]))

    # 5. time and memory per stage
    print("\n### Time and peak memory per stage (all runs)\n")
    st = collections.defaultdict(list)
    for r in recs:
        st[(r["isa"], r["stage"])].append(r)
    rows = []
    for (isa, s), rr in sorted(st.items()):
        w = [r["wall_s"] for r in rr]
        m = [r["peak_kb"] / 1024 for r in rr if r.get("peak_kb")]
        rows.append([isa, s, len(rr), "%.1f" % statistics.median(w), "%.1f" % max(w),
                     "%.0f" % statistics.median(m) if m else "-", "%.0f" % max(m) if m else "-",
                     sum(r["outcome"] == "timeout" for r in rr), sum(r["outcome"] == "oom" for r in rr)])
    print(table(rows, ["ISA", "stage", "runs", "median s", "max s", "median MiB", "max MiB",
                       "timeouts", "OOM"]))

    if a.per_pair:
        print("\n### Per pair\n")
        rows = []
        for i in ids:
            p = pairs[i]
            asv = [r for r in by[(i, "assisted")] if r["outcome"] in ("theorem-native", "theorem-kernel")]
            rows.append([i, p["label"][:10], rust(i) or "n/a", auto(i) or "-",
                         (asv[0]["variant"] + ": " + best(by[(i, "assisted")])) if asv else
                         (best(by[(i, "assisted")]) or "-"),
                         "yes" if ref.get(i, {}).get("expressible") else
                         ("; ".join(ref.get(i, {}).get("reasons", []))[:120] or "-")])
        print(table(rows, ["pair", "label", "Rust", "automatic", "assisted", "reference"]))


if __name__ == "__main__":
    main()
