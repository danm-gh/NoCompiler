"""Freeze an F3 baseline: classify every run of a results file into the six outcome classes and
write the setting it was measured in (pairs, compiler versions, flags, limits, commit hashes).

    python3 benchmarks/equivalence/tools/baseline.py RESULTS.jsonl OUT.json

Outcome classes (v4/review-priorities.md, decision 6):
  Proved          a theorem (`trust`: kernel or native) about the pair under the recorded flags
  Counterexample  the checker reports differing observations and the pair is a semantic negative
                  whose stored witness replays on the reference emulators (labels.py)
  Unsupported     an instruction, flag or control transfer the checker cannot follow (stuck), or
                  a route that does not apply (`--bv` on stores or loops)
  Inconclusive    no verdict either way: inference found no certificate, a reported difference on
                  a pair validated as equivalent (incomplete theory or missing entry fact), accepted
                  without a theorem, or another rejection
  Timeout-OOM     the time limit, the memory cap, or the checker's resource limit
  Error           tool error or invalid input
"""

import collections
import hashlib
import json
import os
import platform
import subprocess
import sys

sys.path.insert(0, os.path.dirname(__file__))
import build  # noqa: E402
import gen_c2  # noqa: E402
import run_f3  # noqa: E402

CLASSES = ["Proved", "Counterexample", "Unsupported", "Inconclusive", "Timeout-OOM", "Error"]


def klass(rec):
    o = rec["outcome"]
    if o in ("theorem-kernel", "theorem-native"):
        return "Proved"
    if o == "rejected-differ":
        return "Counterexample" if rec["label"] == "semantic-negative" else "Inconclusive"
    if o in ("rejected-stuck", "not-applicable"):
        return "Unsupported"
    if o in ("rejected-nocert", "rejected-other", "checker-accepted"):
        return "Inconclusive"
    if o in ("timeout", "oom", "resource-limit"):
        return "Timeout-OOM"
    return "Error"


def out(cmd, cwd=None):
    try:
        return subprocess.run(cmd, capture_output=True, text=True, cwd=cwd).stdout.strip()
    except OSError:
        return "not available"


def main():
    res, dst = sys.argv[1], sys.argv[2]
    recs = [json.loads(l) for l in open(res)]
    repo = run_f3.REPO
    pairs = run_f3.load_pairs([], None)
    per_pair = {}
    for p in pairs:
        rs = [r for r in recs if r["id"] == p["id"]]
        entry = {"label": p["label"], "class": p["class"], "isa": p["isa"]}
        for mode in ("automatic", "assisted"):
            m = [r for r in rs if r["mode"] == mode and r["stage"] != "rust"]
            if mode == "assisted" and not m:
                continue
            if not m and mode == "automatic":
                entry["automatic"] = "not run"
                continue
            ks = [klass(r) for r in m]
            best = min(ks, key=CLASSES.index)
            entry[mode] = best
            if best == "Proved":
                entry[mode + "_trust"] = "kernel" if any(r["outcome"] == "theorem-kernel" for r in m) \
                    else "native"
        rust = [r for r in rs if r["stage"] == "rust"]
        if rust:
            entry["rust"] = klass(rust[0]) if rust[0]["outcome"] != "checker-accepted" else "Accepted (no theorem)"
        per_pair[p["id"]] = entry
    counts = collections.Counter((e["isa"], e["label"], e.get("automatic")) for e in per_pair.values())
    head = out(["git", "rev-parse", "HEAD"], repo)
    base = {
        "results": os.path.relpath(res, repo),
        "results_sha256": hashlib.sha256(open(res, "rb").read()).hexdigest(),
        "runs": len(recs),
        "pairs_run": len({r["id"] for r in recs}),
        "pairs_total": len(pairs),
        "commit": {
            "corpus_and_tools": head,
            "checker": "1717c3ae (origin/main at the branch point; no change to crates/ or lean/ since: "
                       "`git diff --stat 1717c3ae HEAD -- crates lean` is empty)",
            "checker_diff_empty": out(["git", "diff", "--stat", "1717c3ae", "HEAD", "--", "crates", "lean"],
                                      repo) == "",
            "binary": os.path.relpath(run_f3.NC, repo),
            "binary_sha256": hashlib.sha256(open(run_f3.NC, "rb").read()).hexdigest(),
        },
        "tools": {
            "clang": out([build.CLANG, "--version"]).splitlines()[0],
            "ld.lld": out([build.LLD, "--version"]),
            "gcc_rv64": out([gen_c2.gcc("rv64"), "--version"]).splitlines()[0],
            "gcc_a64": out([gen_c2.gcc("a64"), "--version"]).splitlines()[0],
            "lean": out(["lean", "--version"], os.path.join(repo, "lean")),
            "z3": out(["z3", "--version"]),
            "bitwuzla": out(["bitwuzla", "--version"]),
            "host": "%s %s, %d CPUs" % (platform.system(), platform.release(), os.cpu_count()),
        },
        "flags": {
            "assembler": build.FLAGS,
            "c2_gcc": gen_c2.GCC_FLAGS, "c2_common": gen_c2.COMMON,
            "checker_modes": "run_f3.py: automatic = manifest precondition as flags; assisted = "
                             + ", ".join(n for n, _, _ in run_f3.ALTERNATIVES),
        },
        "limits": {"timeout_s": 600, "bv_timeout_s": 120, "memory_cap": "8G (nc-lean, no swap)",
                   "one_job_at_a_time": True},
        "classes": CLASSES,
        "summary_automatic": {"%s %s %s" % k: v for k, v in sorted(counts.items(), key=str)},
        "pairs": per_pair,
    }
    with open(dst, "w") as f:
        json.dump(base, f, indent=1)
        f.write("\n")
    print(json.dumps(base["summary_automatic"], indent=1))


if __name__ == "__main__":
    main()
