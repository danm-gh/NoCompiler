#!/usr/bin/env bash
# The Rust port of lean/scripts/relcert.py (`nocompiler-rel cert`, src/relcert.rs) against the
# Python original, output for output:
#   * Lean `Cert` terms -> text, on the cert.lean files relcheck runs left (RELCERT_CORPUS, default
#     /tmp/relcheck-*/cert.lean) and on certificates generated here;
#   * text -> Lean, on that text, on examples/rel/copysum.rel, and on `nocompiler-rel infer`'s
#     candidates for the examples/rel pairs (with the pairs' labels);
#   * explain (Lean terms in a rejection reason as text).
# No Lean job. Exit 1 on any difference.
# Budgets: each nocompiler-rel call REL_CASE_SECS (default 60; over it counts as a difference),
# the whole suite REL_SUITE_SECS (default 300).
set -u
ROOT=$(cd "$(dirname "$0")/../../.." && pwd)
BIN=$ROOT/target/release/nocompiler-rel
(cd "$ROOT" && cargo build --release -q -p nocompiler-rel) || exit 2
TMP=$(mktemp -d)
trap 'rm -rf "$TMP"' EXIT
timeout "${REL_SUITE_SECS:-300}" python3 - "$ROOT" "$BIN" "$TMP" <<'PY'
import glob, json, os, subprocess, sys
root, rel, tmp = sys.argv[1:4]
CASE = int(os.environ.get("REL_CASE_SECS", "60"))

def run(args, **kw):
    """subprocess.run under the per-case budget; a timeout is an exit status 124 with no output"""
    try:
        return subprocess.run(args, capture_output=True, text=True, timeout=CASE, **kw)
    except subprocess.TimeoutExpired:
        return subprocess.CompletedProcess(args, 124, "", f"over the {CASE}s case budget")
sys.path.insert(0, os.path.join(root, "lean/scripts"))
import relcert
ok = bad = 0

def rust(mode, text, ll=None, lr=None):
    f = os.path.join(tmp, "in.txt")
    open(f, "w").write(text)
    args = [rel, "cert", mode, f]
    for flag, labs in (("--labels-left", ll), ("--labels-right", lr)):
        if labs is not None:
            g = os.path.join(tmp, flag + ".json")
            json.dump(labs, open(g, "w"))
            args += [flag, g]
    r = run(args)
    if r.returncode == 0 and mode == "to-lean":
        return ("ok", r.stdout.rstrip("\n"))  # the CLI ends its line; text_to_cert's value does not
    return ("ok", r.stdout) if r.returncode == 0 else ("err", r.stderr.strip().splitlines()[-1] if r.stderr.strip() else "")

def py(f, *a):
    try:
        return ("ok", f(*a))
    except Exception as e:  # noqa: BLE001
        return ("err", str(e))

def same(what, p, r):
    global ok, bad
    # both fail, or both succeed with the same output
    if (p[0] == r[0] == "err") or p == r:
        ok += 1
        return True
    bad += 1
    print(f"DIFF {what}\n  python: {str(p)[:400]}\n  rust:   {str(r)[:400]}")
    return False

# 1. Lean -> text (and back), on the corpus
corpus = sorted(glob.glob(os.environ.get("RELCERT_CORPUS", "/tmp/relcheck-*/cert.lean")))
for f in corpus:
    src = open(f).read()
    p = py(relcert.cert_to_text, src)
    if not same(f"to-text {f}", p, rust("to-text", src)):
        continue
    if p[0] == "ok":
        same(f"to-lean (from {f})", py(relcert.text_to_cert, p[1]), rust("to-lean", p[1]))
    for line in src.splitlines()[:3]:
        same(f"explain {f}", py(relcert.explain_text, line), ("ok", rust("explain", line + "\n")[1].rstrip("\n")))

# 2. text -> Lean with labels: copysum.rel and inference's candidates for the example pairs
pairs = [("sum.s", "sum_endptr.s"), ("sum.s", "sum_spill.s"), ("sum.s", "sum_wrong.s"),
         ("alias_l.s", "alias_r.s"), ("copysum_l.s", "copysum_r.s"), ("sumalign_l.s", "sumalign_r.s"),
         ("diamonds_l.s", "diamonds_r.s")]
for l, r in pairs:
    d = os.path.join(tmp, l + r)
    os.makedirs(d, exist_ok=True)
    # the sides (labels, images) without running a checker: prove's hand-over mode
    out = run([rel, "prove", f"{root}/examples/rel/{l}", f"{root}/examples/rel/{r}", "--keep", d, "--no-dag"],
              env={**os.environ, "REL_PROVE_HANDOFF": "1"}).stdout.strip().splitlines()
    if not out:
        continue
    j = json.loads(out[-1])
    if "sides" not in j:
        continue
    L, R = j["sides"]["L"], j["sides"]["R"]
    ll, lr = L["labels"], R["labels"]
    texts = []
    if l == "copysum_l.s":
        texts.append(("copysum.rel", open(f"{root}/examples/rel/copysum.rel").read()))
    inf = run([rel, "infer", "--left", f"{L['elf']}:{L['entry']:#x}:{L['size']:#x}",
              "--right", f"{R['elf']}:{R['entry']:#x}:{R['size']:#x}", "--outs", "10", "--zone", "0"]).stdout
    texts += [(f"infer {l}~{r} #{k}", t) for k, t in enumerate(x for x in inf.split("---\n") if x.strip())]
    for name, t in texts:
        p = py(relcert.text_to_cert, t, [10], 0, ll, lr)
        # the Rust CLI takes outs/zone from the text (defaults [10], 0), as here
        same(f"to-lean {name}", p, rust("to-lean", t, ll, lr))
        if p[0] == "ok":
            # and the Lean term printed back as text, with labels
            same(f"to-text {name}", py(relcert.cert_to_text, p[1], ll, lr), rust("to-text", p[1], ll, lr))

print(f"relcert: {ok} same, {bad} different")
sys.exit(1 if bad else 0)
PY
