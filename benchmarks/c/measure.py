#!/usr/bin/env python3
"""Run the NoCompiler C benchmark: prove each manifest run with `nocompiler compile
--prove` and write coverage.json with per-target verdicts and failure classes."""
import argparse, collections, json, os, subprocess, sys, time

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--artifacts", required=True)
    parser.add_argument("--driver", default=os.path.join(ROOT, "target/release/cargo-nocompiler"))
    parser.add_argument("--manifest", default=os.path.join(HERE, "manifest.json"))
    args = parser.parse_args()
    manifest = json.load(open(args.manifest))
    os.makedirs(args.artifacts)
    runs, counts, failures = [], collections.Counter(), collections.Counter()
    for run in manifest["runs"]:
        out = os.path.join(args.artifacts, run["id"])
        # `cargo-nocompiler compile` is what `nocompiler compile` runs.
        command = [args.driver, "compile", "--prove", "--no-source-trace", "--allow-assumptions",
                   "-o", out] + run.get("flags", [])
        for source in run["sources"]:
            command += ["--source", os.path.join(HERE, source)]
        for name in run["targets"]:
            command += ["--function", name]
        started = time.time()
        log = open(out + ".log", "w")
        status = subprocess.call(command, stdout=log, stderr=subprocess.STDOUT)
        report_path = os.path.join(out, "report.json")
        report = json.load(open(report_path)) if os.path.exists(report_path) else {"functions": {}}
        targets = []
        for name in run["targets"]:
            result = report["functions"].get(name, {"status": "tool_error"})
            verdict = result.get("status", "tool_error")
            expected = name in run.get("expected_rejections", [])
            counts[verdict] += 1
            if verdict not in ("proved", "proved_assuming"):
                failures[result.get("failure", {}).get("class", verdict)] += 1
            targets.append({"function": name, "status": verdict, "expected_rejection": expected,
                            "failure": result.get("failure"),
                            "provenance": None})
        contracts = os.path.join(out, "contracts.json")
        if os.path.exists(contracts):
            functions = json.load(open(contracts)).get("functions", {})
            for target in targets:
                target["provenance"] = functions.get(target["function"], {}).get("provenance")
        runs.append({"run": run["id"], "category": run["category"], "exit_code": status,
                     "elapsed_ms": int((time.time() - started) * 1000), "targets": targets})
    total = sum(counts.values())
    # A function that must be rejected and is not is a soundness failure of the benchmark.
    unexpected = [t["function"] for r in runs for t in r["targets"]
                  if t["expected_rejection"] and t["status"] != "rejected"]
    not_proved = [t["function"] for r in runs for t in r["targets"]
                  if not t["expected_rejection"] and t["status"] not in ("proved", "proved_assuming")]
    coverage = {"schema_version": 1, "requested_targets": total, "verdicts": dict(counts),
                "failure_classes": dict(failures), "unexpected": unexpected,
                "not_proved": not_proved, "runs": runs}
    json.dump(coverage, open(os.path.join(args.artifacts, "coverage.json"), "w"), indent=2)
    proved = counts["proved"] + counts["proved_assuming"]
    print(f"{proved}/{total} proved ({counts['proved_assuming']} with assumptions); "
          f"not proved: {not_proved}; unexpected: {unexpected}")
    print(f"Artifacts {args.artifacts}")
    return 1 if unexpected else 0


if __name__ == "__main__":
    sys.exit(main())
