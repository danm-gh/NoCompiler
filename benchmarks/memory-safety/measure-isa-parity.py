#!/usr/bin/env python3
"""Measure `nocompiler compile` quality parity across riscv64, aarch64, and thumb.

Runs the C (`c-toy`) and Rust (`rust-toy`, and optionally `rust-crates`) memory-safety
benchmarks in checker-only mode (no `--prove`) for each requested target, classifies every
target as accepted / rejected / annotation-failed / unsupported with its failure category,
writes `results.json`, and renders a Markdown summary table.
"""

from __future__ import annotations

import argparse
from collections import Counter, defaultdict
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
FIXTURES = ROOT / "examples" / "rust-typed" / "fixtures"

RUST_TOY_IDS = {
    "heapless",
    "memchr-forward",
    "memchr-reverse",
    "rust-alloc",
    "box-transfer",
    "buffers",
}


def load_c_toy_runs() -> list[dict]:
    manifest = json.loads((HERE / "c-toy" / "manifest.json").read_text())
    runs = []
    for run in manifest["runs"]:
        runs.append(
            {
                "suite": "c-toy",
                "id": f"c-toy/{run['id']}",
                "kind": "c",
                "sources": [str(HERE / "c-toy" / s) for s in run["sources"]],
                "flags": list(run.get("flags", [])),
                "targets": list(run["targets"]),
                "expected_rejections": set(run.get("expected_rejections", [])),
            }
        )
    return runs


def load_rust_runs(include_crates: bool) -> list[dict]:
    manifest = json.loads((HERE / "rust-crates" / "manifest.json").read_text())
    runs = []
    for run in manifest["runs"]:
        is_toy = run["id"] in RUST_TOY_IDS
        if not is_toy and not include_crates:
            continue
        manifest_path = (HERE / "rust-crates" / run["manifest"]).resolve()
        runs.append(
            {
                "suite": "rust-toy" if is_toy else "rust-crates-extra",
                "id": f"{'rust-toy' if is_toy else 'rust-crates'}/{run['id']}",
                "kind": "rust",
                "manifest": str(manifest_path),
                "binary": run["binary"],
                "flags": list(run.get("flags", [])),
                "targets": [t["function"] for t in run["targets"]],
                "expected_rejections": set(),
            }
        )
    return runs


def classify_target(
    entry: dict | None,
    log_text: str,
    exit_code: int,
    timed_out: bool,
) -> tuple[str, str]:
    """Return (bucket, failure_category).

    Buckets: accepted, rejected, annotation-failed, unsupported.
    """
    if timed_out:
        return "annotation-failed", "timeout"
    if entry is None:
        return "annotation-failed", summarize_tool_error(log_text, exit_code)

    status = entry.get("status", "tool_error")
    if status in ("checked", "proved", "proved_assuming"):
        return "accepted", ""

    if status == "unsupported":
        code = entry.get("reason_code") or "unsupported"
        return "unsupported", f"unsupported:{code}"

    if status == "missing_linked_symbol":
        return "unsupported", "missing_linked_symbol"

    if status == "rejected":
        err = entry.get("error") or {}
        rule = err.get("rule")
        failure = entry.get("failure") or {}
        cls = failure.get("class")
        if rule == "parse":
            return "annotation-failed", "parse"
        if cls:
            return "rejected", f"{cls} ({rule})" if rule and rule not in cls else cls
        if rule:
            return "rejected", f"rule:{rule}"
        return "rejected", "rejected"

    if status in ("contradictory_entry_contract", "entry_contract_mismatch"):
        return "annotation-failed", status

    if status in ("checker_error", "not_checked", "tool_error"):
        return "annotation-failed", summarize_tool_error(log_text, exit_code, status)

    return "annotation-failed", status


def summarize_tool_error(log_text: str, exit_code: int, fallback: str = "tool_error") -> str:
    lines = [ln.strip() for ln in log_text.splitlines() if ln.strip()]
    for ln in reversed(lines):
        if "rejected [" in ln:
            m = re.search(r"rejected \[([^\]]+)\]", ln)
            if m:
                return f"checker-abort:{m.group(1)}"
        if "contract requires a Thumb Lean certificate extension" in ln:
            return "thumb:unsupported-lean-contract"
        if "missing safe callee or recursive call" in ln:
            return "thumb:missing-safe-callee"
        if "source instruction count does not span" in ln:
            return "thumb:insn-span-mismatch"
        if "parse error" in ln.lower() or "unexpected" in ln.lower():
            return "parse-error"
        if "error:" in ln.lower() and "rustc" not in ln.lower():
            msg = ln.split("error:", 1)[1].strip()
            return f"error:{msg[:60]}"
        if "nocompiler compile:" in ln:
            msg = ln.split("nocompiler compile:", 1)[1].strip()
            return f"frontend:{msg[:60]}"
        if "could not compile" in ln:
            return "cargo-build-failed"
    return f"{fallback}(rc={exit_code})"


def run_one(
    driver: Path,
    lean_dir: Path,
    run: dict,
    target: str,
    artifacts_root: Path,
    timeout_s: int,
    extra_flags: list[str],
) -> dict:
    run_slug = run["id"].replace("/", "__")
    out_dir = artifacts_root / target / run_slug
    out_dir.parent.mkdir(parents=True, exist_ok=True)
    log_path = out_dir.with_suffix(".log")

    cmd = [
        str(driver),
        "compile",
        "--target",
        target,
        "--no-source-trace",
        "--allow-assumptions",
        "--lean-dir",
        str(lean_dir),
        "-o",
        str(out_dir),
    ]
    cmd.extend(run["flags"])
    cmd.extend(extra_flags)
    if run["kind"] == "c":
        for src in run["sources"]:
            cmd.extend(["--source", src])
    else:
        cmd.extend(["--manifest-path", run["manifest"], "--bin", run["binary"]])
    for fn in run["targets"]:
        cmd.extend(["--function", fn])

    started = time.monotonic()
    timed_out = False
    try:
        proc = subprocess.run(
            cmd,
            cwd=ROOT,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            text=True,
            timeout=timeout_s,
            check=False,
        )
        exit_code = proc.returncode
        log_text = proc.stdout
    except subprocess.TimeoutExpired as exc:
        timed_out = True
        exit_code = 124
        log_text = (exc.stdout or "") if isinstance(exc.stdout, str) else ""
    elapsed_ms = int((time.monotonic() - started) * 1000)
    log_path.write_text(log_text)

    report_path = out_dir / "current" / "report.json"
    report = json.loads(report_path.read_text()) if report_path.is_file() else {}
    functions = report.get("functions", {})
    global_errors = report.get("global_errors", [])

    # If the checker rejected one Thumb function and exited early before checking the rest,
    # record the exact error for that function and attribute sibling checker_errors cleanly.
    results = []
    for fn in run["targets"]:
        entry = functions.get(fn)
        bucket, category = classify_target(entry, log_text, exit_code, timed_out)
        if bucket == "annotation-failed" and global_errors and entry is None:
            category = f"global:{str(global_errors[0])[:60]}"
        expected_rej = fn in run["expected_rejections"]
        results.append(
            {
                "suite": run["suite"],
                "run": run["id"],
                "target": target,
                "function": fn,
                "expected_rejection": expected_rej,
                "raw_status": entry.get("status") if entry else None,
                "bucket": bucket,
                "category": category,
                "error_msg": (entry.get("error") or {}).get("msg") if entry else None,
                "reason": entry.get("reason") if entry else None,
            }
        )

    return {
        "suite": run["suite"],
        "run": run["id"],
        "target": target,
        "exit_code": exit_code,
        "timed_out": timed_out,
        "elapsed_ms": elapsed_ms,
        "global_errors": global_errors,
        "results": results,
    }


def render_markdown(data: dict) -> str:
    targets = data["targets"]
    rows = [r for run in data["runs"] for r in run["results"]]

    # Group suites: c-toy, rust-toy, rust-crates (all 40 = rust-toy + rust-crates-extra)
    suite_defs = [("c-toy", {"c-toy"}), ("rust-toy", {"rust-toy"})]
    if any(r["suite"] == "rust-crates-extra" for r in rows):
        suite_defs.append(("rust-crates (all 40)", {"rust-toy", "rust-crates-extra"}))
        suite_defs.append(("rust-crates (extra 21)", {"rust-crates-extra"}))

    lines = [
        "# Multi-ISA Quality Parity (`nocompiler compile`)",
        "",
        f"Measured in checker-only mode (no `--prove`, `--lean-dir lean/`) across `{', '.join(targets)}`.",
        "Note: `c-toy` includes 1 intentional soundness rejection (`unchecked_get`, expected `rejected`).",
        "",
        "## Summary Table (Benchmark x ISA)",
        "",
        "| Benchmark | ISA | Total | Accepted | Rejected | Annotation-failed | Unsupported | Top Failure Categories |",
        "| --- | --- | ---: | ---: | ---: | ---: | ---: | --- |",
    ]
    for label, suites in suite_defs:
        for isa in targets:
            sub = [r for r in rows if r["suite"] in suites and r["target"] == isa]
            if not sub:
                continue
            counts = Counter(r["bucket"] for r in sub)
            cats = Counter(
                r["category"]
                for r in sub
                if r["bucket"] != "accepted" and not r["expected_rejection"]
            )
            top = ", ".join(f"`{k}` ({v})" for k, v in cats.most_common(4)) or "—"
            lines.append(
                f"| {label} | `{isa}` | {len(sub)} | {counts['accepted']} | "
                f"{counts['rejected']} | {counts['annotation-failed']} | {counts['unsupported']} | {top} |"
            )

    lines.extend(["", "## Per-Run Breakdown", ""])
    lines.append(
        "| Run | Targets | "
        + " | ".join(f"`{t}` (acc/rej/ann/uns)" for t in targets)
        + " |"
    )
    lines.append("| --- | ---: | " + " | ".join("---" for _ in targets) + " |")
    run_ids = list(dict.fromkeys(r["run"] for r in rows))
    for rid in run_ids:
        n = len([r for r in rows if r["run"] == rid and r["target"] == targets[0]])
        cells = []
        for isa in targets:
            sub = [r for r in rows if r["run"] == rid and r["target"] == isa]
            c = Counter(r["bucket"] for r in sub)
            cells.append(
                f"{c['accepted']}/{c['rejected']}/{c['annotation-failed']}/{c['unsupported']}"
            )
        lines.append(f"| `{rid}` | {n} | " + " | ".join(cells) + " |")

    lines.extend(["", "## Failure Categories by ISA (Excluding Expected Rejections)", ""])
    for isa in targets:
        cats = Counter(
            r["category"]
            for r in rows
            if r["target"] == isa and r["bucket"] != "accepted" and not r["expected_rejection"]
        )
        lines.append(f"### `{isa}`")
        if not cats:
            lines.append("- None")
        else:
            for cat, count in cats.most_common():
                examples = [
                    r["function"].split("::")[-1]
                    for r in rows
                    if r["target"] == isa and r["category"] == cat and not r["expected_rejection"]
                ][:5]
                lines.append(f"- `{cat}`: **{count}** (e.g. {', '.join(f'`{e}`' for e in examples)})")
        lines.append("")

    lines.extend(["## Per-Target Verdicts", ""])
    lines.append("| Run | Function | " + " | ".join(f"`{t}`" for t in targets) + " |")
    lines.append("| --- | --- | " + " | ".join("---" for _ in targets) + " |")
    by_key = defaultdict(dict)
    order = []
    for r in rows:
        key = (r["run"], r["function"])
        if key not in by_key:
            order.append(key)
        by_key[key][r["target"]] = r
    for rid, fn in order:
        short_fn = fn if len(fn) <= 55 else "…" + fn[-52:]
        cells = []
        for isa in targets:
            r = by_key[(rid, fn)].get(isa)
            if not r:
                cells.append("—")
            elif r["bucket"] == "accepted":
                cells.append("accepted")
            elif r["expected_rejection"] and r["bucket"] == "rejected":
                cells.append("rejected *(expected)*")
            else:
                cells.append(f"{r['bucket']}: `{r['category']}`")
        lines.append(f"| `{rid}` | `{short_fn}` | " + " | ".join(cells) + " |")

    return "\n".join(lines) + "\n"


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--driver",
        type=Path,
        default=ROOT / "target/release/nocompiler",
        help="Path to the `nocompiler` executable",
    )
    parser.add_argument(
        "--lean-dir",
        type=Path,
        default=ROOT / "lean",
        help="Path to the Lean workspace (needed by Thumb checker)",
    )
    parser.add_argument(
        "--targets",
        default="riscv64,aarch64,thumb",
        help="Comma-separated list of targets to measure",
    )
    parser.add_argument(
        "--suites",
        default="c-toy,rust-toy,rust-crates",
        help="Comma-separated suites: c-toy, rust-toy, rust-crates",
    )
    parser.add_argument(
        "--artifacts",
        type=Path,
        default=None,
        help="Output artifact directory (default: temporary directory)",
    )
    parser.add_argument(
        "--markdown-out",
        type=Path,
        default=None,
        help="Optional path to write the rendered Markdown report",
    )
    parser.add_argument(
        "--timeout",
        type=int,
        default=180,
        help="Per-run timeout in seconds",
    )
    parser.add_argument(
        "--extra-flag",
        action="append",
        default=[],
        help="Extra flag passed to `nocompiler compile` (repeatable)",
    )
    args = parser.parse_args()

    suites = {s.strip() for s in args.suites.split(",") if s.strip()}
    targets = [t.strip() for t in args.targets.split(",") if t.strip()]
    runs: list[dict] = []
    if "c-toy" in suites:
        runs.extend(load_c_toy_runs())
    if "rust-toy" in suites or "rust-crates" in suites:
        runs.extend(load_rust_runs(include_crates="rust-crates" in suites))

    artifacts = (
        args.artifacts.resolve()
        if args.artifacts
        else Path(tempfile.mkdtemp(prefix="nc-isa-parity-"))
    )
    artifacts.mkdir(parents=True, exist_ok=True)

    run_outputs = []
    for target in targets:
        for run in runs:
            sys.stderr.write(f"[measure] {target:8s} {run['id']} ({len(run['targets'])} targets) ... ")
            sys.stderr.flush()
            res = run_one(
                args.driver,
                args.lean_dir,
                run,
                target,
                artifacts,
                args.timeout,
                args.extra_flag,
            )
            c = Counter(r["bucket"] for r in res["results"])
            sys.stderr.write(
                f"acc={c['accepted']} rej={c['rejected']} ann={c['annotation-failed']} "
                f"uns={c['unsupported']} ({res['elapsed_ms']} ms)\n"
            )
            sys.stderr.flush()
            run_outputs.append(res)

    data = {
        "schema_version": 1,
        "targets": targets,
        "suites": sorted(suites),
        "runs": run_outputs,
    }
    (artifacts / "results.json").write_text(json.dumps(data, indent=2) + "\n")
    md = render_markdown(data)
    (artifacts / "ISA-PARITY.md").write_text(md)
    if args.markdown_out:
        args.markdown_out.write_text(md)
    print(f"Results written to {artifacts / 'results.json'}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
