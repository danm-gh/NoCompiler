#!/usr/bin/env python3
"""Run the RV64 C1 pairs through the in-place ELF-to-L4 generator."""

import argparse
from collections import Counter
import json
import os
from pathlib import Path
import re
import subprocess

from build import CLANG, FLAGS, LLD
from l4_loop_hints import loop_hint
from typed_copy import labels

ROOT = Path(__file__).resolve().parents[3]
CORPUS = ROOT / "benchmarks/equivalence/corpus/rv64"
ELF_LAYOUT = ROOT / "examples/deploy/layout.ld"
BOUNDARY = re.compile(r"^\s*(?:\.(?:globl|global|section|text|data|rodata)\b|[A-Za-z_]\w*:)")


def command(args, **kwargs):
    return subprocess.run(args, capture_output=True, text=True, **kwargs)


def checked(args):
    result = command(args)
    if result.returncode:
        raise ValueError(result.stderr.strip() or result.stdout.strip())
    return result.stdout


def named_function(source, name, pad, *, extract=False):
    lines = source.splitlines()
    start = next((i for i, line in enumerate(lines)
                  if re.match(rf"^\s*{re.escape(name)}:\s*(?:#.*)?$", line)), None)
    if start is None:
        raise ValueError(f"missing function label {name}")
    end = next((i for i in range(start + 1, len(lines)) if BOUNDARY.match(lines[i])), len(lines))
    size = re.compile(rf"^\s*\.size\s+{re.escape(name)}\s*,")
    body = [line for line in lines[start:end] if not size.match(line)]
    if pad:
        instructions = [re.sub(r"^\d+:\s*", "", line.split("#", 1)[0].strip())
                        for line in body[1:]]
        instructions = [line for line in instructions if line and not line.endswith(":")]
        if not instructions or not re.fullmatch(r"ret|(?:tail|j)\s+\S+", instructions[-1]):
            raise ValueError(f"cannot pad {name}: no terminal transfer before padding")
    prefix = [".text", ".p2align 2", f".globl {name}"] if extract else lines[:start]
    suffix = [] if extract else lines[end:]
    return "\n".join(prefix + [f".type {name},@function"] + body
                     + ["\tnop"] * pad + [f".size {name}, .-{name}"]
                     + suffix) + "\n"


def elf(source, output, entry):
    obj = output.with_suffix(".o")
    checked([CLANG, *FLAGS["rv64"], "-c", str(source), "-o", str(obj)])
    checked([LLD, "--no-relax", "-z", "max-page-size=4096", "-T", str(ELF_LAYOUT),
             "-e", entry, "-o", str(output), str(obj)])


def size(path, name):
    out = checked(["llvm-nm", "--defined-only", "--print-size", str(path)])
    for line in out.splitlines():
        fields = line.split()
        if len(fields) == 4 and fields[3] == name:
            result = int(fields[1], 16)
            if result and result % 4 == 0:
                return result
    raise ValueError(f"{name} has no nonempty word-aligned symbol")


def frame_annotation(left, lf, right, rf, stack):
    """Recognize the single fixed RV64 frame and its direct 8-byte slots."""
    bodies = (named_function(left, lf, 0, extract=True),
              named_function(right, rf, 0, extract=True))
    instructions = "\n".join(line.split("#", 1)[0]
                             for body in bodies for line in body.splitlines())
    moves = {int(n) for n in re.findall(r"\baddi\s+sp,\s*sp,\s*(-?\d+)\b", instructions)}
    if not moves:
        return ""
    frame = max(moves)
    if moves != {-frame, frame} or not 0 < frame <= stack or frame % 16:
        return ""
    offsets = {int(n) for n in re.findall(r"\b(?:ld|sd)\s+\w+,\s*(\d+)\(sp\)", instructions)}
    slots = sorted(n for n in offsets if n % 8 == 0 and n + 8 <= frame)
    return f"#:   frame {frame}" + (" slots " + ", ".join(map(str, slots)) if slots else "") + "\n"


def signature(pair, name):
    args = pair["args"]
    registers = {arg["reg"]: f"in_{arg['reg']}" for arg in args}
    pointers = {arg["type"][4:]: registers[arg["reg"]] for arg in args
                if arg["type"].startswith("ptr:")}
    inputs = ", ".join(f"{arg['reg']}: int({registers[arg['reg']]})" for arg in args)
    lines = [f"#: fn {name} [{', '.join(registers.values())}]", f"#:   in {inputs}"]
    if pair["outs"]:
        lines.append("#:   out " + ", ".join(f"{reg}: int(out_{reg})" for reg in pair["outs"]))
    bounds = []
    for arg in args:
        ty, value = arg["type"], registers[arg["reg"]]
        if ty in ("u64", "i64") or ty.startswith("ptr:"):
            continue  # plain word bindings already allow all 64-bit values
        if ty.startswith("count:"):
            lo, hi = 0, int(ty.split(":")[1])
        elif ty.startswith("range:"):
            lo, hi = (int(n, 0) for n in ty.split(":")[1:])
        elif re.fullmatch(r"[iu](8|16|32)", ty):
            bits = int(ty[1:])
            lo, hi = (-(1 << (bits - 1)), (1 << (bits - 1)) - 1) if ty[0] == "i" else (
                0, (1 << bits) - 1)
        elif ty == "bool":
            lo, hi = 0, 1
        else:
            raise ValueError(f"unsupported argument type {ty}")
        bounds.extend([f"{lo} <= {value}", f"{value} <= {hi}"])
    for buf in pair["buffers"]:
        base = pointers[buf["name"]]
        length = str(buf["bytes"])
        for reg, value in registers.items():
            length = re.sub(rf"\b{reg}\b", value, length)
        lines.append(f"#:   borrow {base} |-> bytes[{length}] {buf['access']}")
        if buf.get("align", 1) > 1:
            bounds.append(f"{buf['align']} | {base}")
    for guard in pair.get("where", []):
        m = re.fullmatch(r"(\w+) % (\d+) == 0", guard)
        if not m:
            raise ValueError(f"unsupported manifest constraint {guard}")
        bounds.append(f"{m[2]} | {registers[m[1]]}")
    if bounds:
        lines.append("#:   requires " + ", ".join(bounds))
    lines.append(f"#:   stack {pair['stack']}")
    return "\n".join(lines) + "\n"


def expand_wide_li(source, directory):
    """Use the corpus assembler's expansion for literal pseudos rejected by the typed parser."""
    def expand(match):
        try:
            value = int(match[2], 0)
        except ValueError:
            return match[0]
        if -(1 << 31) <= value < (1 << 32):
            return match[0]
        asm, obj = directory / "literal.s", directory / "literal.o"
        asm.write_text(f".text\nli {match[1]}, {match[2]}\n")
        checked([CLANG, *FLAGS["rv64"], "-c", str(asm), "-o", str(obj)])
        listing = checked(["llvm-objdump", "-d", "--no-show-raw-insn", "-M", "no-aliases",
                           str(obj)])
        instructions = re.findall(r"^\s*[0-9a-f]+:\s*(.+)$", listing, re.MULTILINE)
        if not instructions or "<unknown>" in instructions:
            raise ValueError(f"unable to expand RV64 li {match[2]}")
        return "\n".join("\t" + instruction for instruction in instructions)

    return re.sub(r"^[ \t]*li\s+(\w+),[ \t]*([^\s#]+)[ \t]*(?:#.*)?$",
                  expand, source, flags=re.MULTILINE)


def link_in_context(directory, left, lf, right, rf, span, lsize, rsize):
    """Link both regions against an identical, real helper/data translation unit."""
    region = "l4_batch_region"
    caller = (f"\n.text\n.p2align 2\n.globl l4_batch_entry\nl4_batch_entry:\n"
              f"\tcall {region}\n\tli a7, 93\n\tecall\n")
    for name, source, function, size_bytes in (
        ("original", left, lf, lsize), ("candidate-context", right, rf, rsize),
    ):
        region_source = named_function(source, function, (span - size_bytes) // 4, extract=True)
        region_source = re.sub(rf"\b{re.escape(function)}\b", region, region_source)
        path = directory / f"{name}.s"
        path.write_text(right + "\n" + region_source + caller)
        elf(path, path.with_suffix(".elf"), "l4_batch_entry")
        if size(path.with_suffix(".elf"), region) != span:
            raise ValueError("linked context region has the wrong size")
    return directory / "original.elf", region, directory / "candidate-context.elf"


def prepare(pair, group, directory):
    sources = {}
    for side in ("left", "right"):
        file, name = pair[side].rsplit(":", 1)
        source = (group / file).read_text()
        src = directory / f"{side}.s"
        src.write_text(named_function(source, name, 0))
        exe = directory / f"{side}.elf"
        elf(src, exe, name)
        sources[side] = (source, name, size(exe, name))
    span = max(s[2] for s in sources.values())
    left, lf, lsize = sources["left"]
    right, rf, rsize = sources["right"]
    original = directory / "original.s"
    wrapper = (f"\n.text\n.p2align 2\n.globl l4_batch_entry\n"
               f"l4_batch_entry:\n\tcall {lf}\n\tli a7, 93\n\tecall\n")
    image = directory / "original.elf"
    pad = (span - lsize) // 4
    original.write_text(named_function(left, lf, pad, extract=True) + wrapper)
    try:
        elf(original, image, "l4_batch_entry")
    except ValueError as error:
        if not external_reference(str(error)):
            raise
        # Keep the full left translation unit if the region refers to a helper or table.
        original.write_text(named_function(left, lf, pad) + wrapper)
        elf(original, image, "l4_batch_entry")
    padded = directory / "candidate-numeric.s"
    padded.write_text(named_function(right, rf, (span - rsize) // 4, extract=True))
    candidate = directory / "candidate.s"
    labels(padded, candidate)
    frame = frame_annotation(left, lf, right, rf, pair["stack"])
    header = signature(pair, rf) + frame
    candidate_asm, right_hint = loop_hint(candidate.read_text(), pair)
    candidate.write_text(header + expand_wide_li(candidate_asm, directory))
    left_annotated = directory / "original-annotated.s"
    left_normalized = directory / "original-normalized.s"
    left_normalized.write_text(named_function(left, lf, pad, extract=True))
    labels(left_normalized, left_annotated)
    original_asm, left_hint = loop_hint(left_annotated.read_text(), pair)
    if left_hint == "affine induction hint":
        original_asm = re.sub(rf"\b{re.escape(lf)}\b", rf, original_asm)
        left_annotated.write_text(header + expand_wide_li(original_asm, directory))
    else:
        left_annotated = None
    (directory / "loop-hints.json").write_text(json.dumps({"left": left_hint, "right": right_hint}))
    for path in (padded, candidate):
        linked = path.with_suffix(".elf")
        try:
            elf(path, linked, rf)
        except ValueError as error:
            if path != padded or not external_reference(str(error)):
                raise
            image, lf, linked = link_in_context(directory, left, lf, right, rf, span, lsize, rsize)
            return image, lf, candidate, rf, lsize, rsize, span, None, linked
        if size(linked, rf) != span:
            raise ValueError(f"{rf} does not occupy the padded region size")
        checked(["llvm-objcopy", "-O", "binary", "--only-section=.text",
                 str(linked), str(path.with_suffix(".text"))])
    if padded.with_suffix(".text").read_bytes() != candidate.with_suffix(".text").read_bytes():
        raise ValueError("candidate label normalization changed the assembly bytes")
    return image, lf, candidate, rf, lsize, rsize, span, left_annotated, None


def external_reference(detail):
    return "undefined symbol" in detail or "Undefined temporary symbol" in detail


def classify(log):
    if "linked candidate requires external" in log:
        return "linked region needs external context proof"
    if "static jump out of the region" in log:
        return "outside-region transfer"
    if "agreement table" in log:
        return "unsupported certificate table"
    if "missing required typed export" in log or "typed false" in log:
        return "typing / annotation"
    if "timed out" in log or "resource-limit" in log or "OOM" in log:
        return "resource limit"
    if "lake build" in log or "lean-error" in log:
        return "Lean build"
    if "differs on " in log:
        return "sampled divergence"
    if "no certificate proposed" in log:
        return "no certificate proposal"
    if "not accepted" in log:
        return "relational checker rejection"
    if "address" in log or "call site" in log or "scan" in log:
        return "ELF scan / placement"
    return "generator input / tool failure"


def run_pair(pair, group, index, args):
    directory = args.work / pair["id"]
    directory.mkdir(parents=True, exist_ok=True)
    row = {"id": pair["id"], "label": pair["label"]}
    log_path = directory / "l4.log"
    try:
        image, lf, candidate, rf, lsize, rsize, span, left_annotated, context = prepare(pair, group, directory)
        row.update(left_bytes=lsize, right_bytes=rsize, region_bytes=span,
                   loop_hints=json.loads((directory / "loop-hints.json").read_text()))
    except ValueError as error:
        log_path.write_text(str(error))
        detail = str(error).splitlines()[0]
        result = ("candidate external reference" if (directory / "original.elf").exists()
                  and external_reference(detail)
                  else "ELF construction")
        return row | {"result": result, "detail": detail}

    if args.prepare_only:
        return row | {"result": "linked", "detail": str(image)}

    writable = {b["name"] for b in pair["buffers"] if b["access"] == "rw"}
    if any(writable.intersection(names) for names in pair.get("may_alias", [])):
        detail = "manifest permits writable aliasing; separate typed borrows would strengthen it"
        log_path.write_text(detail)
        return row | {"result": "manifest alias contract", "detail": detail}

    name = f"C1Batch{index:03}"
    command_line = ["nc-lean", "-t", str(args.timeout + 30), "--", str(args.rel), "l4",
                    f"{image}:{lf}", f"{candidate}:{rf}", "--name", name, "--lean",
                    str(args.lean), "--keep", str(directory), "--infer", args.infer, "--overwrite"]
    certificate = args.certs / f"{pair['id']}.rel"
    if certificate.is_file():
        command_line += ["--cert", str(certificate)]
    if context:
        command_line += ["--linked-candidate", str(context)]
    if left_annotated:
        command_line += ["--original-asm", str(left_annotated)]
    result = command(command_line, env={**os.environ, "REL_TIMEOUT": str(args.timeout)})
    log = result.stdout + result.stderr
    log_path.write_text(log)
    if result.returncode == 0:
        proof = json.loads(result.stdout)
        build = command(["nc-lean", "-t", str(args.timeout), "--", "lake", "build",
                         proof["modules"]], cwd=args.lean)
        (directory / "build.log").write_text(build.stdout + build.stderr)
        if build.returncode == 0:
            report = re.search(
                r"'" + re.escape(proof["theorem"]) + r"' depends on axioms: \[([^\]]*)\]",
                build.stdout + build.stderr,
            )
            allowed = {"propext", "Classical.choice", "Quot.sound"}
            if report and set(report[1].replace(",", " ").split()) <= allowed:
                return row | {"result": "proved", "detail": proof["theorem"]}
            return row | {"result": "axiom audit", "detail": report[0] if report else
                          "missing axiom report for the generated theorem"}
        lines = (build.stdout + build.stderr).splitlines()
        failures = [line for line in lines
                    if line.startswith("error:") and "build failed" not in line]
        for statement, reason in (("freePre fnL.sig = true", "Lean entry precondition"),
                                  ("noFpR fnR = true", "Lean footprint restriction")):
            if any(line.strip() == statement for line in lines):
                return row | {"result": reason, "detail": statement}
        return row | {"result": "Lean build" if build.returncode == 1 else "resource limit",
                      "detail": (failures or [f"lake exited {build.returncode}"])[0]}
    if result.returncode in (124, 137, 143):
        return row | {"result": "resource limit", "detail": f"runner exited {result.returncode}"}
    details = [line.removeprefix("nocompiler-rel l4: ") for line in result.stderr.splitlines()
               if line.startswith("nocompiler-rel l4:")]
    if not details:
        details = result.stderr.splitlines()
    proof_log = directory / "prove.stderr"
    if proof_log.exists():
        log += proof_log.read_text()
    diagnostics = [line.strip() for line in log.splitlines()
                   if line.strip().startswith(("typed left:", "typed right:", "why:", "error:", "warning:"))]
    typed_errors = [line for line in diagnostics if line.startswith("typed ")]
    detail = (typed_errors or diagnostics or details or ["no diagnostic"])[0]
    if (sample := re.search(r": left \[([^\]]*)\] right \[([^\]]*)\]", detail)):
        regs = [int(reg) for reg in
                "10 11 12 13 14 15 16 17 1 2 3 4 5 6 7 8 9 18 19 20 21 22 23 24 25 26 27 28 29 30 31".split()]
        differences = [f"x{reg}" for reg, l, r in
                       zip(regs, sample[1].split(", "), sample[2].split(", ")) if l != r]
        detail = "sample differs in " + ", ".join(differences)
    return row | {"result": classify(log), "detail": detail}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rel", type=Path, required=True)
    parser.add_argument("--work", type=Path, required=True)
    parser.add_argument("--lean", type=Path, default=ROOT / "lean")
    parser.add_argument("--prepare-only", action="store_true")
    parser.add_argument("--certs", type=Path, default=ROOT / "examples/rel/l4-batch",
                        help="directory of PAIR-ID.rel certificates")
    parser.add_argument("--infer", choices=("lean", "rust"), default="lean")
    parser.add_argument("--timeout", type=int, default=90)
    parser.add_argument("--only", action="append", default=[], help="pair ID (repeatable)")
    args = parser.parse_args()
    args.rel, args.work, args.lean = (path.resolve() for path in (args.rel, args.work, args.lean))
    args.certs = args.certs.resolve()
    rows = []
    index = 0
    for file in sorted(CORPUS.glob("c1-*/pairs.json")):
        for pair in json.loads(file.read_text())["pairs"]:
            index += 1
            if args.only and pair["id"] not in args.only:
                continue
            row = run_pair(pair, file.parent, index, args)
            rows.append(row)
            (args.work / "results.json").write_text(json.dumps(rows, indent=2) + "\n")
            print(row["id"], row["result"], row["detail"], flush=True)
    print(Counter((row["label"], row["result"]) for row in rows))


if __name__ == "__main__":
    main()
