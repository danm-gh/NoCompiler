#!/usr/bin/env python3
"""Measure TFLM person detection (RV64): whole-program QEMU instruction counts
and wall time across variants, plus per-layer ConvPerChannel llvm-mca cycles.

Variants:
  orig     examples/deploy/person-orig.elf
  rq       orig with MultiplyByQuantizedMultiplier (0x8dbf4, 140 B) replaced
           by examples/rel/requant_fast_pad.s (merged rq-fast candidate)
  rq+conv  rq with ConvPerChannel (0x8d3e8) hot-patched to conv_patch.s +
           conv_fast.s + nc_pair_dot.s (from benchmarks/optimization/person/conv
           or --conv-ref). Because person-orig.elf has no dead-function hole
           >= 1564 B for in-layout placement, the patch is placed in an appended
           R E PT_LOAD segment at 0x110000 (replacing the unused PT_NOTE phdr)
           purely for whole-program measurement.

Method:
  - Byte-identical check: stdout and stderr of qemu-riscv64 across all variants.
  - Whole-program wall time: untraced qemu-riscv64 median over --wall-runs runs
    (divided by 2 for per-inference, since PersonDetectionTest.TestInvoke runs
    two inferences: person image and no-person image).
  - Whole-program & per-inference instruction counts: qemu-riscv64 with
    `-d in_asm,exec,nochain` streamed through a FIFO. Inference boundaries are
    tracked at MicroInterpreter::Invoke (0x864e8) returning to TestInvoke
    (0x83504..0x84b60); ConvPerChannel calls are tracked at 0x8d3e8 returning
    to ConvEval (0x8b8f4..0x8be4c).
  - Per-layer ConvPerChannel modeled cycles: each distinct TB executed inside
    ConvPerChannel (inclusive of requant / patch / fast path) is disassembled
    with llvm-objdump and modeled by llvm-mca (-iterations=100) on sifive-u74
    and sifive-p670; block cycles x execution count is summed per layer.
"""

import argparse
import collections
import json
import os
import re
import shutil
import statistics
import struct
import subprocess
import sys
import tempfile
import threading
import time
from pathlib import Path

REPO = Path(__file__).resolve().parents[3]
DEFAULT_ORIG = REPO / "examples/deploy/person-orig.elf"
DEFAULT_RQ_ASM = REPO / "examples/rel/requant_fast_pad.s"
DEFAULT_CONV_DIR = Path(__file__).resolve().parent / "conv"
DEFAULT_MCA = Path.home() / ".local/opt/llvm23/llvm-mca"

# Fixed addresses in examples/deploy/person-orig.elf (ET_EXEC, non-PIE).
TEXT_VADDR = 0x8341C
TEXT_FO = 0x7241C
TEST_START, TEST_END = 0x83504, 0x84B60
INVOKE_ENTRY = 0x864E8
CONVEVAL_START, CONVEVAL_END = 0x8B8F4, 0x8BE4C
CONV_ENTRY = 0x8D3E8
CONV_ORIG_WORD = 0xEA010113  # addi sp, sp, -352
RQ_ENTRY = 0x8DBF4
RQ_LEN = 140
MODEL_FO, MODEL_SIZE = 0x6E50, 0x49618
PATCH_VADDR = 0x110000

MATTR = "+m,+a,+f,+d,+c,+zba,+zbb"
QEMU_CPU = "rv64,zba=true,zbb=true"

TRACE_RE = re.compile(r"^Trace \d+: 0x[0-9a-f]+ \[[0-9a-f]+/([0-9a-f]+)/")
INSN_RE = re.compile(r"^0x([0-9a-f]+):\s+([0-9a-f]+)\s+")
OBJDUMP_RE = re.compile(r"^\s*([0-9a-f]+):\s+(.+)$")
MCA_REGION_RE = re.compile(
    r"\[(\d+)\] Code Region - b(\d+)\s+Iterations:\s+(\d+)\s+"
    r"Instructions:\s+\d+\s+Total Cycles:\s+(\d+)",
    re.S,
)


def find_qemu(explicit):
    if explicit:
        return explicit
    for cand in ("qemu-riscv64", "qemu-riscv64-static"):
        p = shutil.which(cand)
        if p:
            return p
    sys.exit("qemu-riscv64 not found on PATH; pass --qemu PATH")


def find_mca(explicit):
    if explicit:
        return explicit
    if DEFAULT_MCA.is_file():
        return str(DEFAULT_MCA)
    p = shutil.which("llvm-mca")
    if p:
        return p
    sys.exit("llvm-mca not found; pass --llvm-mca PATH")


def parse_conv_layers(elf_bytes):
    """Extract the 14 CONV_2D layer shapes from g_person_detect_model_data."""
    fb = elf_bytes[MODEL_FO : MODEL_FO + MODEL_SIZE]
    assert fb[4:8] == b"TFL3", "unexpected TFLite flatbuffer magic"

    def u32(o):
        return struct.unpack_from("<I", fb, o)[0]

    def i32(o):
        return struct.unpack_from("<i", fb, o)[0]

    def u16(o):
        return struct.unpack_from("<H", fb, o)[0]

    def field(tbl, idx):
        vt = tbl - i32(tbl)
        pos = 4 + 2 * idx
        if pos >= u16(vt):
            return None
        off = u16(vt + pos)
        return tbl + off if off else None

    def vec_tables(tbl, idx):
        f = field(tbl, idx)
        if f is None:
            return []
        v = f + u32(f)
        n = u32(v)
        return [v + 4 + 4 * i + u32(v + 4 + 4 * i) for i in range(n)]

    def vec_i32(tbl, idx):
        f = field(tbl, idx)
        if f is None:
            return []
        v = f + u32(f)
        n = u32(v)
        return [i32(v + 4 + 4 * i) for i in range(n)]

    root = u32(0)
    opcodes = []
    for oc in vec_tables(root, 1):
        f3, f0 = field(oc, 3), field(oc, 0)
        opcodes.append(i32(f3) if f3 is not None else (fb[f0] if f0 is not None else 0))
    sg = vec_tables(root, 2)[0]
    t_shapes = [vec_i32(t, 0) for t in vec_tables(sg, 0)]

    layers = []
    for idx, op in enumerate(vec_tables(sg, 3)):
        f0 = field(op, 0)
        code = opcodes[u32(f0) if f0 is not None else 0]
        if code == 3:  # CONV_2D
            ins = vec_i32(op, 1)
            outs = vec_i32(op, 2)
            in_sh = t_shapes[ins[0]]
            filt_sh = t_shapes[ins[1]]
            out_sh = t_shapes[outs[0]]
            layers.append(
                {
                    "op": idx,
                    "h": in_sh[1],
                    "w": in_sh[2],
                    "cin": in_sh[3],
                    "cout": filt_sh[0],
                    "kh": filt_sh[1],
                    "kw": filt_sh[2],
                    "out_shape": out_sh,
                }
            )
    return layers


def load_conv_sources(conv_dir, conv_ref):
    names = ("conv_patch.s", "conv_fast.s", "nc_pair_dot.s")
    if conv_dir is not None:
        base = Path(conv_dir)
        return {n: (base / n).read_text() for n in names}
    if all((DEFAULT_CONV_DIR / n).is_file() for n in names):
        return {n: (DEFAULT_CONV_DIR / n).read_text() for n in names}
    out = {}
    for n in names:
        out[n] = subprocess.check_output(
            ["git", "-C", str(REPO), "show", f"{conv_ref}:benchmarks/optimization/person/conv/{n}"],
            text=True,
        )
    return out


def encode_jal_x0(from_pc, to_pc):
    disp = to_pc - from_pc
    assert -0x100000 <= disp < 0x100000 and (disp & 1) == 0, f"jal out of range: {disp:#x}"
    imm = disp & 0x1FFFFF
    return (
        (((imm >> 20) & 1) << 31)
        | (((imm >> 1) & 0x3FF) << 21)
        | (((imm >> 11) & 1) << 20)
        | (((imm >> 12) & 0xFF) << 12)
        | 0x6F
    )


def build_variants(work, orig_path, rq_asm, conv_sources):
    orig_bytes = orig_path.read_bytes()
    p_orig = work / "person-orig.elf"
    p_orig.write_bytes(orig_bytes)
    p_orig.chmod(0o755)

    # 1. Requant replacement (140 B in-place at 0x8dbf4)
    cf = ["--target=riscv64-unknown-elf", "-march=rv64g_zba_zbb", "-mabi=lp64d", "-mno-relax", "-c"]
    rq_o = work / "rq.o"
    rq_bin = work / "rq.bin"
    subprocess.run(["clang", *cf, "-o", str(rq_o), str(rq_asm)], check=True)
    subprocess.run(["llvm-objcopy", "-O", "binary", "-j", ".text", str(rq_o), str(rq_bin)], check=True)
    rq_bytes = rq_bin.read_bytes()
    assert len(rq_bytes) == RQ_LEN, f"expected {RQ_LEN} B for requant, got {len(rq_bytes)}"

    rq_elf = bytearray(orig_bytes)
    rq_fo = RQ_ENTRY - TEXT_VADDR + TEXT_FO
    rq_elf[rq_fo : rq_fo + RQ_LEN] = rq_bytes
    p_rq = work / "person-rq.elf"
    p_rq.write_bytes(rq_elf)
    p_rq.chmod(0o755)

    # 2. Requant + ConvPerChannel hot-patch (appended R E PT_LOAD at PATCH_VADDR)
    objs = []
    for name, src in conv_sources.items():
        cleaned = "\n".join(l for l in src.splitlines() if not l.lstrip().startswith("#")) + "\n"
        s_path = work / name
        o_path = work / (name + ".o")
        s_path.write_text(cleaned)
        subprocess.run(["clang", *cf, "-o", str(o_path), str(s_path)], check=True)
        objs.append(str(o_path))

    tramp_s = work / "tramp.s"
    tramp_o = work / "tramp.o"
    tramp_s.write_text(
        ".text\n.globl nc_conv_fallback\n.p2align 2\n"
        "nc_conv_fallback:\n"
        "  addi sp, sp, -352\n"
        f"  j {CONV_ENTRY + 4:#x}\n"
    )
    subprocess.run(["clang", *cf, "-o", str(tramp_o), str(tramp_s)], check=True)
    objs.append(str(tramp_o))

    patch_elf = work / "patch.elf"
    subprocess.run(
        [
            "ld.lld",
            "-Ttext",
            hex(PATCH_VADDR),
            "-e",
            "nc_conv_patch",
            f"--defsym=_ZN6tflite5micro29MultiplyByQuantizedMultiplierEiii={RQ_ENTRY:#x}",
            "-o",
            str(patch_elf),
            *objs,
        ],
        check=True,
    )
    patch_syms = {}
    for line in subprocess.check_output(["llvm-nm", str(patch_elf)], text=True).splitlines():
        parts = line.split()
        if len(parts) == 3:
            patch_syms[parts[2]] = int(parts[0], 16)

    patch_bin = work / "patch.bin"
    subprocess.run(["llvm-objcopy", "-O", "binary", "-j", ".text", str(patch_elf), str(patch_bin)], check=True)
    patch_bytes = patch_bin.read_bytes()

    conv_elf = bytearray(rq_elf)
    pad = (-len(conv_elf)) & 0xFFF
    conv_elf.extend(b"\x00" * pad)
    patch_fo = len(conv_elf)
    seg_size = (len(patch_bytes) + 0xFFF) & ~0xFFF
    conv_elf.extend(patch_bytes)
    conv_elf.extend(b"\x00" * (seg_size - len(patch_bytes)))

    # Replace PT_NOTE (phdr #9 at offset 64 + 9*56) with PT_LOAD (R E)
    phoff = 64 + 9 * 56
    assert struct.unpack_from("<I", conv_elf, phoff)[0] == 4, "expected PT_NOTE at phdr #9"
    struct.pack_into(
        "<IIQQQQQQ", conv_elf, phoff, 1, 5, patch_fo, PATCH_VADDR, PATCH_VADDR, seg_size, seg_size, 0x1000
    )

    conv_fo = CONV_ENTRY - TEXT_VADDR + TEXT_FO
    assert struct.unpack_from("<I", conv_elf, conv_fo)[0] == CONV_ORIG_WORD
    struct.pack_into("<I", conv_elf, conv_fo, encode_jal_x0(CONV_ENTRY, patch_syms["nc_conv_patch"]))

    p_conv = work / "person-rq-conv.elf"
    p_conv.write_bytes(conv_elf)
    p_conv.chmod(0o755)

    return {
        "orig": p_orig,
        "rq": p_rq,
        "rq+conv": p_conv,
        "patch_elf": patch_elf,
        "patch_bytes_len": len(patch_bytes),
        "patch_syms": patch_syms,
    }


def run_once(qemu, elf_path):
    t0 = time.perf_counter()
    r = subprocess.run([qemu, "-cpu", QEMU_CPU, str(elf_path)], capture_output=True)
    dt = time.perf_counter() - t0
    if r.returncode != 0:
        sys.exit(f"{elf_path} failed (rc={r.returncode}): {r.stderr.decode(errors='replace')}")
    return dt, r.stdout, r.stderr


def measure_wall(qemu, elf_path, runs):
    # Warmup
    _, out0, err0 = run_once(qemu, elf_path)
    times = []
    for _ in range(runs):
        dt, out, err = run_once(qemu, elf_path)
        assert out == out0 and err == err0
        times.append(dt)
    return statistics.median(times), out0, err0


def trace_variant(qemu, elf_path, patch_syms=None):
    """Stream qemu-riscv64 -d in_asm,exec,nochain and collect:
      - total dynamic instructions
      - per-inference instruction counts (Invoke #1, Invoke #2)
      - per-layer ConvPerChannel TB counts inside Inference #1 and #2
    """
    tb_pcs = {}  # tb_start_pc -> list[pc]
    tb_len = {}  # tb_start_pc -> int
    total_insns = 0
    invokes = []  # list of instruction counts per Invoke
    in_invoke = False
    cur_invoke_insns = 0

    conv_calls = []  # list of {invoke_idx, tb_counts: Counter, insns: int}
    in_conv = False
    cur_conv = None
    tb_counts_all = collections.Counter()

    with tempfile.TemporaryDirectory() as tmp:
        fifo = os.path.join(tmp, "trace.log")
        os.mkfifo(fifo)
        cmd = [qemu, "-cpu", QEMU_CPU, "-d", "in_asm,exec,nochain", "-D", fifo, str(elf_path)]
        proc = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        io_res = []
        t = threading.Thread(target=lambda: io_res.append(proc.communicate()), daemon=True)
        t.start()

        in_tb = False
        cur_start = None
        cur_addrs = []
        with open(fifo, "r", errors="replace") as f:
            for line in f:
                if line.startswith("Trace "):
                    m = TRACE_RE.match(line)
                    if not m:
                        continue
                    pc = int(m.group(1), 16)
                    n = tb_len[pc]
                    total_insns += n
                    tb_counts_all[pc] += 1

                    # Track Invoke boundaries
                    if pc == INVOKE_ENTRY and not in_invoke:
                        in_invoke = True
                        cur_invoke_insns = 0
                    elif in_invoke and TEST_START <= pc < TEST_END:
                        invokes.append(cur_invoke_insns)
                        in_invoke = False

                    if in_invoke:
                        cur_invoke_insns += n

                    # Track ConvPerChannel call boundaries (inclusive of callees)
                    if pc == CONV_ENTRY and not in_conv:
                        in_conv = True
                        cur_conv = {
                            "invoke_idx": len(invokes),
                            "tb_counts": collections.Counter(),
                            "insns": 0,
                        }
                    elif in_conv and CONVEVAL_START <= pc < CONVEVAL_END:
                        conv_calls.append(cur_conv)
                        in_conv = False
                        cur_conv = None

                    if in_conv:
                        cur_conv["tb_counts"][pc] += 1
                        cur_conv["insns"] += n

                elif line.startswith("IN:"):
                    in_tb = True
                    cur_start = None
                    cur_addrs = []
                elif in_tb:
                    m = INSN_RE.match(line)
                    if m:
                        addr = int(m.group(1), 16)
                        if cur_start is None:
                            cur_start = addr
                        cur_addrs.append(addr)
                    elif not line.strip():
                        if cur_start is not None:
                            tb_pcs[cur_start] = cur_addrs
                            tb_len[cur_start] = len(cur_addrs)
                        in_tb = False

        t.join()
        stdout, stderr = io_res[0]
        if proc.returncode != 0:
            sys.exit(f"traced qemu failed: {stderr.decode(errors='replace')}")

    assert not in_invoke and not in_conv
    meta = {
        "total_insns": total_insns,
        "invokes": invokes,
        "conv_calls_count": len(conv_calls),
        "rq_calls": tb_counts_all.get(RQ_ENTRY, 0),
    }
    if patch_syms:
        meta["patch_calls"] = tb_counts_all.get(patch_syms["nc_conv_patch"], 0)
        meta["body_calls"] = tb_counts_all.get(patch_syms["nc_conv_body"], 0)
        meta["fallback_calls"] = tb_counts_all.get(patch_syms["nc_conv_fallback"], 0)
    return tb_pcs, conv_calls, meta, stdout, stderr


def disassemble_elf(elf_path, ranges=None):
    """Map PC -> cleaned RV64 assembly instruction via llvm-objdump."""
    cmd = ["llvm-objdump", "-d", "--no-show-raw-insn", f"--mattr={MATTR}"]
    if ranges:
        start, stop = ranges
        cmd += [f"--start-address={start:#x}", f"--stop-address={stop:#x}"]
    cmd.append(str(elf_path))
    out = subprocess.check_output(cmd, text=True)
    insns = {}
    for line in out.splitlines():
        m = OBJDUMP_RE.match(line)
        if not m:
            continue
        pc = int(m.group(1), 16)
        txt = re.sub(r"\s*<[^>]+>\s*$", "", m.group(2).strip())
        # Replace hex branch/jump targets with a placeholder label for llvm-mca
        txt = re.sub(r"\b0x[0-9a-fA-F]+\b", ".Ltarget", txt)
        insns[pc] = txt
    return insns


def mca_block_cycles(mca_bin, cpu, block_texts):
    """Steady-state cycles per execution for each TB text list."""
    if not block_texts:
        return []
    src = []
    for i, lines in enumerate(block_texts):
        src.append(f"# LLVM-MCA-BEGIN b{i}")
        src.extend(lines)
        src.append("# LLVM-MCA-END")
    src.append(".Ltarget:")
    r = subprocess.run(
        [mca_bin, "-mtriple=riscv64", f"-mcpu={cpu}", f"-mattr={MATTR}", "-iterations=100"],
        input="\n".join(src) + "\n",
        text=True,
        capture_output=True,
    )
    if r.returncode != 0:
        sys.exit(f"llvm-mca ({cpu}) failed:\n{r.stderr[-2000:]}")
    res = {}
    for m in MCA_REGION_RE.finditer(r.stdout):
        res[int(m.group(2))] = int(m.group(4)) / int(m.group(3))
    if len(res) != len(block_texts):
        sys.exit(f"llvm-mca ({cpu}) returned {len(res)} regions for {len(block_texts)} blocks")
    return [res[i] for i in range(len(block_texts))]


def score_conv_layers(mca_bin, cpus, elf_path, tb_pcs, conv_calls, patch_elf=None):
    """Compute per-layer llvm-mca cycles for the first inference's 14 ConvPerChannel calls."""
    # Disassemble ConvPerChannel + requant in the variant ELF, plus patch_elf if present
    disasm = disassemble_elf(elf_path, (CONV_ENTRY, RQ_ENTRY + RQ_LEN + 0x100))
    if patch_elf is not None:
        disasm.update(disassemble_elf(patch_elf))

    inf0_calls = [c for c in conv_calls if c["invoke_idx"] == 0]
    unique_pcs = sorted({pc for c in inf0_calls for pc in c["tb_counts"]})
    block_texts = []
    for pc in unique_pcs:
        addrs = tb_pcs[pc]
        missing = [a for a in addrs if a not in disasm]
        if missing:
            # Fallback: disassemble full ELF .text if a helper outside range was called
            disasm.update(disassemble_elf(elf_path))
        block_texts.append([disasm[a] for a in addrs])

    cycles_by_cpu = {}
    for cpu in cpus:
        per_tb = dict(zip(unique_pcs, mca_block_cycles(mca_bin, cpu, block_texts)))
        cycles_by_cpu[cpu] = [
            sum(cnt * per_tb[pc] for pc, cnt in call["tb_counts"].items()) for call in inf0_calls
        ]
    insns_per_layer = [call["insns"] for call in inf0_calls]
    return insns_per_layer, cycles_by_cpu


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--orig", type=Path, default=DEFAULT_ORIG)
    ap.add_argument("--rq-asm", type=Path, default=DEFAULT_RQ_ASM)
    ap.add_argument("--conv-dir", type=Path, default=None)
    ap.add_argument("--conv-ref", default="origin/person/conv-fn")
    ap.add_argument("--qemu", default=None)
    ap.add_argument("--llvm-mca", default=None)
    ap.add_argument("--cpu", action="append", dest="cpus")
    ap.add_argument("--wall-runs", type=int, default=10)
    ap.add_argument("--json", type=Path, default=None)
    args = ap.parse_args()

    qemu = find_qemu(args.qemu)
    mca = find_mca(args.llvm_mca)
    cpus = args.cpus or ["sifive-u74", "sifive-p670"]

    layers = parse_conv_layers(args.orig.read_bytes())
    conv_sources = load_conv_sources(args.conv_dir, args.conv_ref)

    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        built = build_variants(work, args.orig, args.rq_asm, conv_sources)

        print(
            f"Note: ConvPerChannel hot-patch payload is {built['patch_bytes_len']} B "
            f"(conv_patch + conv_fast + nc_pair_dot + 8 B fallback trampoline). "
            f"person-orig.elf has no dead-function slot >= 264 B, so nocompiler-rel "
            f"in-layout --hot-patch cannot place it yet; rq+conv places it in an "
            f"appended R E PT_LOAD at {PATCH_VADDR:#x} for measurement.\n"
        )

        # 1. Wall time + byte-identical output check
        wall = {}
        ref_io = None
        for v in ("orig", "rq", "rq+conv"):
            med_s, out, err = measure_wall(qemu, built[v], args.wall_runs)
            wall[v] = med_s
            if ref_io is None:
                ref_io = (out, err)
            else:
                assert (out, err) == ref_io, f"output mismatch on {v}!"
        print("Output check: stdout and stderr are byte-identical across orig, rq, rq+conv.\n")

        # 2. QEMU dynamic traces + per-layer llvm-mca cycles
        traces = {}
        layer_stats = {}
        for v in ("orig", "rq", "rq+conv"):
            tb_pcs, conv_calls, meta, out, err = trace_variant(
                qemu, built[v], built["patch_syms"] if v == "rq+conv" else None
            )
            assert (out, err) == ref_io
            assert len(meta["invokes"]) == 2
            assert meta["conv_calls_count"] == 2 * len(layers)
            insns_l, cyc_l = score_conv_layers(
                mca, cpus, built[v], tb_pcs, conv_calls, built["patch_elf"] if v == "rq+conv" else None
            )
            traces[v] = meta
            layer_stats[v] = {"insns": insns_l, "cycles": cyc_l}

    # 3. Print summary tables
    print("== Whole program (qemu-riscv64, rv64+zba+zbb) ==")
    print(f"{'variant':<10} {'1-inf insns':>14} {'vs orig':>9} {'total (2-inf)':>14} {'wall/inf ms':>12} {'wall 2-inf ms':>14}")
    base_inf = statistics.mean(traces["orig"]["invokes"])
    base_wall = wall["orig"]
    for v in ("orig", "rq", "rq+conv"):
        inf1, inf2 = traces[v]["invokes"]
        inf_mean = (inf1 + inf2) / 2
        tot = traces[v]["total_insns"]
        w_ms = wall[v] * 1000.0
        print(
            f"{v:<10} {inf_mean:>14,.0f} {base_inf / inf_mean:>8.2f}x {tot:>14,} "
            f"{w_ms / 2:>11.1f}  {w_ms:>13.1f}"
        )
    print(
        f"  (Inference #1 vs #2 insns: "
        + ", ".join(f"{v}={traces[v]['invokes'][0]:,}/{traces[v]['invokes'][1]:,}" for v in ("orig", "rq", "rq+conv"))
        + ")"
    )
    print(
        f"  (rq+conv hot-patch calls across 2 inferences: "
        f"patch={traces['rq+conv']['patch_calls']}, body={traces['rq+conv']['body_calls']}, "
        f"fallback={traces['rq+conv']['fallback_calls']})\n"
    )

    print("== ConvPerChannel per layer (1st inference, inclusive of requant; llvm-mca cycles) ==")
    hdr = f"{'op':>2} {'shape (HxW,Cin->Cout)':<22} {'orig insn':>10} {'fast insn':>10}"
    for cpu in cpus:
        hdr += f" | {cpu + ' orig':>12} {cpu + ' fast':>12} {'speedup':>7}"
    print(hdr)
    for i, lay in enumerate(layers):
        sh = f"{lay['h']}x{lay['w']}, {lay['cin']}->{lay['cout']}"
        oi = layer_stats["orig"]["insns"][i]
        fi = layer_stats["rq+conv"]["insns"][i]
        row = f"{lay['op']:>2} {sh:<22} {oi:>10,} {fi:>10,}"
        for cpu in cpus:
            oc = layer_stats["orig"]["cycles"][cpu][i]
            fc = layer_stats["rq+conv"]["cycles"][cpu][i]
            row += f" | {oc:>12,.0f} {fc:>12,.0f} {oc / fc:>6.2f}x"
        print(row)

    # Totals row
    tot_oi = sum(layer_stats["orig"]["insns"])
    tot_ri = sum(layer_stats["rq"]["insns"])
    tot_fi = sum(layer_stats["rq+conv"]["insns"])
    tot_row = f"{'--':>2} {'ALL 14 layers':<22} {tot_oi:>10,} {tot_fi:>10,}"
    for cpu in cpus:
        oc = sum(layer_stats["orig"]["cycles"][cpu])
        fc = sum(layer_stats["rq+conv"]["cycles"][cpu])
        tot_row += f" | {oc:>12,.0f} {fc:>12,.0f} {oc / fc:>6.2f}x"
    print("-" * len(hdr))
    print(tot_row)
    rq_row = f"{'--':>2} {'ALL 14 (rq only)':<22} {tot_oi:>10,} {tot_ri:>10,}"
    for cpu in cpus:
        oc = sum(layer_stats["orig"]["cycles"][cpu])
        rc = sum(layer_stats["rq"]["cycles"][cpu])
        rq_row += f" | {oc:>12,.0f} {rc:>12,.0f} {oc / rc:>6.2f}x"
    print(rq_row)

    if args.json:
        report = {
            "qemu": qemu,
            "llvm_mca": mca,
            "cpus": cpus,
            "wall_runs": args.wall_runs,
            "patch_bytes_len": built["patch_bytes_len"],
            "layers": layers,
            "wall_seconds_2inf": wall,
            "traces": traces,
            "conv_layers_inf0": layer_stats,
        }
        args.json.write_text(json.dumps(report, indent=2) + "\n")


if __name__ == "__main__":
    main()
