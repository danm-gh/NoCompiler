"""Typed F3 mode (benchmarks/equivalence/typed-annotations.md): helpers for the annotated copies.

    typed_copy.py labels SRC DST     copy SRC with numeric local labels (`1:`, `1b`, `2f`) renamed
                                     per function to `.L<function>_<n>` (the typed frontend reads
                                     named labels only); annotations are added to DST by hand
    typed_copy.py same SRC DST       check that SRC and DST assemble to the same .text bytes
                                     (annotations are comments; renamed labels change no word)
"""
import os
import re
import subprocess
import sys
import tempfile

FN = re.compile(r"^([A-Za-z_][\w.]*):")
NUM = re.compile(r"^(\d+):")


def labels(src, dst):
    out, fn = [], None
    for line in open(src):
        m = FN.match(line)
        if m and not m.group(1).startswith("."):
            fn = m.group(1)
        m = NUM.match(line)
        if m and fn:
            line = ".L%s_%s:" % (fn, m.group(1)) + line[m.end():]
        if fn:
            line = re.sub(r"(?<=[\s,])(\d+)[bf](?=\s*($|//|#|;))",
                          lambda k: ".L%s_%s" % (fn, k.group(1)), line)
        out.append(line)
    open(dst, "w").write("".join(out))


def text_bytes(path):
    with tempfile.TemporaryDirectory() as d:
        o = os.path.join(d, "x.o")
        b = os.path.join(d, "x.bin")
        subprocess.run(["clang", "--target=aarch64-linux-gnu", "-c", path, "-o", o], check=True)
        subprocess.run(["llvm-objcopy", "-O", "binary", "--only-section=.text", o, b], check=True)
        return open(b, "rb").read()


def same(src, dst):
    a, b = text_bytes(src), text_bytes(dst)
    if a != b:
        sys.exit("%s and %s assemble to different .text (%d vs %d bytes)" % (src, dst, len(a), len(b)))
    print("same .text (%d bytes)" % len(a))


if __name__ == "__main__":
    {"labels": labels, "same": same}[sys.argv[1]](sys.argv[2], sys.argv[3])
