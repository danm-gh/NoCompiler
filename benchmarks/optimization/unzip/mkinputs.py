"""Write the deterministic test archives used by check.sh and profile.py.

Usage: python3 -I mkinputs.py OUTDIR

Each archive is small enough for QEMU tracing (a few MB) and is rebuilt
bit-for-bit from a fixed seed:
  text.zip    deflated English-like text (inflate-heavy)
  binary.zip  deflated pseudo-random words with repeats (mixed)
  stored.zip  stored (uncompressed) random bytes: CRC dominates
  many.zip    500 small deflated files (per-file overhead)
  odd.zip     stored files of lengths 0..64 (CRC tail/alignment cases)
"""

import random
import sys
import zipfile
from pathlib import Path

WORDS = ("the of and to in is that for it as was with be by on not he this are or his from at "
         "which but have an they you were her she there been one all we their has would when "
         "if so no will can more other its into time only some could new them these may").split()
DATE = (2024, 1, 1, 0, 0, 0)


def add(zf, name, data, method):
    info = zipfile.ZipInfo(name, DATE)
    info.compress_type = method
    info.external_attr = 0o644 << 16
    zf.writestr(info, data, compresslevel=6 if method == zipfile.ZIP_DEFLATED else None)


def text(rng, size):
    out, n = [], 0
    while n < size:
        line = " ".join(rng.choice(WORDS) for _ in range(rng.randint(4, 14))) + ".\n"
        out.append(line)
        n += len(line)
    return "".join(out).encode()[:size]


def main():
    out = Path(sys.argv[1])
    out.mkdir(parents=True, exist_ok=True)
    rng = random.Random(20261204)
    D, S = zipfile.ZIP_DEFLATED, zipfile.ZIP_STORED
    with zipfile.ZipFile(out / "text.zip", "w") as zf:
        add(zf, "text.txt", text(rng, 4 << 20), D)
    with zipfile.ZipFile(out / "binary.zip", "w") as zf:
        chunks = [rng.randbytes(rng.randint(16, 256)) for _ in range(512)]
        add(zf, "binary.bin", b"".join(rng.choice(chunks) for _ in range(30000))[: 4 << 20], D)
    with zipfile.ZipFile(out / "stored.zip", "w") as zf:
        add(zf, "random.bin", rng.randbytes(4 << 20), S)
    with zipfile.ZipFile(out / "many.zip", "w") as zf:
        for i in range(500):
            add(zf, f"d{i % 10}/f{i:03}.txt", text(rng, rng.randint(100, 8000)), D)
    with zipfile.ZipFile(out / "odd.zip", "w") as zf:
        for n in range(65):
            add(zf, f"odd{n:02}.bin", rng.randbytes(n), S)
    for p in sorted(out.glob("*.zip")):
        print(p.name, p.stat().st_size)


if __name__ == "__main__":
    main()
