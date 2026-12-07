"""Modeled whole-program speedup from profile.py's JSON files.

Usage: python3 -I summarize.py [PROFILES]   (default WORK/profiles)
Expects BUILD-ARCHIVE.json and BUILD-x-ARCHIVE.json (the crc32x relink) for each pair.
Prints, per build, archive and llvm-mca CPU: the crc32 share of modeled cycles, the crc32
cycles before and after, and total modeled cycles before/after (their ratio is the estimate).
"""

import json
import os
import sys
from pathlib import Path

WORK = Path(os.environ.get("WORK", Path.home() / ".cache/nocompiler-unzip"))


def main():
    d = Path(sys.argv[1]) if len(sys.argv) > 1 else WORK / "profiles"
    print("| build | archive | model | crc32 share | crc32 Mcycles before → after | total Mcycles before → after | modeled speedup |")
    print("| --- | --- | --- | ---: | ---: | ---: | ---: |")
    for f in sorted(d.glob("*.json")):
        build, archive = f.stem.rsplit("-", 1)
        if build.endswith("-x"):
            continue
        x = d / f"{build}-x-{archive}.json"
        if not x.exists():
            continue
        o, n = json.loads(f.read_text()), json.loads(x.read_text())
        for cpu, oc in o["cpus"].items():
            if cpu not in n["cpus"]:
                continue
            co, cn = oc["cycles"], n["cpus"][cpu]["cycles"]
            to, tn = sum(co.values()), sum(cn.values())
            print(f"| {build} | {archive} | {cpu} | {100 * co.get('crc32', 0) / to:.1f}% | "
                  f"{co.get('crc32', 0) / 1e6:.2f} → {cn.get('crc32', 0) / 1e6:.2f} | "
                  f"{to / 1e6:.1f} → {tn / 1e6:.1f} | {to / tn:.2f}x |")


if __name__ == "__main__":
    main()
