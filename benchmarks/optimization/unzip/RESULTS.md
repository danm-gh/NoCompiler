# Results (cost model)

These numbers come from llvm-mca (LLVM 23.1.6) and QEMU 11.0 traces, not from hardware. See
[README.md](README.md) for the method. The model leaves out cache misses, branch mispredictions,
the kernel and I/O. Builds are Info-ZIP unzip 6.0 (Debian 6.0-28) with clang 23: `generic` is
`-O2`, `v2` is `-O3 -mcpu=neoverse-v2`. The rewrite is [asm/crc32_x.s](asm/crc32_x.s),
relinked (`CRC32_ASM=`). The v2 build uses Armv9 instructions, so it is modeled on V2 only.

## crc32 loop: modeled cycles per 8 bytes (steady state, `llvm-mca -iterations=1000`)

| loop | instructions | neoverse-v2 | neoverse-n1 |
| --- | ---: | ---: | ---: |
| original (clang, both builds): 8 x `ldrb/eor/and/ldr/eor` + loop control | 45 | 56.0 | 56.0 |
| rewrite: `ldr x; sub; crc32x; cmp; b.hi` | 5 | 1.0 | 2.0 |

The original is latency-bound: each byte waits on a table load (4 cycles) plus 3 ALU ops.
In the V2 model `crc32x` has latency 2, but the loop runs at 1 iteration per cycle, which
suggests the model forwards the accumulator early. That is the model's figure, not a
hardware measurement.

## Whole extraction: `unzip -qq -o ARCHIVE -d DIR` (from [summarize.py](summarize.py))

Each archive holds about 4 MiB of data ([mkinputs.py](mkinputs.py)): `stored` is
uncompressed random data, `text` and `binary` are deflated, and `many` is 500 small deflated
files.

| build | archive | model | crc32 share | crc32 Mcycles before → after | total Mcycles before → after | modeled speedup |
| --- | --- | --- | ---: | ---: | ---: | ---: |
| generic | binary | neoverse-v2 | 44.9% | 28.40 → 0.55 | 63.2 → 35.3 | 1.79x |
| generic | binary | neoverse-n1 | 34.1% | 28.40 → 1.05 | 83.2 → 55.8 | 1.49x |
| generic | many | neoverse-v2 | 42.3% | 14.59 → 0.29 | 34.5 → 20.2 | 1.71x |
| generic | many | neoverse-n1 | 31.6% | 14.59 → 0.55 | 46.2 → 32.2 | 1.44x |
| generic | stored | neoverse-v2 | 54.5% | 29.40 → 0.57 | 54.0 → 25.2 | 2.15x |
| generic | stored | neoverse-n1 | 37.3% | 29.40 → 1.09 | 78.9 → 50.6 | 1.56x |
| generic | text | neoverse-v2 | 54.8% | 29.40 → 0.57 | 53.7 → 24.8 | 2.16x |
| generic | text | neoverse-n1 | 43.7% | 29.40 → 1.09 | 67.2 → 38.9 | 1.73x |
| v2 | binary | neoverse-v2 | 54.4% | 28.40 → 0.55 | 52.2 → 24.3 | 2.14x |
| v2 | many | neoverse-v2 | 47.2% | 14.59 → 0.29 | 30.9 → 16.6 | 1.86x |
| v2 | stored | neoverse-v2 | 55.4% | 29.40 → 0.57 | 53.1 → 24.2 | 2.19x |
| v2 | text | neoverse-v2 | 59.7% | 29.40 → 0.57 | 49.2 → 20.4 | 2.41x |

The modeled whole-program speedup is 1.7x to 2.4x on Neoverse V2 and 1.4x to 1.7x on
Neoverse N1. Tacit measured 1.61x on Graviton4 hardware, on archives and builds that are not
public. The model's figures are likely higher than hardware would give:

- **Inflate is modeled too cheaply.** Real inflate pays for branch mispredictions and cache
  misses, which raise its share of the run, so crc32's real share is likely smaller.
- **Kernel and I/O time are not counted.** File writes take real time that the model omits.
