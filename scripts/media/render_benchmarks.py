#!/usr/bin/env python3
"""Render the animated benchmark figures used in README section 2.

    python3 scripts/media/render_benchmarks.py

Writes media/bench-memory-safety.gif and media/bench-equivalence.gif.
Needs Pillow and the Inter / DejaVu fonts (fonts-inter, fonts-dejavu).
Numbers below must be kept in sync with the README.
"""

from __future__ import annotations

import math
import pathlib

from PIL import Image, ImageDraw, ImageFont

ROOT = pathlib.Path(__file__).resolve().parents[2]
OUT = ROOT / "media"

S = 2  # supersampling factor; frames are drawn at S× and downscaled
W = 1200
FRAME_MS = 40

# ---------------------------------------------------------------- palette
BG = "#0d1117"
PANEL = "#161b22"
GRID = "#21262d"
TEXT = "#e6edf3"
MUTED = "#8b949e"
DIM = "#484f58"
GREEN = "#3fb950"
CLANG15 = "#545d68"
CLANG23 = "#8b949e"
SONNET = "#f0883e"
GPT = "#58a6ff"

INTER = "/usr/share/fonts/opentype/inter/Inter-{}.otf"
MONO = "/usr/share/fonts/truetype/dejavu/DejaVuSansMono.ttf"
MONO_B = "/usr/share/fonts/truetype/dejavu/DejaVuSansMono-Bold.ttf"
SYM = "/usr/share/fonts/truetype/dejavu/DejaVuSans-Bold.ttf"


def font(path: str, size: float) -> ImageFont.FreeTypeFont:
    return ImageFont.truetype(path, round(size * S))


def inter(weight: str, size: float) -> ImageFont.FreeTypeFont:
    return font(INTER.format(weight), size)


def ease_out(t: float) -> float:
    t = min(max(t, 0.0), 1.0)
    return 1 - (1 - t) ** 3


def mix(c1: str, c2: str, t: float) -> tuple[int, int, int]:
    a = [int(c1[i : i + 2], 16) for i in (1, 3, 5)]
    b = [int(c2[i : i + 2], 16) for i in (1, 3, 5)]
    t = min(max(t, 0.0), 1.0)
    return tuple(round(x + (y - x) * t) for x, y in zip(a, b))


class Canvas:
    def __init__(self, h: int):
        self.h = h
        self.im = Image.new("RGB", (W * S, h * S), BG)
        self.d = ImageDraw.Draw(self.im)

    def text(self, xy, s, f, fill=TEXT, anchor="la"):
        self.d.text((xy[0] * S, xy[1] * S), s, font=f, fill=fill, anchor=anchor)

    def width(self, s, f) -> float:
        return self.d.textlength(s, font=f) / S

    def rrect(self, x0, y0, x1, y1, r, fill):
        if x1 - x0 < 0.5:
            return
        r = min(r, (x1 - x0) / 2, (y1 - y0) / 2)
        self.d.rounded_rectangle(
            (x0 * S, y0 * S, x1 * S, y1 * S), radius=r * S, fill=fill
        )

    def line(self, x0, y0, x1, y1, fill, w=1):
        self.d.line((x0 * S, y0 * S, x1 * S, y1 * S), fill=fill, width=w * S)

    def frame(self) -> Image.Image:
        return self.im.resize((W, self.h), Image.LANCZOS)


def header(c: Canvas, kicker: str, title: str, sub: str):
    c.text((56, 44), kicker, inter("SemiBold", 15), MUTED)
    c.text((56, 68), title, inter("Bold", 30))
    c.text((56, 114), sub, inter("Regular", 16), MUTED)


def save_gif(frames: list[Image.Image], hold_ms: int, path: pathlib.Path):
    # One shared palette (taken from the final, fullest frame) keeps colours
    # stable between frames and lets the encoder diff them efficiently.
    pal = frames[-1].quantize(colors=128, method=Image.Quantize.MEDIANCUT)
    q = [f.quantize(palette=pal, dither=Image.Dither.NONE) for f in frames]
    durations = [FRAME_MS] * (len(q) - 1) + [hold_ms]
    q[0].save(
        path,
        save_all=True,
        append_images=q[1:],
        duration=durations,
        loop=0,
        optimize=True,
        disposal=1,
    )
    print(f"wrote {path.relative_to(ROOT)}  ({len(q)} frames, {path.stat().st_size // 1024} KiB)")


# ======================================================= 2.1 memory safety
def memory_safety():
    H = 520
    total = 29
    rows = [
        ("Rust checker", "fast", 23, GREEN),
        ("Lean checker", "formally verified", 8, GREEN),
    ]
    cell, gap = 21, 6
    grid_x = 260
    n_frames = 95

    frames = []
    for fi in range(n_frames):
        c = Canvas(H)
        header(
            c,
            "BENCHMARK 2.1",
            "Memory safety of compiler-generated musl libc",
            "Unmodified machine code from musl libc, type-checked function by function.",
        )

        for ri, (name, tag, ok, col) in enumerate(rows):
            y = 180 + ri * 78
            c.text((56, y - 2), name, inter("SemiBold", 19))
            c.text((56, y + 24), tag, inter("Regular", 14), MUTED)
            start = 6 + ri * 10
            lit = 0
            for k in range(total):
                x = grid_x + k * (cell + gap)
                t = (fi - start - k * 1.1) / 6
                if k < ok:
                    fill = mix(GRID, col, ease_out(t))
                    if t >= 1:
                        lit += 1
                else:
                    fill = mix(GRID, "#30363d", ease_out(t))
                c.rrect(x, y, x + cell, y + cell * 2, 5, fill)
            done = fi - start - (total - 1) * 1.1 > 6
            num = ok if done else lit
            right = grid_x + total * (cell + gap) + 18
            c.text((right, y - 4), f"{num}", inter("Bold", 34), TEXT)
            nx = right + c.width(f"{num}", inter("Bold", 34))
            c.text((nx + 6, y + 10), f"/ {total}", inter("Medium", 18), MUTED)

        # stat tiles
        tiles = [
            ("0.4", " ms", "median checking time per function", "Rust checker", 0.4),
            ("0", "", "machine instructions modified", "verified as compiled", 0),
        ]
        ty = 360
        tw = (W - 56 * 2 - 24) / 2
        for ti, (val, unit, label, note, num) in enumerate(tiles):
            t = ease_out((fi - 48 - ti * 8) / 14)
            if t <= 0:
                continue
            x0 = 56 + ti * (tw + 24)
            dy = (1 - t) * 14
            c.rrect(x0, ty + dy, x0 + tw, ty + 112 + dy, 12, mix(BG, PANEL, t))
            c.text((x0 + 28, ty + 22 + dy), val, inter("Bold", 46), mix(BG, TEXT, t))
            vx = x0 + 28 + c.width(val, inter("Bold", 46))
            c.text((vx, ty + 42 + dy), unit, inter("SemiBold", 22), mix(BG, MUTED, t))
            c.text((x0 + 210, ty + 34 + dy), label, inter("SemiBold", 18), mix(BG, TEXT, t))
            c.text((x0 + 210, ty + 60 + dy), note, inter("Regular", 15), mix(BG, MUTED, t))

        frames.append(c.frame())
    save_gif(frames, 5000, OUT / "bench-memory-safety.gif")


# =================================================== 2.2 equivalence / AI
SERIES = [
    ("Clang 15 -O3", CLANG15),
    ("Clang 23 (tuned)", CLANG23),
    ("Sonnet 5.5", SONNET),
    ("gpt-6.2-sol", GPT),
]
FUNCS = [
    ("TFLM", "MultiplyByQuantizedMultiplier", [20, 18, 12, 11]),
    ("TFLM", "RoundingDivideByPOT", [7, 7, 5, 5]),
    ("libfixmath", "fix16_mul", [9, 9, 8, 7]),
    ("libfixmath", "fix16_sadd", [8, 7, 4, 3]),
    ("libfixmath", "fix16_lerp16", [9, 8, 7, 5]),
    ("ESP-DSP", "dsps_dp_s8_ansi", [585, 404, 424, 377]),
]


def equivalence():
    bar_h, bar_gap = 13, 4
    group_h = 4 * bar_h + 3 * bar_gap
    group_gap = 26
    top = 220
    H = top + len(FUNCS) * (group_h + group_gap) + 60
    x0, x1 = 400, 940  # 100 % of Clang 15 -O3 spans x0..x1
    stagger, grow = 5, 26
    check_start = (len(FUNCS) - 1) * stagger + grow + 4
    n_frames = check_start + 2 * len(FUNCS) + 12

    f_lib = inter("Medium", 13)
    f_sym = font(MONO_B, 15)
    f_val = inter("SemiBold", 13)
    f_best = inter("Bold", 13)
    f_leg = inter("Medium", 14)
    f_check = font(SYM, 13)

    frames = []
    for fi in range(n_frames):
        c = Canvas(H)
        header(
            c,
            "BENCHMARK 2.2",
            "AI-optimized machine code, proved equivalent",
            "Estimated cycles on SiFive U74 (llvm-mca), relative to Clang 15 -O3. Shorter is faster.",
        )

        # legend
        lx = 56
        for name, col in SERIES:
            c.rrect(lx, 166, lx + 14, 180, 3, col)
            c.text((lx + 22, 164), name, f_leg, TEXT)
            lx += 22 + c.width(name, f_leg) + 30
        c.text((lx + 10, 165), "✓", font(SYM, 14), GREEN)
        c.text((lx + 28, 164), "proved equivalent in Lean 4", f_leg, GREEN)

        # gridlines at 25 % steps
        g_top, g_bot = top - 10, top + len(FUNCS) * (group_h + group_gap) - group_gap + 10
        for p in (0, 25, 50, 75, 100):
            gx = x0 + (x1 - x0) * p / 100
            c.line(gx, g_top, gx, g_bot, GRID if p else "#30363d")
            c.text((gx, g_bot + 8), f"{p}%", inter("Medium", 12), DIM, anchor="ma")

        for gi, (lib, sym, vals) in enumerate(FUNCS):
            gy = top + gi * (group_h + group_gap)
            c.text((56, gy + group_h / 2 - 19), lib, f_lib, MUTED)
            c.text((56, gy + group_h / 2 + 1), sym, f_sym, TEXT)
            base = vals[0]
            best = min(vals)
            t = ease_out((fi - gi * stagger) / grow)
            for si, v in enumerate(vals):
                by = gy + si * (bar_h + bar_gap)
                frac = v / base
                bx1 = x0 + (x1 - x0) * frac * t
                c.rrect(x0, by, bx1, by + bar_h, 3, SERIES[si][1])
                if t <= 0:
                    continue
                shown = round(v * t) if t < 1 else v
                label = f"{shown}"
                if si >= 1 and t >= 1 and v != base:
                    label += f"  {round((v - base) / base * 100):+d}%".replace("-", "−")
                is_best = si >= 2 and v == best and v < base
                fnt = f_best if is_best else f_val
                col = TEXT if is_best else MUTED
                c.text((bx1 + 8, by + bar_h / 2), label, fnt, col, anchor="lm")
                if si >= 2:
                    ct = (fi - check_start - gi * 2) / 4
                    if ct > 0:
                        lx = bx1 + 8 + c.width(label, fnt) + 8
                        c.text((lx, by + bar_h / 2), "✓", f_check, mix(BG, GREEN, ct), anchor="lm")

        frames.append(c.frame())
    save_gif(frames, 6000, OUT / "bench-equivalence.gif")


if __name__ == "__main__":
    OUT.mkdir(exist_ok=True)
    memory_safety()
    equivalence()
