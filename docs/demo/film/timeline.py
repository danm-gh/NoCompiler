"""Shared timeline for the NoCompiler demo film.

Two clocks:

- story time: the action (motion, camera, screens, sound cues) is authored on
  this clock. `STORY`, `BEAT` and `shot()` are in story time.
- film time: what the viewer sees. `SHOTS`, `CAPTIONS`, `TOTAL` and `NFRAMES`
  are in film time.

`KNOTS` maps one to the other, piecewise linearly, so a beat can be given more
screen time (to read a caption) without re-authoring its motion. Frames are
1-based like Blender's. See ../SCRIPT.md for the story.
"""

FPS = 24
W, H = 1920, 1080

# story-time shots: (name, start, end)
STORY = [
    ("workshop", 0.0, 8.0),       # the Compiler builds every block alone; the bench is empty
    ("build_bug", 8.0, 15.0),     # source in, a block with a use-after-free out
    ("gate_reject", 15.0, 23.0),  # the Checker takes the bench and stops the block at `lw`
    ("optimize", 23.0, 30.0),     # the AI agent rebuilds the -O3 block, far smaller
    ("gate_accept", 30.0, 38.0),  # both blocks on the bench: equivalent, green
    ("lean", 38.0, 44.0),         # the theorem engraved on the bench's base
    ("together", 44.0, 50.0),     # both builders, every block through the bench
    ("endcard", 50.0, 55.0),      # NoCompiler -> Not Only Compilers
]

# (story time, film time): the film is longer, so captions can be read
KNOTS = [
    (0.0, 0.0), (8.0, 9.5),
    (15.0, 18.0),
    (17.3, 21.6), (18.9, 23.3), (23.0, 28.0),
    (24.4, 29.6), (30.0, 38.0),
    (38.0, 47.0),
    (44.0, 53.0),
    (50.0, 60.0),
    (55.0, 66.0),
]


def to_film(ts):
    """Story time -> film time."""
    for (s0, f0), (s1, f1) in zip(KNOTS, KNOTS[1:]):
        if ts <= s1:
            return f0 + (max(ts, s0) - s0) * (f1 - f0) / (s1 - s0) if ts >= s0 else f0 + (ts - s0)
    s0, f0 = KNOTS[-1]
    return f0 + (ts - s0)


def to_story(tf):
    """Film time -> story time."""
    for (s0, f0), (s1, f1) in zip(KNOTS, KNOTS[1:]):
        if tf <= f1:
            return s0 + (tf - f0) * (s1 - s0) / (f1 - f0) if tf >= f0 else s0 + (tf - f0)
    s0, f0 = KNOTS[-1]
    return s0 + (tf - f0)


SHOTS = [(n, to_film(a), to_film(b)) for n, a, b in STORY]
TOTAL = SHOTS[-1][2]
NFRAMES = round(TOTAL * FPS)

# Lower-third captions in film time: (start, end, text). compose.py fades them.
CAPTIONS = [
    (0.6, 5.3, "Since 1951, compilers have turned our source code into machine code."),
    (5.8, 9.4, "Nearly every program we run has passed through one."),
    (9.9, 13.5, "But compilers have bugs."),
    (13.8, 17.9, "A compiler bug can break even a memory-safe language like Rust."),
    (18.5, 22.9, "Our NoCompiler checks memory safety on the machine code itself."),
    (23.4, 27.6, "The memory-safety violation is rejected."),
    (28.0, 32.2, "Compilers also emit machine code that is not fully optimized."),
    (32.3, 36.3, "AI agents can go beyond standard compiler optimization:"),
    (36.3, 40.1, "up to 2.6× faster machine code."),
    (40.4, 46.3, "Our NoCompiler proves each rewrite equivalent to the original."),
    (47.6, 52.5, "The checker itself is proved sound in Lean 4."),
    (53.5, 59.4, "Compiler, human, or AI agent: verify and optimize the machine code that runs."),
]

# Name tags over the characters and, in shot 1, over the source and the machine
# code, in story time: (who, start, end, title, subtitle).
# scene.py writes where each one's anchor lands on screen; compose.py draws them.
TAGS = [
    ("compiler", 0.9, 7.2, "Compiler", "1951 –"),
    ("source", 1.6, 4.3, "Source code", ""),
    ("machine", 2.3, 4.3, "Machine code", ""),
    ("checker", 15.9, 17.25, "NoCompiler", "2026 –"),
    ("agent", 24.0, 27.6, "AI agent", "2020s –"),
]

# Story beats (story time) shared by scene.py, textures.py and audio.py.
BEAT = {
    "period": 2.0,
    "rust_sheet": 8.4,     # the Rust sheet lands on the bench
    "bug_build": 9.6,      # the Compiler starts hammering the block
    "bug_built": 12.0,
    "bug_pulse": 12.6,     # the `lw` line pulses red
    "bug_push": 13.6,
    "checker_up": 15.2,    # the Checker rises into the bench
    "scan0": 17.3,         # the block is under the arch; the scan starts
    "dealloc": 18.1,       # the capability disappears
    "reject": 18.9,        # rejected at `lw`
    "turn": 20.2,          # the Compiler turns to look
    "rebuild": 21.4,
    "ai_in": 23.2,         # the AI agent darts in
    "ai_scan": 24.6,
    "ai_build": 26.0,
    "ai_done": 28.0,
    "pair_in": 30.2,
    "pair_scan": 32.0,
    "equiv": 34.2,
    "accept": 34.8,
    "period2": 1.5,
}


def frame(t):
    """Film seconds -> 1-based frame number."""
    return int(round(t * FPS)) + 1


def shot(name):
    """A shot's (start, end) in story time."""
    for n, a, b in STORY:
        if n == name:
            return a, b
    raise KeyError(name)


def shot_at(t):
    """The shot at story time t."""
    for n, a, b in STORY:
        if a <= t < b:
            return n
    return STORY[-1][0]
