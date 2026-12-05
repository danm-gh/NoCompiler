"""Tile stills into one contact sheet: python contact.py OUT.png a.png b.png ..."""
import sys
from PIL import Image, ImageDraw
paths = sys.argv[2:]
ims = [Image.open(p).convert("RGB") for p in paths]
w, h = 640, 360
cols = 3
rows = (len(ims) + cols - 1) // cols
sheet = Image.new("RGB", (w * cols, h * rows))
d = ImageDraw.Draw(sheet)
for i, (p, im) in enumerate(zip(paths, ims)):
    x, y = (i % cols) * w, (i // cols) * h
    sheet.paste(im.resize((w, h)), (x, y))
    d.text((x + 8, y + 6), p.split("/")[-1], fill=(255, 255, 0))
sheet.save(sys.argv[1])
