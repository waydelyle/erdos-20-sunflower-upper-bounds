"""Rebuild figures/diagnostic.png from data/profiles.csv.
Requires Pillow and Arial or DejaVu Sans."""
import csv
import os
import pathlib
from PIL import Image, ImageDraw, ImageFont

REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent
DATA_PATH = REPO_ROOT / "data" / "profiles.csv"
OUT_PATH = REPO_ROOT / "figures" / "diagnostic.png"


def load_font(size, bold=False):
    candidates = [
        "/System/Library/Fonts/Supplemental/Arial" + (" Bold" if bold else "") + ".ttf",
        "/usr/share/fonts/truetype/dejavu/DejaVuSans" + ("-Bold" if bold else "") + ".ttf",
        "DejaVuSans" + ("-Bold" if bold else "") + ".ttf",
    ]
    for path in candidates:
        if os.path.exists(path):
            return ImageFont.truetype(path, size)
    return ImageFont.load_default()


def main():
    im = Image.new("RGB", (2400, 1360), "white")
    draw = ImageDraw.Draw(im)

    ink = "#112942"
    blue = "#166A79"
    dark = "#094852"
    coral = "#A63D1F"
    gray = "#52667C"
    pale = "#DCE5ED"
    badge_bg = "#E8F4F6"
    badge_border = "#9AC4CC"
    gain_fill = "#F4EFEA"

    def label(x, y, text, size, color=ink, bold=False, anchor="lm"):
        draw.text((x, y), str(text), font=load_font(size, bold), fill=color, anchor=anchor)

    def line(x1, y1, x2, y2, color, width=3):
        draw.line((x1, y1, x2, y2), fill=color, width=width)

    with DATA_PATH.open(encoding="utf-8") as fp:
        data = list(csv.DictReader(fp))

    # Header
    label(90, 68, "ERDOS #20   |   3-UNIFORM SUNFLOWER-FREE FAMILIES", 28, blue, True)
    label(90, 146, "Improved Upper Bounds for 5, 6, and 7 Petals", 66, ink, True)
    label(
        90,
        220,
        "Largest integer upper bound M(k) by heavy-block count h across all 64 matching profiles; peak sets each bound.",
        32,
        gray,
    )

    panels = [
        (5, 146, 134, 135, "-12 (-8.2%)", 120, 150, 5),
        (6, 255, 237, 238, "-18 (-7.1%)", 210, 260, 10),
        (7, 474, 416, 417, "-58 (-12.2%)", 390, 480, 15),
    ]

    for i, (k, prior, best, thresh, delta_str, lo, hi, step) in enumerate(panels):
        x = 90 + 765 * i
        vals = [
            max(int(r["upper"]) for r in data if int(r["petals"]) == k and int(r["heavy"]) == h)
            for h in range(k)
        ]
        assert max(vals) == best, f"Peak mismatch for k={k}: {max(vals)} != {best}"

        # Panel header + reduction pill
        label(x, 306, f"{k} petals", 40, ink, True)
        label(x + 680, 306, f"M({k}) <= {best}", 38, dark, True, "rm")
        draw.rounded_rectangle(
            (x, 336, x + 680, 386),
            radius=10,
            fill=badge_bg,
            outline=badge_border,
            width=2,
        )
        label(x + 18, 361, f"Gain: {delta_str}", 26, dark, True)
        label(x + 662, 361, f"f(3,{k}) <= {thresh}", 26, ink, False, "rm")

        x0 = x + 76
        x1 = x + 680
        y_top = 445
        y_bot = 955

        def y_of(val):
            return y_bot - (y_bot - y_top) * (val - lo) / (hi - lo)

        # Light band between prior bound and new upper bound
        draw.rectangle((x0, y_of(prior), x1, y_of(best)), fill=gain_fill)

        # Horizontal gridlines
        for val in range(lo, hi + 1, step):
            y = y_of(val)
            line(x0, y, x1, y, pale, 2)
            label(x0 - 16, y, val, 26, gray, False, "rm")

        # Prior bound dashed line
        yp = y_of(prior)
        for sx in range(x0, x1, 26):
            line(sx, yp, min(sx + 15, x1), yp, coral, 4)
        label(x1, yp - 24, f"Prior (Axante et al.): {prior}", 25, coral, True, "rm")

        # Curve across h = 0..k-1
        pts = [(x0 + 34 + (x1 - x0 - 68) * j / (k - 1), y_of(z)) for j, z in enumerate(vals)]
        draw.line(pts, fill=blue, width=6)

        # Points and value labels
        for j, ((u, y), z) in enumerate(zip(pts, vals)):
            is_peak = z == best
            rad = 14 if is_peak else 10
            draw.ellipse(
                (u - rad, y - rad, u + rad, y + rad),
                outline=dark,
                fill=dark if is_peak else "white",
                width=4,
            )
            label(u, y - 34, z, 28, dark, is_peak, "mm")
            label(u, 990, j, 27, gray, False, "mm")

        label((x0 + x1) // 2, 1044, "Heavy blocks h in maximum matching", 27, ink, True, "mm")

    # Footer with attribution, lower-bound context, and verification receipts
    line(90, 1106, 2310, 1106, pale, 3)
    label(
        90,
        1152,
        "Prior upper bounds: Axante et al., arXiv:2609.06175 (Sept 2026, Cor. 4.3): M(5) <= 146, M(6) <= 255, M(7) <= 474.",
        27,
        ink,
    )
    label(
        90,
        1202,
        "Lower-bound context (k = 7): 266 <= M(7) <= 416.  266-triple witness by Doruk Cetin (Dec 2026, Zenodo 10.5281/zenodo.25758084; verified in lean/Cetin.lean).",
        27,
        dark,
        True,
    )
    label(
        90,
        1252,
        "Lean 4.36.0 receipts: lean/Upper.lean certifies all 64 matching profiles (0 axioms on table bounds; zero sorry / native_decide).",
        26,
        gray,
    )
    label(
        90,
        1298,
        "Adversarial audit: verification/adversarial_audit.py checks 12,000 cross-intersecting triples, 1,350 heavy-light pairs, 600 cross-heavy trials, and 62 families (0 counterexamples).",
        26,
        gray,
    )

    # Quantize gently with adaptive palette for crisp text and compact file size (<= 150 KB)
    out = im.convert("P", palette=Image.ADAPTIVE, colors=64)
    out.save(OUT_PATH, dpi=(300, 300), optimize=True)
    size_bytes = OUT_PATH.stat().st_size
    print(f"Wrote {OUT_PATH.relative_to(REPO_ROOT)} ({size_bytes} bytes)")
    if size_bytes > 150_000:
        raise RuntimeError(f"Diagnostic PNG exceeds 150 KB budget: {size_bytes} bytes")


if __name__ == "__main__":
    main()
