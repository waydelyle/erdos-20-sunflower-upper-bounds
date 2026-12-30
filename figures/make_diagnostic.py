"""Rebuild figures/diagnostic.png from data/profiles.csv with full preflight
validation and atomic staged output.
Requires Pillow and Arial or DejaVu Sans when rendering PNG output."""
from __future__ import annotations

import argparse
import copy
import os
import pathlib
import shutil
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True

REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent
_VERIFICATION_DIR = REPO_ROOT / "verification"
if str(_VERIFICATION_DIR) not in sys.path:
    sys.path.insert(0, str(_VERIFICATION_DIR))

import verify_upper as _vu  # noqa: E402

_require = _vu._require

PANELS = (
    (5, 146, 134, 135, "-12 (-8.2%)", 120, 150, 5),
    (6, 255, 237, 238, "-18 (-7.1%)", 210, 260, 10),
    (7, 474, 416, 417, "-58 (-12.2%)", 390, 480, 15),
)
PNG_SIGNATURE = b"\x89PNG\r\n\x1a\n"
PNG_MAX_BYTES = 150_000


def load_font(size: int, bold: bool = False):
    from PIL import ImageFont

    candidates = [
        "/System/Library/Fonts/Supplemental/Arial" + (" Bold" if bold else "") + ".ttf",
        "/usr/share/fonts/truetype/dejavu/DejaVuSans" + ("-Bold" if bold else "") + ".ttf",
        "DejaVuSans" + ("-Bold" if bold else "") + ".ttf",
    ]
    for path in candidates:
        if os.path.exists(path):
            return ImageFont.truetype(path, size)
    return ImageFont.load_default()


def run_preflight(
    paths: _vu.RepoArtifactPaths,
) -> list[tuple[tuple[int, int, int, int, str, int, int, int], list[int]]]:
    """Run complete artifact and data validation BEFORE any figure generation."""
    summary, rows = _vu.validate_repo_artifacts(paths, verbose=False)
    panel_series: list[tuple[tuple[int, int, int, int, str, int, int, int], list[int]]] = []
    for panel in PANELS:
        k, prior, best, thresh, delta_str, lo, hi, step = panel
        d = k - 1
        res = summary.by_d[d]
        _require(res.prior == prior, f"Panel prior mismatch for k={k}")
        _require(res.target == best, f"Panel best mismatch for k={k}")
        _require(best + 1 == thresh, f"Panel threshold mismatch for k={k}")
        diff = prior - best
        expected_delta = f"-{diff} (-{100.0 * diff / prior:.1f}%)"
        _require(delta_str == expected_delta, f"Panel delta mismatch for k={k}")

        vals: list[int] = []
        for h in range(k):
            matching = [row[5] for row in rows if row[0] == k and row[1] == h]
            _require(len(matching) == k - h, f"Missing profile rows for k={k}, h={h}")
            peak_h = max(matching)
            _require(lo <= peak_h <= hi, f"Panel y-value {peak_h} out of [{lo}, {hi}] for k={k}")
            vals.append(peak_h)
        _require(max(vals) == best, f"Peak mismatch for k={k}: {max(vals)} != {best}")
        _require(
            tuple(vals) == res.upper_by_h,
            f"Panel series mismatch for k={k}: {vals!r} != {res.upper_by_h!r}",
        )
        panel_series.append((panel, vals))
    return panel_series


def render_diagnostic_png(
    panel_series: list[tuple[tuple[int, int, int, int, str, int, int, int], list[int]]],
    out_path: pathlib.Path,
) -> int:
    """Render diagnostic PNG to a temporary file and atomically replace out_path."""
    _require(
        out_path.parent.exists() and out_path.parent.is_dir(),
        f"Output directory does not exist: {out_path.parent}",
    )
    from PIL import Image, ImageDraw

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

    for i, ((k, prior, best, thresh, delta_str, lo, hi, step), vals) in enumerate(panel_series):
        x = 90 + 765 * i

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

        def y_of(val: float) -> float:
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

    fd, tmp_name = tempfile.mkstemp(
        prefix=".tmp_diagnostic_",
        suffix=".png",
        dir=str(out_path.parent),
    )
    os.close(fd)
    tmp_path = pathlib.Path(tmp_name)
    try:
        out.save(tmp_path, format="PNG", dpi=(300, 300), optimize=True)
        raw_png = tmp_path.read_bytes()
        _require(
            raw_png.startswith(PNG_SIGNATURE),
            "Staged diagnostic output does not have a valid PNG header",
        )
        size_bytes = len(raw_png)
        _require(
            0 < size_bytes <= PNG_MAX_BYTES,
            f"Diagnostic PNG exceeds {PNG_MAX_BYTES} byte budget: {size_bytes} bytes",
        )
        os.replace(tmp_path, out_path)
    except Exception:
        if tmp_path.exists():
            tmp_path.unlink()
        raise
    return size_bytes


def run_selftest(paths: _vu.RepoArtifactPaths) -> None:
    # 1. Pre-validate all shipped baselines first (zero writes).
    run_preflight(paths)

    baseline_profiles = _vu._read_strict_utf8_lf(paths.profiles)
    baseline_zenodo = _vu.validate_zenodo_file(paths.zenodo)
    baseline_readme = _vu._read_strict_utf8_lf(paths.readme)
    baseline_paper = _vu._read_strict_utf8_lf(paths.paper)
    baseline_upper = _vu._read_strict_utf8_lf(paths.upper_lean)
    baseline_cetin = _vu._read_strict_utf8_lf(paths.cetin_lean)

    script_path = pathlib.Path(__file__).resolve()
    checks = 0

    with tempfile.TemporaryDirectory(prefix="make_diagnostic_selftest_") as tmpdir:
        tmp = pathlib.Path(tmpdir)

        # 2. Positive controls: --check-only (zero writes) and staged render to temp PNG.
        check_out = tmp / "should_not_exist_check_only.png"
        proc_check = subprocess.run(
            _vu._python_subprocess_cmd(
                script_path,
                "--check-only",
                "--output",
                str(check_out),
            ),
            capture_output=True,
            text=True,
            check=False,
        )
        _require(proc_check.returncode == 0, f"--check-only failed: {proc_check.stderr}")
        _require(not check_out.exists(), "--check-only unexpectedly wrote a PNG file")
        checks += 1

        valid_link = tmp / "valid_profiles_link.csv"
        valid_link.symlink_to(paths.profiles)
        rendered_out = tmp / "rendered.png"
        proc_render = subprocess.run(
            _vu._python_subprocess_cmd(
                script_path,
                str(valid_link),
                str(rendered_out),
            ),
            capture_output=True,
            text=True,
            check=False,
        )
        _require(proc_render.returncode == 0, f"Valid staged render failed: {proc_render.stderr}")
        _require(rendered_out.exists(), "Valid staged render did not produce PNG")
        rendered_bytes = rendered_out.read_bytes()
        _require(rendered_bytes.startswith(PNG_SIGNATURE), "Rendered output is not valid PNG")
        _require(
            0 < len(rendered_bytes) <= PNG_MAX_BYTES,
            f"Rendered PNG size out of budget: {len(rendered_bytes)}",
        )
        leftovers = list(tmp.glob(".tmp_diagnostic_*"))
        _require(len(leftovers) == 0, f"Leftover staging files after render: {leftovers!r}")
        checks += 1

        # 3. Hostile negative controls guaranteeing ZERO PNG writes and untouched sentinels.
        sentinel_bytes = b"SENTINEL_UNTOUCHED_PNG_BYTES"
        sentinel_out = tmp / "sentinel.png"
        sentinel_out.write_bytes(sentinel_bytes)

        bad_csv_bound = tmp / "bad_bound.csv"
        bad_csv_bound.write_bytes(
            baseline_profiles.replace("7,3,3,54,2496,416", "7,3,3,54,2496,415").encode("utf-8")
        )
        bad_csv_upper = tmp / "PROFILES.CSV"
        bad_csv_upper.write_bytes(
            baseline_profiles.replace("5,0,0,18,0,0", "05,0,0,18,0,0").encode("utf-8")
        )
        bad_csv_link = tmp / "bad_csv_symlink"
        bad_csv_link.symlink_to(bad_csv_bound)

        bad_csv_crlf = tmp / "bad_crlf.csv"
        bad_csv_crlf.write_bytes(baseline_profiles.replace("\n", "\r\n").encode("utf-8"))

        bad_z_orcid = copy.deepcopy(baseline_zenodo)
        bad_z_orcid["creators"][0]["orcid"] = "0009-0002-3379-4541"
        bad_z_path = tmp / "bad_zenodo.json"
        bad_z_path.write_bytes((_vu._dump_strict_json(bad_z_orcid) + "\n").encode("utf-8"))

        bad_z_dup = tmp / "bad_zenodo_dup.json"
        bad_z_dup.write_bytes(
            (
                '{"title": "a", "titl\\u0065": "b"}\n'
            ).encode("utf-8")
        )

        bad_readme = tmp / "README.md"
        bad_readme.write_bytes(
            baseline_readme.replace("**237**", "**236**").encode("utf-8")
        )
        bad_paper = tmp / "proof.md"
        bad_paper.write_bytes(
            baseline_paper.replace("| 5 | 146 | 134 | 135 |", "| 5 | 146 | 133 | 134 |").encode("utf-8")
        )
        bad_upper = tmp / "Upper.lean"
        bad_upper.write_bytes(
            baseline_upper.replace("decide +kernel", "sorry", 1).encode("utf-8")
        )
        bad_cetin = tmp / "Cetin.lean"
        bad_cetin.write_bytes(
            baseline_cetin.replace("[0, 1, 2]", "[0, 01, 2]", 1).encode("utf-8")
        )

        hostile_cases: list[tuple[str, list[str]]] = [
            ("csv_wrong_bound", ["--profiles", str(bad_csv_bound)]),
            ("csv_uppercase_positional", [str(bad_csv_upper)]),
            ("csv_symlink_positional", [str(bad_csv_link)]),
            ("csv_crlf", ["--data", str(bad_csv_crlf)]),
            ("zenodo_bad_orcid", ["--zenodo", str(bad_z_path)]),
            ("zenodo_dup_decoded_key", [str(bad_z_dup)]),
            ("readme_tampered", ["--readme", str(bad_readme)]),
            ("paper_tampered", ["--paper", str(bad_paper)]),
            ("upper_lean_sorry", ["--upper-lean", str(bad_upper)]),
            ("cetin_lean_noncanon", ["--cetin-lean", str(bad_cetin)]),
        ]

        for label, extra in hostile_cases:
            fresh_out = tmp / f"must_not_exist_{label}.png"
            for target_out in (fresh_out, sentinel_out):
                proc = subprocess.run(
                    _vu._python_subprocess_cmd(
                        script_path,
                        *extra,
                        "--output",
                        str(target_out),
                    ),
                    capture_output=True,
                    text=True,
                    check=False,
                )
                _require(
                    proc.returncode != 0,
                    f"Hostile figure control unexpectedly passed: {label}",
                )
            _require(
                not fresh_out.exists(),
                f"ZERO-WRITE VIOLATION: PNG written on hostile input {label}",
            )
            _require(
                sentinel_out.read_bytes() == sentinel_bytes,
                f"ZERO-WRITE VIOLATION: sentinel PNG modified on hostile input {label}",
            )
            leftovers = list(tmp.glob(".tmp_diagnostic_*"))
            _require(
                len(leftovers) == 0,
                f"Leftover temp file after hostile input {label}: {leftovers!r}",
            )
            checks += 1

        # Directory copy with tampered .zenodo.json: verify zero writes to its figures/diagnostic.png.
        repo_copy = tmp / "repo_copy"
        for rel in (
            "data/profiles.csv",
            ".zenodo.json",
            "README.md",
            "paper/proof.md",
            "lean/Upper.lean",
            "lean/Cetin.lean",
            "lean/Seven.lean",
        ):
            dst = repo_copy / rel
            dst.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(paths.repo_root / rel, dst)
        (repo_copy / "figures").mkdir(parents=True, exist_ok=True)
        shutil.copy2(bad_z_path, repo_copy / ".zenodo.json")
        proc_dir = subprocess.run(
            _vu._python_subprocess_cmd(script_path, str(repo_copy)),
            capture_output=True,
            text=True,
            check=False,
        )
        _require(
            proc_dir.returncode != 0,
            "Hostile repo_copy directory unexpectedly passed",
        )
        _require(
            not (repo_copy / "figures" / "diagnostic.png").exists(),
            "ZERO-WRITE VIOLATION: PNG written in hostile repo_copy",
        )
        checks += 1

    print(
        f"SELFTEST PASS: shipped baselines verified + {checks} positive/hostile controls passed "
        f"with ZERO PNG writes on corrupted inputs (optimize={sys.flags.optimize}, "
        f"dont_write_bytecode={sys.flags.dont_write_bytecode})"
    )


def build_arg_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        description="Validate all Erdos #20 artifacts and build figures/diagnostic.png atomically."
    )
    parser.add_argument(
        "paths",
        nargs="*",
        help="Optional repo directory, input artifact paths, or output PNG path.",
    )
    parser.add_argument("--repo-root", type=pathlib.Path, default=None)
    parser.add_argument("--profiles", "--data", dest="profiles", type=pathlib.Path, default=None)
    parser.add_argument("--output", "-o", type=pathlib.Path, default=None)
    parser.add_argument("--zenodo", type=pathlib.Path, default=None)
    parser.add_argument("--readme", type=pathlib.Path, default=None)
    parser.add_argument("--paper", type=pathlib.Path, default=None)
    parser.add_argument("--upper-lean", type=pathlib.Path, default=None)
    parser.add_argument("--cetin-lean", type=pathlib.Path, default=None)
    parser.add_argument("--seven-lean", type=pathlib.Path, default=None)
    parser.add_argument(
        "--check-only",
        action="store_true",
        help="Run full preflight validation without writing any PNG output.",
    )
    parser.add_argument(
        "--selftest",
        action="store_true",
        help="Pre-validate shipped baselines and run hostile zero-write negative controls.",
    )
    return parser


def main(argv: list[str] | None = None) -> int:
    parser = build_arg_parser()
    args = parser.parse_args(argv)
    overrides: dict[str, pathlib.Path | None] = {
        "repo_root": args.repo_root,
        "profiles": args.profiles,
        "output": args.output,
        "zenodo": args.zenodo,
        "readme": args.readme,
        "paper": args.paper,
        "upper_lean": args.upper_lean,
        "cetin_lean": args.cetin_lean,
        "seven_lean": args.seven_lean,
    }
    overrides = _vu.apply_positional_paths(args.paths, overrides, allow_output_png=True)
    paths = _vu.resolve_repo_paths(
        repo_root=overrides["repo_root"],
        profiles=overrides["profiles"],
        zenodo=overrides["zenodo"],
        readme=overrides["readme"],
        paper=overrides["paper"],
        upper_lean=overrides["upper_lean"],
        cetin_lean=overrides["cetin_lean"],
        seven_lean=overrides["seven_lean"],
    )
    out_path = (
        overrides["output"]
        if overrides["output"] is not None
        else paths.repo_root / "figures" / "diagnostic.png"
    )

    if args.selftest:
        run_selftest(paths)
        return 0

    panel_series = run_preflight(paths)
    if args.check_only:
        print("CHECK-ONLY PASS: all preflight checks passed (0 PNG writes)")
        return 0

    size_bytes = render_diagnostic_png(panel_series, out_path)
    try:
        display_path = str(out_path.relative_to(paths.repo_root))
    except ValueError:
        display_path = str(out_path)
    print(f"Wrote {display_path} ({size_bytes} bytes)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
