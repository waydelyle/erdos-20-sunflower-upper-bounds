"""Independent exact checks for the reductions of paper/proof.md and
strict integrity verification for repository metadata, certificates, and prose.
No external packages required. Use Python 3.10 or newer.
All checks use always-on explicit exceptions active under -O and -OO."""
from __future__ import annotations

import argparse
import copy
import dataclasses
import hashlib
import json
import math
import pathlib
import re
import shutil
import subprocess
import sys
import tempfile
import typing
from itertools import combinations_with_replacement, product

REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent

_FORBIDDEN_TEXT_CHARS = frozenset("\x00\r\x0b\x0c\x1c\x1d\x1e\x85\u2028\u2029")
_CANONICAL_UINT_RE = re.compile(r"^(?:0|[1-9][0-9]*)$")
_CANONICAL_JSON_INT_RE = re.compile(r"^-?(?:0|[1-9][0-9]*)$")
_ORCID_RE = re.compile(r"^[0-9]{4}-[0-9]{4}-[0-9]{4}-[0-9]{3}[0-9X]$")

EXPECTED_PROFILES_HEADER = "petals,heavy,light,light_increment,sixths,upper"
EXPECTED_TARGETS = ((4, 146, 134), (5, 255, 237), (6, 474, 416))
EXPECTED_PENALTIES = {4: (13, 18), 5: (3, 3), 6: (24, 30)}
EXPECTED_TOTAL_MATRICES = 179_930
EXPECTED_TOTAL_LIGHT_PROFILES = 329
EXPECTED_TOTAL_MATCHING_PROFILES = 64

EXPECTED_STATIC_SHA256: dict[str, str] = {
    "README.md": "945130064857896eef0c739e16ff937e658c109b04353c7b0c0fb8284fc32627",
    "paper/proof.md": "987e2c7966b23748c1042d6df7e9afe24e8f827a8a2618389079ef90e28f1f2f",
    "lean/Upper.lean": "026b312afde02b2d95fad7f322f18e3a5e8d5c16e9a21e60ba4d9ec8cc9ddf4b",
    "lean/Cetin.lean": "5bbf45557ee8686529312639540d33385a3f0c00b9e275e9f71cac2b5629f1ee",
    "lean/Seven.lean": "e83ae094b0a0d8a465a097ff784c0efa18115b4184e31db8246b9c999b1b75dd",
}


def _require_expected_sha256(path: pathlib.Path, key: str) -> None:
    expected = EXPECTED_STATIC_SHA256[key]
    actual = hashlib.sha256(path.read_bytes()).hexdigest()
    _require(
        actual == expected,
        f"{path}: SHA-256 mismatch against release {key} ({actual} != {expected})",
    )

EXPECTED_ZENODO_KEYS = frozenset(
    {"title", "upload_type", "description", "creators", "license", "keywords"}
)
EXPECTED_ZENODO_TITLE = (
    "Improved Upper Bounds on 3-Uniform Sunflower-Free Families "
    "for 5, 6, and 7 Petals (Erdos Problem #20)"
)
EXPECTED_ZENODO_UPLOAD_TYPE = "dataset"
EXPECTED_ZENODO_DESCRIPTION = (
    "Improved upper bounds M(5) <= 134, M(6) <= 237, and M(7) <= 416 "
    "(forcing thresholds f(3,5) <= 135, f(3,6) <= 238, f(3,7) <= 417) "
    "for 3-uniform sunflower-free hypergraphs, with full proof, Lean 4.36.0 "
    "arithmetic/profile certificates, independent Lean 4 verification of "
    "Cetin's 266-triple 7-petal lower bound, and adversarial graph-lemma "
    "fuzzing suite."
)
EXPECTED_ZENODO_LICENSE = "MIT"
EXPECTED_ZENODO_KEYWORDS = [
    "sunflower conjecture",
    "Erdos problem 20",
    "3-uniform hypergraphs",
    "extremal combinatorics",
    "Lean 4",
]
EXPECTED_CREATOR_KEYS = frozenset({"name", "affiliation", "orcid"})
EXPECTED_CREATOR_NAME = "Lyle, Wayde"
EXPECTED_CREATOR_AFFILIATION = "Independent (Isle of Man)"
EXPECTED_CREATOR_ORCID = "0009-0002-3379-4540"


def _require(condition: object, message: object) -> None:
    if not condition:
        raise ValueError(str(message))


require = _require


def _python_subprocess_cmd(script_path: pathlib.Path, *extra_args: str) -> list[str]:
    cmd = [sys.executable, "-B"]
    if sys.flags.optimize >= 2:
        cmd.append("-OO")
    elif sys.flags.optimize == 1:
        cmd.append("-O")
    cmd.append(str(script_path))
    cmd.extend(extra_args)
    return cmd


def _validate_strict_text_str(text: str, *, source: str) -> None:
    _require(isinstance(text, str), f"{source}: text must be a string")
    for idx, ch in enumerate(text):
        code = ord(ch)
        _require(
            not (0xD800 <= code <= 0xDFFF),
            f"{source}: unpaired UTF-16 surrogate U+{code:04X} at offset {idx}",
        )
        _require(
            ch not in _FORBIDDEN_TEXT_CHARS,
            f"{source}: forbidden control or line-break char U+{code:04X} at offset {idx}",
        )


def _read_strict_utf8_lf(
    path: pathlib.Path,
    *,
    require_trailing_lf: bool = True,
    allow_empty: bool = False,
) -> str:
    _require(path.exists(), f"{path}: file does not exist")
    _require(path.is_file(), f"{path}: path is not a regular file")
    raw = path.read_bytes()
    _require(not raw.startswith(b"\xef\xbb\xbf"), f"{path}: UTF-8 BOM is forbidden")
    _require(b"\x00" not in raw, f"{path}: raw NUL byte is forbidden")
    _require(b"\r" not in raw, f"{path}: CR or CRLF line ending is forbidden")
    try:
        text = raw.decode("utf-8", errors="strict")
    except UnicodeDecodeError as exc:
        raise ValueError(f"{path}: invalid UTF-8 byte sequence: {exc}") from exc
    _validate_strict_text_str(text, source=str(path))
    if not allow_empty:
        _require(len(text) > 0, f"{path}: file must not be empty")
    if require_trailing_lf and len(text) > 0:
        _require(text.endswith("\n"), f"{path}: file must end with LF newline")
    return text


def _split_lf_lines(text: str, *, source: str) -> list[str]:
    _validate_strict_text_str(text, source=source)
    if text == "":
        return []
    if text.endswith("\n"):
        return text[:-1].split("\n")
    return text.split("\n")


def _parse_canonical_uint(token: str, *, context: str) -> int:
    _require(isinstance(token, str), f"{context}: token must be str")
    _require(
        _CANONICAL_UINT_RE.fullmatch(token) is not None,
        f"{context}: non-canonical non-negative integer {token!r}",
    )
    return int(token)


def _reject_json_constant(token: str) -> typing.NoReturn:
    raise ValueError(f"Non-standard JSON constant rejected: {token!r}")


def _parse_strict_json_int(token: str) -> int:
    _require(token != "-0", "JSON negative zero integer '-0' is forbidden")
    _require(
        _CANONICAL_JSON_INT_RE.fullmatch(token) is not None,
        f"Non-canonical JSON integer token: {token!r}",
    )
    return int(token)


def _parse_strict_json_float(token: str) -> float:
    val = float(token)
    _require(math.isfinite(val), f"JSON float overflow or non-finite value: {token!r}")
    _require(
        not (val == 0.0 and math.copysign(1.0, val) < 0.0),
        f"JSON negative zero float rejected: {token!r}",
    )
    if val == 0.0:
        mantissa = token.lstrip("+-").split("e")[0].split("E")[0]
        _require(
            not token.startswith("-") and all(ch in "0." for ch in mantissa),
            f"JSON float underflow to zero rejected: {token!r}",
        )
    return val


def _check_strict_json_string(value: str, *, context: str) -> None:
    _require(isinstance(value, str), f"{context}: expected string")
    for idx, ch in enumerate(value):
        code = ord(ch)
        _require(
            not (0xD800 <= code <= 0xDFFF),
            f"{context}: unpaired UTF-16 surrogate U+{code:04X} at offset {idx}",
        )
        _require(
            ch != "\x00",
            f"{context}: decoded NUL character rejected at offset {idx}",
        )
        _require(
            ch not in _FORBIDDEN_TEXT_CHARS,
            f"{context}: decoded forbidden control/line-break U+{code:04X} at offset {idx}",
        )


def _parse_strict_json_object(
    pairs: list[tuple[str, typing.Any]],
) -> dict[str, typing.Any]:
    out: dict[str, typing.Any] = {}
    for key, value in pairs:
        _check_strict_json_string(key, context="JSON object key")
        _require(key not in out, f"Duplicate JSON object key rejected: {key!r}")
        out[key] = value
    return out


def _walk_strict_json_tree(node: typing.Any, *, context: str = "JSON") -> None:
    if isinstance(node, dict):
        for key, value in node.items():
            _check_strict_json_string(key, context=f"{context} key")
            _walk_strict_json_tree(value, context=f"{context}[{key!r}]")
    elif isinstance(node, list):
        for idx, item in enumerate(node):
            _walk_strict_json_tree(item, context=f"{context}[{idx}]")
    elif isinstance(node, str):
        _check_strict_json_string(node, context=context)
    elif node is None or isinstance(node, bool) or isinstance(node, int):
        return
    elif isinstance(node, float):
        _require(math.isfinite(node), f"{context}: non-finite float rejected")
        _require(
            not (node == 0.0 and math.copysign(1.0, node) < 0.0),
            f"{context}: negative zero float rejected",
        )
    else:
        raise ValueError(f"{context}: unsupported JSON type {type(node).__name__}")


def _loads_strict_json(text: str, *, source: str = "<json>") -> typing.Any:
    _validate_strict_text_str(text, source=source)
    try:
        parsed = json.loads(
            text,
            parse_constant=_reject_json_constant,
            parse_int=_parse_strict_json_int,
            parse_float=_parse_strict_json_float,
            object_pairs_hook=_parse_strict_json_object,
        )
    except json.JSONDecodeError as exc:
        raise ValueError(f"{source}: invalid JSON syntax: {exc}") from exc
    _walk_strict_json_tree(parsed, context=source)
    return parsed


def _load_strict_json_file(path: pathlib.Path) -> typing.Any:
    text = _read_strict_utf8_lf(path)
    return _loads_strict_json(text, source=str(path))


def _dump_strict_json(obj: typing.Any, *, indent: int | None = 2) -> str:
    _walk_strict_json_tree(obj, context="JSON serialization")
    return json.dumps(obj, indent=indent, allow_nan=False, ensure_ascii=False)


def _validate_orcid_checksum(orcid: str) -> None:
    _require(isinstance(orcid, str), "ORCID must be a string")
    _require(_ORCID_RE.fullmatch(orcid) is not None, f"Invalid ORCID format: {orcid!r}")
    digits = orcid.replace("-", "")
    total = 0
    for ch in digits[:-1]:
        total = (total + int(ch)) * 2
    remainder = total % 11
    result = (12 - remainder) % 11
    expected = "X" if result == 10 else str(result)
    _require(
        digits[-1] == expected,
        f"ORCID ISO 7064 MOD 11-2 checksum mismatch for {orcid!r}: "
        f"expected {expected!r}, got {digits[-1]!r}",
    )


def validate_zenodo_data(data: typing.Any, *, source: str = ".zenodo.json") -> dict[str, typing.Any]:
    _walk_strict_json_tree(data, context=source)
    _require(isinstance(data, dict), f"{source}: top-level value must be a JSON object")
    actual_keys = set(data.keys())
    _require(
        actual_keys == EXPECTED_ZENODO_KEYS,
        f"{source}: closed-schema key mismatch: expected {sorted(EXPECTED_ZENODO_KEYS)}, "
        f"got {sorted(actual_keys)}",
    )
    _require(
        isinstance(data["title"], str) and data["title"] == EXPECTED_ZENODO_TITLE,
        f"{source}: title mismatch",
    )
    _require(
        isinstance(data["upload_type"], str)
        and data["upload_type"] == EXPECTED_ZENODO_UPLOAD_TYPE,
        f"{source}: upload_type mismatch",
    )
    _require(
        isinstance(data["description"], str)
        and data["description"] == EXPECTED_ZENODO_DESCRIPTION,
        f"{source}: description mismatch",
    )
    _require(
        isinstance(data["license"], str) and data["license"] == EXPECTED_ZENODO_LICENSE,
        f"{source}: license mismatch",
    )
    keywords = data["keywords"]
    _require(isinstance(keywords, list), f"{source}: keywords must be a list")
    _require(
        all(isinstance(item, str) for item in keywords),
        f"{source}: all keywords must be strings",
    )
    _require(
        keywords == EXPECTED_ZENODO_KEYWORDS,
        f"{source}: keywords mismatch: got {keywords!r}",
    )
    creators = data["creators"]
    _require(
        isinstance(creators, list) and len(creators) == 1,
        f"{source}: creators must be a single-element list",
    )
    creator = creators[0]
    _require(isinstance(creator, dict), f"{source}: creator entry must be a JSON object")
    creator_keys = set(creator.keys())
    _require(
        creator_keys == EXPECTED_CREATOR_KEYS,
        f"{source}: creator closed-schema key mismatch: expected "
        f"{sorted(EXPECTED_CREATOR_KEYS)}, got {sorted(creator_keys)}",
    )
    _require(
        isinstance(creator["name"], str) and creator["name"] == EXPECTED_CREATOR_NAME,
        f"{source}: creator name mismatch",
    )
    _require(
        isinstance(creator["affiliation"], str)
        and creator["affiliation"] == EXPECTED_CREATOR_AFFILIATION,
        f"{source}: creator affiliation mismatch",
    )
    orcid = creator["orcid"]
    _validate_orcid_checksum(orcid)
    _require(
        orcid == EXPECTED_CREATOR_ORCID,
        f"{source}: creator ORCID mismatch: expected {EXPECTED_CREATOR_ORCID!r}, got {orcid!r}",
    )
    return data


def validate_zenodo_file(path: pathlib.Path) -> dict[str, typing.Any]:
    data = _load_strict_json_file(path)
    return validate_zenodo_data(data, source=str(path))


@dataclasses.dataclass(frozen=True)
class DegreeResult:
    d: int
    k: int
    prior: int
    target: int
    D: int
    C: int
    M: int
    matrices: int
    caps: tuple[int, int, int]
    light_profiles: int
    increments: tuple[int, ...]
    upper_by_h: tuple[int, ...]
    rows: tuple[tuple[int, int, int, int, int, int], ...]


@dataclasses.dataclass(frozen=True)
class EnumerationSummary:
    by_d: dict[int, DegreeResult]
    rows: tuple[tuple[int, int, int, int, int, int], ...]
    total_matrices: int
    total_light_profiles: int


# Enumerate possible orders of the nontrivial components of G-X.
# Charge all edges incident to X against the degree budget of X.
def shapes(d: int, budget: int, least: int = 2) -> typing.Iterator[tuple[int, ...]]:
    yield ()
    for m in range(least, 2 * budget + 2):
        for tail in shapes(d, budget - m // 2, m):
            yield (m,) + tail


def profile(d: int, nu: int) -> typing.Iterator[tuple[int, tuple[int, ...], int]]:
    for u in range(nu + 1):
        for a in shapes(d, nu - u):
            yield u, a, u * d + sum(min(m * (m - 1) // 2, m * d // 2) for m in a)


def check_matrix(d: int) -> tuple[int, tuple[int, int, int]]:
    # If a cell has at least two labels, no off-column cell of the opposite
    # row can have any. For positive residue put a known active column first.
    best = [0, 0, 0]
    visited = 0
    for cells in product(range(d + 1), repeat=6):
        visited += 1
        r, t = cells[:3], cells[3:]
        if any(
            r[i] and t[j] and r[i] + t[j] > 2
            for i in range(3)
            for j in range(3)
            if i != j
        ):
            continue
        total = sum(cells)
        best[0] = max(best[0], total)
        if max(r[1:] + t[1:]) <= 3:
            best[1] = max(best[1], total)
        if max(cells) <= 1:
            best[2] = max(best[2], total)
    _require(all(x <= y for x, y in zip(best, (3 * d, d + 6, 6))), f"matrix cap violation: {best}")
    return visited, (best[0], best[1], best[2])


def verify(d: int, old: int, target: int, *, verbose: bool = True) -> DegreeResult:
    D, C, M = [max(z for _, _, z in profile(d, n)) for n in (d, d - 1, 2)]
    _require(M <= 2 * d + 2, f"CH({d}, 2)={M} exceeds 2d+2")
    _require(d * (3 * D + C - 1) // 2 == old, f"prior bound mismatch for d={d}: expected {old}")
    if d % 2 == 0:
        for u, a, z in profile(d, d):
            if z > D - d // 2:
                _require((u, a) == (0, (d + 1, d + 1)), f"dense TB exception: {(d, u, a, z)}")
    tested, limits = check_matrix(d)

    # Directly minimize feasible vertex penalties, bypassing the linear
    # lower estimates for their sum used in the written proof.
    def vertex(s: int, star: bool) -> int:
        values: list[int] = []
        for deg in range(s + 1, D + 1):
            dense = d % 2 == 0 and deg > D - d // 2
            if star and dense and deg == D and s > 1:
                continue
            for r in range(1, deg - s + 1):
                if dense and deg - s - r > 2 * ((d + 1) ** 2 // 4):
                    continue
                values.append(3 * (D - deg) + r)
        _require(len(values) > 0, f"no feasible vertex penalty for d={d}, s={s}, star={star}")
        return min(values)

    loss = {(s, star): vertex(s, star) for s in range(2 * d + 3) for star in (True, False)}
    blocks: list[tuple[int, int]] = []
    for a in combinations_with_replacement(range(2 * d + 3), 3):
        s = sum(a)
        star = s > 2 * d + 2
        if star and max(a) > d:
            continue
        p = sum(loss[x, star] for x in a)
        _require(p >= EXPECTED_PENALTIES[d][int(star)], f"penalty violation: {(d, a, p)}")
        blocks.append((3 * s - p, limits[2 if star else int(s > 0)]))

    # Check every multiset of weights on triples. A two-point trace
    # with weights (2,2) is excluded by augmentation.
    for x in combinations_with_replacement((0, 2, 3, 4), 3):
        if x in [(0, 0, 0), (0, 0, 2), (0, 2, 2)]:
            continue
        extra = {(0, 0, 3): 3, (0, 0, 4): 2, (0, 2, 3): 1}.get(x, 0)
        surplus = x.count(3) if 0 not in x else 0
        if x == (2, 2, 4):
            surplus += 2
        _require(sum(x) + extra >= 6 + surplus, f"weight accounting violation: {x}")

    if verbose:
        print(
            f"k={d + 1} D={D} C={C} CH(d,2)<={M} matrices={tested} "
            f"caps={list(limits)} light_profiles={len(blocks)}"
        )
    rows: list[tuple[int, int, int, int, int, int]] = []
    increments: list[int] = []
    upper_by_h: list[int] = []
    for h in range(d + 1):
        increment = max(a + h * b for a, b in blocks)
        increments.append(increment)
        h_rows: list[tuple[int, int, int, int, int, int]] = []
        for l_cnt in range(d + 1 - h):
            units = h * (8 * D + 2 * C - 2) + l_cnt * (9 * D + increment)
            row = (d + 1, h, l_cnt, increment, units, units // 6)
            rows.append(row)
            h_rows.append(row)
        upper_by_h.append(max(r[-1] for r in h_rows))
    peak = max(row[-1] for row in rows)
    _require(peak == target, f"peak mismatch for d={d}: got {peak}, expected {target}")
    if verbose:
        print(f"PASS: {len(rows)} block counts, max floor={peak}, prior={old}")
    return DegreeResult(
        d=d,
        k=d + 1,
        prior=old,
        target=target,
        D=D,
        C=C,
        M=M,
        matrices=tested,
        caps=limits,
        light_profiles=len(blocks),
        increments=tuple(increments),
        upper_by_h=tuple(upper_by_h),
        rows=tuple(rows),
    )


def compute_enumeration_summary(*, verbose: bool = False) -> EnumerationSummary:
    by_d: dict[int, DegreeResult] = {}
    all_rows: list[tuple[int, int, int, int, int, int]] = []
    total_matrices = 0
    total_light = 0
    for d, prior, target in EXPECTED_TARGETS:
        res = verify(d, prior, target, verbose=verbose)
        by_d[d] = res
        all_rows.extend(res.rows)
        total_matrices += res.matrices
        total_light += res.light_profiles
    _require(
        len(all_rows) == EXPECTED_TOTAL_MATCHING_PROFILES,
        f"unexpected matching profile count: {len(all_rows)}",
    )
    _require(
        total_matrices == EXPECTED_TOTAL_MATRICES,
        f"unexpected matrix assignment count: {total_matrices}",
    )
    _require(
        total_light == EXPECTED_TOTAL_LIGHT_PROFILES,
        f"unexpected light profile count: {total_light}",
    )
    return EnumerationSummary(
        by_d=by_d,
        rows=tuple(all_rows),
        total_matrices=total_matrices,
        total_light_profiles=total_light,
    )


def parse_profiles_csv(path: pathlib.Path) -> list[tuple[int, int, int, int, int, int]]:
    text = _read_strict_utf8_lf(path)
    lines = _split_lf_lines(text, source=str(path))
    _require(len(lines) >= 2, f"{path}: missing header or data rows")
    _require(
        lines[0] == EXPECTED_PROFILES_HEADER,
        f"{path}: header mismatch: expected {EXPECTED_PROFILES_HEADER!r}, got {lines[0]!r}",
    )
    parsed_rows: list[tuple[int, int, int, int, int, int]] = []
    for line_no, line in enumerate(lines[1:], start=2):
        _require(len(line) > 0, f"{path}:{line_no}: empty row is forbidden")
        fields = line.split(",")
        _require(
            len(fields) == 6,
            f"{path}:{line_no}: expected 6 CSV fields, got {len(fields)}",
        )
        nums = tuple(
            _parse_canonical_uint(field, context=f"{path}:{line_no} col {col_idx}")
            for col_idx, field in enumerate(fields, start=1)
        )
        parsed_rows.append(
            (nums[0], nums[1], nums[2], nums[3], nums[4], nums[5])
        )
    return parsed_rows


def validate_profiles_csv(
    path: pathlib.Path,
    summary: EnumerationSummary | None = None,
) -> list[tuple[int, int, int, int, int, int]]:
    if summary is None:
        summary = compute_enumeration_summary(verbose=False)
    rows = parse_profiles_csv(path)
    _require(
        len(rows) == len(summary.rows),
        f"{path}: expected {len(summary.rows)} profile rows, got {len(rows)}",
    )
    _require(
        tuple(rows) == summary.rows,
        f"{path}: profile rows do not match exact enumeration",
    )
    return rows


def _extract_markdown_tables(lines: list[str], *, source: str) -> list[list[list[str]]]:
    tables: list[list[list[str]]] = []
    idx = 0
    while idx < len(lines):
        if lines[idx].startswith("|"):
            block: list[list[str]] = []
            while idx < len(lines) and lines[idx].startswith("|"):
                raw_line = lines[idx]
                _require(
                    raw_line.endswith("|"),
                    f"{source}:{idx + 1}: malformed markdown table row",
                )
                cells = [cell.strip() for cell in raw_line[1:-1].split("|")]
                block.append(cells)
                idx += 1
            _require(len(block) >= 3, f"{source}: incomplete markdown table")
            tables.append(block)
        else:
            idx += 1
    return tables


def _check_concrete_bound_mentions(
    text: str,
    expected_upper: dict[int, int],
    *,
    source: str,
    allowed_lower_7: int | None = None,
) -> None:
    for match in re.finditer(r"\bM\((\d+)\)\s*<=\s*(\d+)\b", text):
        k_val = _parse_canonical_uint(match.group(1), context=f"{source}: M(k)")
        bound = _parse_canonical_uint(match.group(2), context=f"{source}: M({k_val}) bound")
        _require(
            k_val in expected_upper and bound == expected_upper[k_val],
            f"{source}: contradictory upper bound claim {match.group(0)!r}",
        )
    for match in re.finditer(r"\b(\d+)\s*<=\s*M\((\d+)\)", text):
        low = _parse_canonical_uint(match.group(1), context=f"{source}: lower bound")
        k_val = _parse_canonical_uint(match.group(2), context=f"{source}: M(k) lower")
        _require(
            allowed_lower_7 is not None and k_val == 7 and low == allowed_lower_7,
            f"{source}: contradictory lower bound claim {match.group(0)!r}",
        )
    for match in re.finditer(r"\bf\(3,\s*(\d+)\)\s*<=\s*(\d+)\b", text):
        k_val = _parse_canonical_uint(match.group(1), context=f"{source}: f(3,k)")
        thresh = _parse_canonical_uint(match.group(2), context=f"{source}: f(3,{k_val}) bound")
        _require(
            k_val in expected_upper and thresh == expected_upper[k_val] + 1,
            f"{source}: contradictory forcing threshold claim {match.group(0)!r}",
        )


def validate_readme_file(path: pathlib.Path, summary: EnumerationSummary) -> None:
    text = _read_strict_utf8_lf(path)
    lines = _split_lf_lines(text, source=str(path))
    tables = _extract_markdown_tables(lines, source=str(path))
    _require(len(tables) == 1, f"{path}: expected exactly 1 markdown table, got {len(tables)}")
    table = tables[0]
    _require(
        table[0]
        == [
            "Petals `k`",
            "Prior Upper Bound on `M(k)` (Axante et al.)",
            "New Upper Bound on `M(k)`",
            "Improvement",
            "Forcing Threshold `f(3, k)`",
        ],
        f"{path}: unexpected bounds table header: {table[0]!r}",
    )
    data_rows = table[2:]
    _require(
        len(data_rows) == 3,
        f"{path}: expected exactly 3 bounds table rows, got {len(data_rows)}",
    )
    expected_upper: dict[int, int] = {}
    for row_cells, (d, prior, target) in zip(data_rows, EXPECTED_TARGETS):
        res = summary.by_d[d]
        k = res.k
        expected_upper[k] = res.target
        diff = prior - target
        pct = 100.0 * diff / prior
        expected_cells = [
            str(k),
            str(prior),
            f"**{target}**",
            f"-{diff} (-{pct:.1f}%)",
            f"**<= {target + 1}**",
        ]
        _require(
            row_cells == expected_cells,
            f"{path}: bounds table row mismatch for k={k}: expected {expected_cells!r}, "
            f"got {row_cells!r}",
        )

    _check_concrete_bound_mentions(text, expected_upper, source=str(path), allowed_lower_7=266)

    required_snippets = [
        "Prior upper bounds (`146`, `255`, `474`) are from Axante, Budala, Chitic, Dumitru, and Nacu",
        "**`266 <= M(7) <= 416`**",
        "**266-triple lower bound (record credit):** Constructed by **Doruk Cetin**",
        "10.5281/zenodo.25758084",
        "`lean/Cetin.lean`",
        "`lean/Seven.lean`",
        "262-triple secondary reference",
        "all 64 valid `(k, h, l)` matching profiles",
        "all 64 matching profiles",
        "Lean 4.36.0",
        "zero `sorry`, zero `native_decide`",
        f"all {summary.total_matrices:,} matrix assignments",
        f"all {summary.total_light_profiles} unordered light profiles",
        "900 maximal `(Delta <= d, nu <= d)` graphs",
        "12,000 cross-intersecting graph triples",
        "600 cross-heavy two-side-point trials",
        "1,350 heavy-light graph pairs",
        "62 full end-to-end `k`-sunflower-free families",
        "**0 counterexamples**",
        "g(s) in {3d, d + 6, 6}",
        "6|F| <= h(8D + 2c - 2) + 9lD + sum_j (3 s_j + q_j - p_j)",
    ]
    for snippet in required_snippets:
        _require(snippet in text, f"{path}: missing required claim or receipt: {snippet!r}")
    _require_expected_sha256(path, "README.md")


def validate_paper_file(path: pathlib.Path, summary: EnumerationSummary) -> None:
    text = _read_strict_utf8_lf(path)
    lines = _split_lf_lines(text, source=str(path))
    tables = _extract_markdown_tables(lines, source=str(path))
    _require(len(tables) == 4, f"{path}: expected exactly 4 markdown tables, got {len(tables)}")

    # Table 1: main bounds table
    t1 = tables[0]
    _require(len(t1[2:]) == 3, f"{path}: Table 1 must have 3 data rows")
    expected_upper: dict[int, int] = {}
    for row_cells, (d, prior, target) in zip(t1[2:], EXPECTED_TARGETS):
        res = summary.by_d[d]
        expected_upper[res.k] = res.target
        expected_cells = [str(res.k), str(prior), str(target), str(target + 1)]
        _require(
            row_cells == expected_cells,
            f"{path}: Table 1 mismatch for k={res.k}: expected {expected_cells!r}, got {row_cells!r}",
        )

    # Table 2: Chvatal-Hanson values (d, D, c, CH(d,2))
    t2 = tables[1]
    _require(t2[0] == ["d", "D", "c", "CH(d,2)"], f"{path}: Table 2 header mismatch: {t2[0]!r}")
    _require(len(t2[2:]) == 3, f"{path}: Table 2 must have 3 data rows")
    for row_cells, (d, _, _) in zip(t2[2:], EXPECTED_TARGETS):
        res = summary.by_d[d]
        expected_cells = [str(d), str(res.D), str(res.C), str(res.M)]
        _require(
            row_cells == expected_cells,
            f"{path}: Table 2 mismatch for d={d}: expected {expected_cells!r}, got {row_cells!r}",
        )

    # Table 3: light block penalty bounds
    t3 = tables[2]
    _require(
        t3[0] == ["d", "s <= 2d+2", "s > 2d+2"],
        f"{path}: Table 3 header mismatch: {t3[0]!r}",
    )
    _require(len(t3[2:]) == 3, f"{path}: Table 3 must have 3 data rows")
    for row_cells, (d, _, _) in zip(t3[2:], EXPECTED_TARGETS):
        pen_lo, pen_hi = EXPECTED_PENALTIES[d]
        expected_cells = [str(d), str(pen_lo), str(pen_hi)]
        _require(
            row_cells == expected_cells,
            f"{path}: Table 3 mismatch for d={d}: expected {expected_cells!r}, got {row_cells!r}",
        )

    # Table 4: A(h) and upper bounds by h = 0..d
    t4 = tables[3]
    _require(
        t4[0] == ["d", "A(h) in order from h=0 to d", "Upper bounds in the same order"],
        f"{path}: Table 4 header mismatch: {t4[0]!r}",
    )
    _require(len(t4[2:]) == 3, f"{path}: Table 4 must have 3 data rows")
    for row_cells, (d, _, _) in zip(t4[2:], EXPECTED_TARGETS):
        res = summary.by_d[d]
        expected_cells = [
            str(d),
            ", ".join(str(v) for v in res.increments),
            ", ".join(str(v) for v in res.upper_by_h),
        ]
        _require(
            row_cells == expected_cells,
            f"{path}: Table 4 mismatch for d={d}: expected {expected_cells!r}, got {row_cells!r}",
        )

    _check_concrete_bound_mentions(text, expected_upper, source=str(path), allowed_lower_7=None)

    required_snippets = [
        "f(3,k) = M(k)+1",
        "CH(d,m) = dm + floor(d/2) floor(m/ceil(d/2))",
        "Thus M(5) <= 134, M(6) <= 237 and M(7) <= 416.",
        "g(s) = 3d       if s = 0",
        "d+6      if 1 <= s <= 2d+2",
        "6        if s > 2d+2.",
        "z_x + s_x + r_x >= 8 for d=4, or >= 18 for d=6, whenever z_x < d/2.",
        "7p_x + 6s_x >= 49",
        "7p_x + 3s_x >= 70",
        "6|F| <= h(8D+2c-2) + 9lD + sum over light j of (3s_j + q_j - p_j).",
        "6*n + 2*h + losses L <= W + 2*R + charges L",
        f"all {summary.total_matrices:,} matrix entries",
        f"all {len(summary.rows)} matching profiles",
    ]
    for snippet in required_snippets:
        _require(snippet in text, f"{path}: missing required mathematical statement: {snippet!r}")
    _require_expected_sha256(path, "paper/proof.md")


def _strip_lean_comments(text: str, *, source: str) -> str:
    out: list[str] = []
    i = 0
    n = len(text)
    depth = 0
    while i < n:
        if depth > 0:
            if text[i : i + 2] == "/-":
                depth += 1
                i += 2
            elif text[i : i + 2] == "-/":
                depth -= 1
                i += 2
            else:
                if text[i] == "\n":
                    out.append("\n")
                i += 1
        else:
            if text[i : i + 2] == "/-":
                depth = 1
                i += 2
            elif text[i : i + 2] == "--":
                while i < n and text[i] != "\n":
                    i += 1
            else:
                out.append(text[i])
                i += 1
    _require(depth == 0, f"{source}: unterminated Lean block comment")
    return "".join(out)


def _check_lean_no_cheats(code: str, *, source: str) -> None:
    for forbidden in ("sorry", "admit", "native_decide", "axiom"):
        _require(
            re.search(rf"\b{forbidden}\b", code) is None,
            f"{source}: forbidden Lean token {forbidden!r} found in code",
        )


def validate_upper_lean(path: pathlib.Path, summary: EnumerationSummary) -> None:
    text = _read_strict_utf8_lf(path)
    code = _strip_lean_comments(text, source=str(path))
    _check_lean_no_cheats(code, source=str(path))

    r4, r5, r6 = summary.by_d[4], summary.by_d[5], summary.by_d[6]
    required_fragments = [
        "namespace TripleBounds",
        "def fee (d s : Nat) := if s = 0 then 3*d else if 2*d+2 < s then 6 else d+6",
        "if d = 4 then (if s ≤ 10 then 13 else 18)",
        "else if d = 6 then (if s ≤ 14 then 24 else 30)",
        "else 3",
        "8*h*D + 9*l*D + 2*h*c + l*limit d h < 6*(B+1) + 2*h",
        f"theorem five : table 4 {r4.D} {r4.C} {r4.target} = true := by decide +kernel",
        f"theorem six : table 5 {r5.D} {r5.C} {r5.target} = true := by decide +kernel",
        f"theorem seven : table 6 {r6.D} {r6.C} {r6.target} = true := by decide +kernel",
        "theorem matrix ",
        "theorem local4 ",
        "theorem star4 ",
        "theorem local6 ",
        "theorem star6 ",
        "theorem block4 ",
        "theorem block6 ",
        "theorem total ",
        "theorem conclude ",
        "#print axioms conclude",
        "#print axioms matrix",
        "#print axioms five",
        "#print axioms six",
        "#print axioms seven",
        "end TripleBounds",
    ]
    for frag in required_fragments:
        _require(frag in code, f"{path}: missing required Lean certificate fragment: {frag!r}")

    table_thms = re.findall(r"(?m)^\s*theorem\s+(five|six|seven)\b", code)
    _require(
        table_thms == ["five", "six", "seven"],
        f"{path}: unexpected table theorem declarations: {table_thms!r}",
    )
    _require_expected_sha256(path, "lean/Upper.lean")


def _parse_lean_nested_uint_list(
    body: str,
    *,
    source: str,
    expected_inner_len: int | None,
    max_vertex_exclusive: int,
) -> list[list[int]]:
    pos = 0
    n = len(body)

    def skip_ws() -> None:
        nonlocal pos
        while pos < n and body[pos] in " \t\n":
            pos += 1

    skip_ws()
    _require(pos < n and body[pos] == "[", f"{source}: expected '[' to start list")
    pos += 1
    outer: list[list[int]] = []
    skip_ws()
    if pos < n and body[pos] == "]":
        pos += 1
        skip_ws()
        _require(pos == n, f"{source}: trailing characters after closing ']'")
        return outer

    while True:
        skip_ws()
        _require(pos < n and body[pos] == "[", f"{source}: expected '[' for inner list")
        pos += 1
        inner: list[int] = []
        skip_ws()
        if pos < n and body[pos] == "]":
            pos += 1
        else:
            while True:
                skip_ws()
                start = pos
                while pos < n and body[pos] not in ",] \t\n":
                    pos += 1
                token = body[start:pos]
                val = _parse_canonical_uint(token, context=f"{source} element")
                _require(
                    val < max_vertex_exclusive,
                    f"{source}: vertex {val} out of range [0, {max_vertex_exclusive})",
                )
                inner.append(val)
                skip_ws()
                _require(pos < n, f"{source}: unterminated inner list")
                if body[pos] == ",":
                    pos += 1
                    continue
                if body[pos] == "]":
                    pos += 1
                    break
                raise ValueError(f"{source}: unexpected char {body[pos]!r} inside inner list")
        if expected_inner_len is not None:
            _require(
                len(inner) == expected_inner_len,
                f"{source}: expected inner list of length {expected_inner_len}, got {len(inner)}",
            )
        for i in range(len(inner) - 1):
            _require(
                inner[i] < inner[i + 1],
                f"{source}: inner list is not strictly increasing: {inner!r}",
            )
        outer.append(inner)
        skip_ws()
        _require(pos < n, f"{source}: unterminated outer list")
        if body[pos] == ",":
            pos += 1
            continue
        if body[pos] == "]":
            pos += 1
            break
        raise ValueError(f"{source}: unexpected char {body[pos]!r} inside outer list")

    skip_ws()
    _require(pos == n, f"{source}: trailing characters after closing ']'")
    return outer


def _extract_single_lean_family_def(code: str, def_name: str, *, source: str) -> str:
    pattern = re.compile(rf"(?m)^def\s+{re.escape(def_name)}\s*:\s*Family\s*:=\s*")
    matches = list(pattern.finditer(code))
    _require(
        len(matches) == 1,
        f"{source}: expected exactly 1 `def {def_name} : Family :=`, found {len(matches)}",
    )
    start = matches[0].end()
    _require(start < len(code) and code[start] == "[", f"{source}: `{def_name}` must start with '['")
    depth = 0
    end = -1
    for idx in range(start, len(code)):
        ch = code[idx]
        if ch == "[":
            depth += 1
        elif ch == "]":
            depth -= 1
            if depth == 0:
                end = idx + 1
                break
    _require(end != -1, f"{source}: unterminated list literal for `def {def_name}`")
    return code[start:end]


def parse_and_validate_lean_witness(
    path: pathlib.Path,
    *,
    namespace: str,
    expected_triples: int,
    expected_points: int,
) -> list[tuple[int, int, int]]:
    text = _read_strict_utf8_lf(path)
    code = _strip_lean_comments(text, source=str(path))
    _check_lean_no_cheats(code, source=str(path))

    required_fragments = [
        f"namespace {namespace}",
        f"def points := List.range {expected_points}",
        f"theorem size : F.length = {expected_triples} := by decide +kernel",
        "theorem distinct : F.Nodup := by decide +kernel",
        "theorem uniform : ∀ e ∈ F, e.length = 3 ∧ e.Pairwise (· < ·) ∧ ∀ x ∈ e, x ∈ points := by",
        "theorem pairs : (points.all fun x => codegOK (link x) x) = true := by",
        "theorem singles : (points.all fun x =>",
        "theorem empty : fits F ",
        "theorem no_seven (L : Family) (C : Nat → Prop) (sub : L ⊆ F)",
        f"theorem witness : ∃ A : Family, A.length = {expected_triples} ∧ A.Nodup ∧",
        "#print axioms witness",
        f"end {namespace}",
    ]
    for frag in required_fragments:
        _require(frag in code, f"{path}: missing required Lean witness fragment: {frag!r}")

    f_body = _extract_single_lean_family_def(code, "F", source=str(path))
    raw_triples = _parse_lean_nested_uint_list(
        f_body,
        source=f"{path}:F",
        expected_inner_len=3,
        max_vertex_exclusive=expected_points,
    )
    triples = [(t[0], t[1], t[2]) for t in raw_triples]
    _require(
        len(triples) == expected_triples,
        f"{path}: expected {expected_triples} triples in F, got {len(triples)}",
    )
    _require(
        len(set(triples)) == len(triples),
        f"{path}: duplicate triple detected in F",
    )

    supports_body = _extract_single_lean_family_def(code, "supports", source=str(path))
    supports = _parse_lean_nested_uint_list(
        supports_body,
        source=f"{path}:supports",
        expected_inner_len=None,
        max_vertex_exclusive=expected_points,
    )
    _require(
        len(supports) == expected_points,
        f"{path}: expected {expected_points} entries in supports, got {len(supports)}",
    )

    # Independent combinatorial check: F must have codegree <= 6 (no core-2 7-sunflower)
    # and every support list supports[x] must omit x.
    for x, supp in enumerate(supports):
        _require(x not in supp, f"{path}: supports[{x}] illegally contains vertex {x}")

    pair_counts: dict[tuple[int, int], int] = {}
    for a, b, c in triples:
        for u, v in ((a, b), (a, c), (b, c)):
            pair_counts[(u, v)] = pair_counts.get((u, v), 0) + 1
            _require(
                pair_counts[(u, v)] <= 6,
                f"{path}: NOT 7-sunflower-free: core2 pair ({u}, {v}) appears in >= 7 triples",
            )

    sha_key = f"lean/{namespace}.lean"
    if sha_key in EXPECTED_STATIC_SHA256:
        _require_expected_sha256(path, sha_key)
    return triples


@dataclasses.dataclass(frozen=True)
class RepoArtifactPaths:
    repo_root: pathlib.Path
    profiles: pathlib.Path
    zenodo: pathlib.Path
    readme: pathlib.Path
    paper: pathlib.Path
    upper_lean: pathlib.Path
    cetin_lean: pathlib.Path
    seven_lean: pathlib.Path


def resolve_repo_paths(
    *,
    repo_root: pathlib.Path | None = None,
    profiles: pathlib.Path | None = None,
    zenodo: pathlib.Path | None = None,
    readme: pathlib.Path | None = None,
    paper: pathlib.Path | None = None,
    upper_lean: pathlib.Path | None = None,
    cetin_lean: pathlib.Path | None = None,
    seven_lean: pathlib.Path | None = None,
) -> RepoArtifactPaths:
    root = repo_root if repo_root is not None else REPO_ROOT
    return RepoArtifactPaths(
        repo_root=root,
        profiles=profiles if profiles is not None else root / "data" / "profiles.csv",
        zenodo=zenodo if zenodo is not None else root / ".zenodo.json",
        readme=readme if readme is not None else root / "README.md",
        paper=paper if paper is not None else root / "paper" / "proof.md",
        upper_lean=upper_lean if upper_lean is not None else root / "lean" / "Upper.lean",
        cetin_lean=cetin_lean if cetin_lean is not None else root / "lean" / "Cetin.lean",
        seven_lean=seven_lean if seven_lean is not None else root / "lean" / "Seven.lean",
    )


def apply_positional_paths(
    positional: list[str],
    overrides: dict[str, pathlib.Path | None],
    *,
    allow_output_png: bool = False,
) -> dict[str, pathlib.Path | None]:
    updated = dict(overrides)
    for raw_arg in positional:
        p = pathlib.Path(raw_arg)
        if p.exists() and p.is_dir():
            _require(updated.get("repo_root") is None, f"Duplicate repo_root argument: {raw_arg}")
            updated["repo_root"] = p
            continue
        names = [p.name.lower()]
        try:
            resolved_name = p.resolve().name.lower()
            if resolved_name not in names:
                names.append(resolved_name)
        except OSError:
            pass

        matched_key: str | None = None
        for name in names:
            if allow_output_png and name.endswith(".png"):
                matched_key = "output"
                break
            if name.endswith(".csv"):
                matched_key = "profiles"
                break
            if name.endswith(".json"):
                matched_key = "zenodo"
                break
            if name == "readme.md" or (name.endswith(".md") and "readme" in name):
                matched_key = "readme"
                break
            if name == "proof.md" or (name.endswith(".md") and ("proof" in name or "paper" in name)):
                matched_key = "paper"
                break
            if name == "upper.lean" or (name.endswith(".lean") and "upper" in name):
                matched_key = "upper_lean"
                break
            if name == "cetin.lean" or (name.endswith(".lean") and "cetin" in name):
                matched_key = "cetin_lean"
                break
            if name == "seven.lean" or (name.endswith(".lean") and "seven" in name):
                matched_key = "seven_lean"
                break

        if matched_key is None:
            if updated.get("profiles") is None:
                matched_key = "profiles"
            elif allow_output_png and updated.get("output") is None:
                matched_key = "output"
            else:
                raise ValueError(f"Unrecognized positional path argument: {raw_arg!r}")

        _require(
            updated.get(matched_key) is None,
            f"Duplicate path argument for {matched_key}: {raw_arg!r}",
        )
        updated[matched_key] = p
    return updated


def validate_repo_artifacts(
    paths: RepoArtifactPaths,
    *,
    verbose: bool = False,
) -> tuple[EnumerationSummary, list[tuple[int, int, int, int, int, int]]]:
    summary = compute_enumeration_summary(verbose=verbose)
    rows = validate_profiles_csv(paths.profiles, summary)
    validate_zenodo_file(paths.zenodo)
    validate_readme_file(paths.readme, summary)
    validate_paper_file(paths.paper, summary)
    validate_upper_lean(paths.upper_lean, summary)
    parse_and_validate_lean_witness(
        paths.cetin_lean,
        namespace="Cetin",
        expected_triples=266,
        expected_points=44,
    )
    parse_and_validate_lean_witness(
        paths.seven_lean,
        namespace="Seven",
        expected_triples=262,
        expected_points=32,
    )
    return summary, rows


def _expect_failure(label: str, fn: typing.Callable[[], typing.Any]) -> None:
    try:
        fn()
    except ValueError:
        return
    raise ValueError(f"Negative control unexpectedly PASSED: {label}")


def run_selftest(base_paths: RepoArtifactPaths) -> None:
    # 1. Pre-validate all shipped baselines first.
    summary, _ = validate_repo_artifacts(base_paths, verbose=False)
    baseline_zenodo = validate_zenodo_file(base_paths.zenodo)
    baseline_profiles_text = _read_strict_utf8_lf(base_paths.profiles)
    baseline_readme_text = _read_strict_utf8_lf(base_paths.readme)
    baseline_paper_text = _read_strict_utf8_lf(base_paths.paper)
    baseline_upper_text = _read_strict_utf8_lf(base_paths.upper_lean)
    baseline_cetin_text = _read_strict_utf8_lf(base_paths.cetin_lean)

    checks = 0
    with tempfile.TemporaryDirectory(prefix="verify_upper_selftest_") as tmpdir:
        tmp = pathlib.Path(tmpdir)

        # 2. Strict UTF-8 LF-only decoding negative controls.
        raw_probes: list[tuple[str, bytes]] = [
            ("utf8_bom", b"\xef\xbb\xbf" + baseline_profiles_text.encode("utf-8")),
            ("raw_nul", baseline_profiles_text.encode("utf-8") + b"\x00"),
            ("crlf", baseline_profiles_text.replace("\n", "\r\n").encode("utf-8")),
            ("cr_only", b"a\rb\n"),
            ("vt_0b", b"a\x0bb\n"),
            ("ff_0c", b"a\x0cb\n"),
            ("fs_1c", b"a\x1cb\n"),
            ("gs_1d", b"a\x1db\n"),
            ("rs_1e", b"a\x1eb\n"),
            ("nel_85", "a\x85b\n".encode("utf-8")),
            ("ls_2028", "a\u2028b\n".encode("utf-8")),
            ("ps_2029", "a\u2029b\n".encode("utf-8")),
            ("invalid_utf8", b"\xff\xfe\n"),
            ("utf8_surrogate_bytes", b"\xed\xa0\x80\n"),
            ("missing_trailing_lf", baseline_profiles_text[:-1].encode("utf-8")),
        ]
        for label, payload in raw_probes:
            p = tmp / f"raw_{label}.txt"
            p.write_bytes(payload)
            _expect_failure(f"raw_utf8:{label}", lambda path=p: _read_strict_utf8_lf(path))
            checks += 1

        # 3. Strict JSON parser and serializer negative controls.
        json_probes: list[tuple[str, str]] = [
            ("nan", '{"a": NaN}\n'),
            ("inf", '{"a": Infinity}\n'),
            ("neg_inf", '{"a": -Infinity}\n'),
            ("float_overflow", '{"a": 1e400}\n'),
            ("float_neg_overflow", '{"a": -1e400}\n'),
            ("float_underflow", '{"a": 1e-400}\n'),
            ("float_neg_underflow", '{"a": -1e-400}\n'),
            ("neg_zero_float", '{"a": -0.0}\n'),
            ("neg_zero_exp", '{"a": -0e0}\n'),
            ("neg_zero_int", '{"a": -0}\n'),
            ("dup_key", '{"a": 1, "a": 2}\n'),
            ("dup_decoded_key", '{"title": "x", "titl\\u0065": "y"}\n'),
            ("unpaired_high_surrogate", '{"a": "\\ud800"}\n'),
            ("unpaired_low_surrogate", '{"a": "\\udfff"}\n'),
            ("decoded_nul", '{"a": "\\u0000"}\n'),
        ]
        for label, payload in json_probes:
            _expect_failure(f"json:{label}", lambda s=payload: _loads_strict_json(s, source=label))
            checks += 1

        _expect_failure("dump_nan", lambda: _dump_strict_json({"a": float("nan")}))
        _expect_failure("dump_inf", lambda: _dump_strict_json({"a": float("inf")}))
        _expect_failure("dump_neg_zero", lambda: _dump_strict_json({"a": -0.0}))
        checks += 3

        # 4. Closed-schema .zenodo.json negative controls using copy.deepcopy.
        zenodo_mutations: list[tuple[str, typing.Callable[[dict[str, typing.Any]], None]]] = [
            ("extra_version_key", lambda d: d.__setitem__("version", "1.0.1")),
            ("extra_unknown_key", lambda d: d.__setitem__("extra", "bad")),
            ("missing_license", lambda d: d.pop("license")),
            ("wrong_title", lambda d: d.__setitem__("title", "Tampered Title")),
            ("wrong_upload_type", lambda d: d.__setitem__("upload_type", "software")),
            ("wrong_description", lambda d: d.__setitem__("description", "M(7) <= 415")),
            ("wrong_license", lambda d: d.__setitem__("license", "Apache-2.0")),
            ("extra_keyword", lambda d: d["keywords"].append("extra")),
            ("reordered_keywords", lambda d: d["keywords"].reverse()),
            ("extra_creator", lambda d: d["creators"].append(copy.deepcopy(d["creators"][0]))),
            ("missing_orcid", lambda d: d["creators"][0].pop("orcid")),
            ("bad_orcid_checksum", lambda d: d["creators"][0].__setitem__("orcid", "0009-0002-3379-4541")),
            ("wrong_valid_orcid", lambda d: d["creators"][0].__setitem__("orcid", "0000-0002-1825-0097")),
            ("wrong_creator_name", lambda d: d["creators"][0].__setitem__("name", "Doe, Jane")),
            ("wrong_affiliation", lambda d: d["creators"][0].__setitem__("affiliation", "Other")),
            ("extra_creator_key", lambda d: d["creators"][0].__setitem__("role", "author")),
        ]
        for label, mutator in zenodo_mutations:
            mutated = copy.deepcopy(baseline_zenodo)
            mutator(mutated)
            zpath = tmp / f"zenodo_{label}.json"
            zpath.write_bytes((_dump_strict_json(mutated) + "\n").encode("utf-8"))
            _expect_failure(f"zenodo:{label}", lambda path=zpath: validate_zenodo_file(path))
            checks += 1

        # 5. Profiles CSV negative controls.
        csv_mutations = [
            ("wrong_bound", baseline_profiles_text.replace("7,3,3,54,2496,416", "7,3,3,54,2496,415")),
            ("leading_zero", baseline_profiles_text.replace("5,0,0,18,0,0", "05,0,0,18,0,0")),
            ("plus_sign", baseline_profiles_text.replace("5,0,0,18,0,0", "+5,0,0,18,0,0")),
            ("neg_zero", baseline_profiles_text.replace("5,0,0,18,0,0", "5,-0,0,18,0,0")),
            ("quoted_int", baseline_profiles_text.replace("5,0,0,18,0,0", '"5",0,0,18,0,0')),
            ("surplus_row", baseline_profiles_text + "7,6,0,90,2400,400\n"),
            ("wrong_header", "a,b,c,d,e,f\n" + baseline_profiles_text.split("\n", 1)[1]),
        ]
        for label, content in csv_mutations:
            cpath = tmp / f"profiles_{label}.csv"
            cpath.write_bytes(content.encode("utf-8"))
            _expect_failure(
                f"profiles:{label}",
                lambda path=cpath: validate_profiles_csv(path, summary),
            )
            checks += 1

        # 6. README.md and paper/proof.md negative controls.
        readme_mutations = [
            ("table_bound", baseline_readme_text.replace("**134**", "**133**")),
            ("lower_bound", baseline_readme_text.replace("266 <= M(7) <= 416", "267 <= M(7) <= 416")),
            ("surplus_row", baseline_readme_text.replace("| 7 | 474 | **416** | -58 (-12.2%) | **<= 417** |", "| 7 | 474 | **416** | -58 (-12.2%) | **<= 417** |\n| 8 | 999 | **888** | -111 (-11.1%) | **<= 889** |")),
            ("contradictory_claim", baseline_readme_text + "\nNote: M(7) <= 415.\n"),
        ]
        for label, content in readme_mutations:
            rpath = tmp / f"README_{label}.md"
            rpath.write_bytes(content.encode("utf-8"))
            _expect_failure(
                f"readme:{label}",
                lambda path=rpath: validate_readme_file(path, summary),
            )
            checks += 1

        paper_mutations = [
            ("table1_bound", baseline_paper_text.replace("| 7 | 474 | 416 | 417 |", "| 7 | 474 | 415 | 416 |")),
            ("table2_D", baseline_paper_text.replace("| 6 | 42 | 33 | 12 |", "| 6 | 41 | 33 | 12 |")),
            ("table3_penalty", baseline_paper_text.replace("| 6 | 24 | 30 |", "| 6 | 23 | 30 |")),
            ("table4_upper", baseline_paper_text.replace("402, 406, 413, 416, 414, 409, 400", "402, 406, 413, 415, 414, 409, 400")),
            ("contradictory_prose", baseline_paper_text + "\nRemark: M(5) <= 133.\n"),
        ]
        for label, content in paper_mutations:
            ppath = tmp / f"proof_{label}.md"
            ppath.write_bytes(content.encode("utf-8"))
            _expect_failure(
                f"paper:{label}",
                lambda path=ppath: validate_paper_file(path, summary),
            )
            checks += 1

        # 7. Lean certificate and witness negative controls.
        upper_mutations = [
            ("sorry", baseline_upper_text.replace("decide +kernel", "sorry", 1)),
            ("native_decide", baseline_upper_text.replace("decide +kernel", "native_decide", 1)),
            ("custom_axiom", baseline_upper_text + "\naxiom cheat : False\n"),
            ("tampered_bound", baseline_upper_text.replace("table 4 20 14 134", "table 4 20 14 133")),
        ]
        for label, content in upper_mutations:
            upath = tmp / f"Upper_{label}.lean"
            upath.write_bytes(content.encode("utf-8"))
            _expect_failure(
                f"upper_lean:{label}",
                lambda path=upath: validate_upper_lean(path, summary),
            )
            checks += 1

        cetin_mutations = [
            ("sorry", baseline_cetin_text.replace("decide +kernel", "sorry", 1)),
            ("leading_zero", baseline_cetin_text.replace("[0, 1, 2]", "[0, 01, 2]", 1)),
            ("duplicate_triple", baseline_cetin_text.replace("[0, 1, 3]", "[0, 1, 2]", 1)),
            ("duplicate_def_F", baseline_cetin_text + "\ndef F : Family := []\n"),
        ]
        for label, content in cetin_mutations:
            cpath = tmp / f"Cetin_{label}.lean"
            cpath.write_bytes(content.encode("utf-8"))
            _expect_failure(
                f"cetin_lean:{label}",
                lambda path=cpath: parse_and_validate_lean_witness(
                    path,
                    namespace="Cetin",
                    expected_triples=266,
                    expected_points=44,
                ),
            )
            checks += 1

        # 8. Subprocess CLI tests with flag propagation (-B, -O/-OO), symlinks, and case aliases.
        script_path = pathlib.Path(__file__).resolve()
        good_link = tmp / "valid_profiles_link.csv"
        good_link.symlink_to(base_paths.profiles)
        res_good = subprocess.run(
            _python_subprocess_cmd(script_path, str(good_link)),
            capture_output=True,
            text=True,
            check=False,
        )
        _require(
            res_good.returncode == 0,
            f"CLI symlink positive control failed: {res_good.stderr}",
        )
        checks += 1

        bad_csv = tmp / "PROFILES.CSV"
        bad_csv.write_bytes(
            baseline_profiles_text.replace("7,3,3,54,2496,416", "7,3,3,54,2496,415").encode("utf-8")
        )
        bad_link = tmp / "bad_profiles_alias"
        bad_link.symlink_to(bad_csv)
        for cli_args in ([str(bad_csv)], [str(bad_link)], ["--profiles", str(bad_link)]):
            res_bad = subprocess.run(
                _python_subprocess_cmd(script_path, *cli_args),
                capture_output=True,
                text=True,
                check=False,
            )
            _require(
                res_bad.returncode != 0,
                f"CLI negative control unexpectedly passed for args {cli_args!r}",
            )
            checks += 1

        # Temp directory copy with tampered .zenodo.json passed positionally.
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
            shutil.copy2(base_paths.repo_root / rel, dst)
        bad_zenodo = copy.deepcopy(baseline_zenodo)
        bad_zenodo["creators"][0]["orcid"] = "0009-0002-3379-4549"
        (repo_copy / ".zenodo.json").write_bytes(
            (_dump_strict_json(bad_zenodo) + "\n").encode("utf-8")
        )
        res_repo_bad = subprocess.run(
            _python_subprocess_cmd(script_path, str(repo_copy)),
            capture_output=True,
            text=True,
            check=False,
        )
        _require(
            res_repo_bad.returncode != 0,
            "CLI directory negative control with bad ORCID unexpectedly passed",
        )
        checks += 1

    print(
        f"SELFTEST PASS: shipped baselines verified + {checks} hostile negative controls "
        f"rejected (optimize={sys.flags.optimize}, dont_write_bytecode={sys.flags.dont_write_bytecode})"
    )


def build_arg_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        description="Exact integer enumeration and strict artifact verification for Erdos #20 bounds."
    )
    parser.add_argument(
        "paths",
        nargs="*",
        help="Optional repo directory or individual artifact paths (CSV, JSON, MD, Lean).",
    )
    parser.add_argument("--repo-root", type=pathlib.Path, default=None)
    parser.add_argument("--profiles", type=pathlib.Path, default=None)
    parser.add_argument("--zenodo", type=pathlib.Path, default=None)
    parser.add_argument("--readme", type=pathlib.Path, default=None)
    parser.add_argument("--paper", type=pathlib.Path, default=None)
    parser.add_argument("--upper-lean", type=pathlib.Path, default=None)
    parser.add_argument("--cetin-lean", type=pathlib.Path, default=None)
    parser.add_argument("--seven-lean", type=pathlib.Path, default=None)
    parser.add_argument(
        "--selftest",
        action="store_true",
        help="Pre-validate shipped baselines and run hostile negative controls.",
    )
    return parser


def main(argv: list[str] | None = None) -> int:
    parser = build_arg_parser()
    args = parser.parse_args(argv)
    overrides: dict[str, pathlib.Path | None] = {
        "repo_root": args.repo_root,
        "profiles": args.profiles,
        "zenodo": args.zenodo,
        "readme": args.readme,
        "paper": args.paper,
        "upper_lean": args.upper_lean,
        "cetin_lean": args.cetin_lean,
        "seven_lean": args.seven_lean,
    }
    overrides = apply_positional_paths(args.paths, overrides, allow_output_png=False)
    paths = resolve_repo_paths(
        repo_root=overrides["repo_root"],
        profiles=overrides["profiles"],
        zenodo=overrides["zenodo"],
        readme=overrides["readme"],
        paper=overrides["paper"],
        upper_lean=overrides["upper_lean"],
        cetin_lean=overrides["cetin_lean"],
        seven_lean=overrides["seven_lean"],
    )

    if args.selftest:
        run_selftest(paths)
        return 0

    summary, _ = validate_repo_artifacts(paths, verbose=True)
    print(f"PASS: all {len(summary.rows)} matching profiles")
    print(
        "PASS: verified exact match with profiles.csv, .zenodo.json, "
        "README.md, paper/proof.md, and Lean certificates"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
