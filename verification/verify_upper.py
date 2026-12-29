"""Independent exact checks for the reductions of paper/proof.md.
No external packages required. Use Python 3.10 or newer.
All assertions below use explicit exceptions."""
from itertools import combinations_with_replacement, product
import csv
import pathlib


def require(condition, value):
    if not condition:
        raise ValueError(value)


# Enumerate possible orders of the nontrivial components of G-X.
# Charge all edges incident to X against the degree budget of X.
def shapes(d, budget, least=2):
    yield ()
    for m in range(least, 2 * budget + 2):
        for tail in shapes(d, budget - m // 2, m):
            yield (m,) + tail


def profile(d, nu):
    for u in range(nu + 1):
        for a in shapes(d, nu - u):
            yield u, a, u * d + sum(min(m * (m - 1) // 2, m * d // 2) for m in a)


def check_matrix(d):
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
    require(all(x <= y for x, y in zip(best, (3 * d, d + 6, 6))), best)
    return visited, best


def verify(d, old, target):
    D, C, M = [max(z for _, _, z in profile(d, n)) for n in (d, d - 1, 2)]
    require(M <= 2 * d + 2, (d, M))
    require(d * (3 * D + C - 1) // 2 == old, (d, old))
    if d % 2 == 0:
        for u, a, z in profile(d, d):
            if z > D - d // 2:
                require((u, a) == (0, (d + 1, d + 1)), (d, u, a, z))
    tested, limits = check_matrix(d)

    # Directly minimize feasible vertex penalties, bypassing the linear
    # lower estimates for their sum used in the written proof.
    def vertex(s, star):
        values = []
        for deg in range(s + 1, D + 1):
            dense = d % 2 == 0 and deg > D - d // 2
            if star and dense and deg == D and s > 1:
                continue
            for r in range(1, deg - s + 1):
                if dense and deg - s - r > 2 * ((d + 1) ** 2 // 4):
                    continue
                values.append(3 * (D - deg) + r)
        return min(values)

    loss = {(s, star): vertex(s, star) for s in range(2 * d + 3) for star in (True, False)}
    blocks = []
    for a in combinations_with_replacement(range(2 * d + 3), 3):
        s = sum(a)
        star = s > 2 * d + 2
        if star and max(a) > d:
            continue
        p = sum(loss[x, star] for x in a)
        require(p >= ({4: (13, 18), 5: (3, 3), 6: (24, 30)}[d][star]), (d, a, p))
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
        require(sum(x) + extra >= 6 + surplus, x)

    print(
        f"k={d+1} D={D} C={C} CH(d,2)<={M} matrices={tested} "
        f"caps={limits} light_profiles={len(blocks)}"
    )
    rows = []
    for h in range(d + 1):
        increment = max(a + h * b for a, b in blocks)
        for l in range(d + 1 - h):
            units = h * (8 * D + 2 * C - 2) + l * (9 * D + increment)
            rows.append((d + 1, h, l, increment, units, units // 6))
    peak = max(row[-1] for row in rows)
    require(peak == target, (d, peak, target))
    print(f"PASS: {len(rows)} block counts, max floor={peak}, prior={old}")
    return rows


if __name__ == "__main__":
    data = []
    for args in [(4, 146, 134), (5, 255, 237), (6, 474, 416)]:
        data.extend(verify(*args))
    print(f"PASS: all {len(data)} matching profiles")
    path = pathlib.Path(__file__).resolve().parent.parent / "data" / "profiles.csv"
    with path.open() as fp:
        rows = csv.reader(fp)
        next(rows)
        require([tuple(map(int, r)) for r in rows] == data, "profile file mismatch")
    print(f"PASS: verified exact match with {path.relative_to(path.parent.parent)}")
