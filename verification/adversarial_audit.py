#!/usr/bin/env python3
"""
Clean-room adversarial audit and counterexample fuzzer for the
Erdos #20 3-uniform sunflower upper bounds in paper/proof.md.

Tests:
  0. Strict verification of repository metadata, CSV, prose, and Lean certificates
  1. Chvatal-Hanson and Tutte-Berge structure enumeration + 900 random graphs
  2. Light-block star lemma across 12,000 cross-intersecting graph triples
  3. Two-side-point exclusion across 600 cross-heavy trials and heavy-light
     matrix bound g(s) across 1,350 heavy-light graph pairs
  4. Exhaustive dense-link cut and penalty checks for d in {4, 6}
  5. End-to-end proof inequality audit on 62 concrete and generated
     k-sunflower-free families (lean/Cetin.lean, lean/Seven.lean, and 60
     random + heavy-planted families for k in {5, 6, 7})
  6. Clean-room recomputation of all 64 matching profiles against data/profiles.csv
"""
from __future__ import annotations

import argparse
import copy
import math
import pathlib
import random
import shutil
import subprocess
import sys
import tempfile
from collections import Counter, defaultdict
from itertools import combinations, product

sys.dont_write_bytecode = True

_VERIFICATION_DIR = pathlib.Path(__file__).resolve().parent
if str(_VERIFICATION_DIR) not in sys.path:
    sys.path.insert(0, str(_VERIFICATION_DIR))

import verify_upper as _vu  # noqa: E402

REPO_ROOT = _vu.REPO_ROOT
_require = _vu._require


def parse_lean_family(
    lean_path: pathlib.Path,
    *,
    namespace: str,
    expected_triples: int,
    expected_points: int,
) -> list[tuple[int, int, int]]:
    """Strictly parse and validate `def F : Family := [...]` from a Lean witness file."""
    return _vu.parse_and_validate_lean_witness(
        lean_path,
        namespace=namespace,
        expected_triples=expected_triples,
        expected_points=expected_points,
    )


# ============================================================
# 0. Exact graph matching (Edmonds' Blossom algorithm, O(V^3))
# ============================================================
def exact_matching_number_graph(edges: list[tuple[int, int]]) -> int:
    """Exact maximum cardinality matching of a simple graph via Edmonds' Blossom."""
    if not edges:
        return 0
    verts = sorted({u for e in edges for u in e})
    n = len(verts)
    idx = {v: i for i, v in enumerate(verts)}
    adj_sets = [set() for _ in range(n)]
    for u, v in edges:
        iu, iv = idx[u], idx[v]
        if iu != iv:
            adj_sets[iu].add(iv)
            adj_sets[iv].add(iu)
    adj = [list(s) for s in adj_sets]

    match = [-1] * n
    p = [-1] * n
    base = list(range(n))

    def lca(a: int, b: int) -> int:
        used = [False] * n
        while True:
            a = base[a]
            used[a] = True
            if match[a] == -1:
                break
            a = p[match[a]]
        while True:
            b = base[b]
            if used[b]:
                return b
            b = p[match[b]]

    def mark_path(v: int, b: int, child: int, blossom: list[bool]) -> None:
        while base[v] != b:
            blossom[base[v]] = blossom[base[match[v]]] = True
            p[v] = child
            child = match[v]
            v = p[match[v]]

    def find_path(root: int) -> int:
        used = [False] * n
        for i in range(n):
            p[i] = -1
            base[i] = i
        used[root] = True
        q = [root]
        qi = 0
        while qi < len(q):
            v = q[qi]
            qi += 1
            for to in adj[v]:
                if base[v] == base[to] or match[v] == to:
                    continue
                if to == root or (match[to] != -1 and p[match[to]] != -1):
                    curbase = lca(v, to)
                    blossom = [False] * n
                    mark_path(v, curbase, to, blossom)
                    mark_path(to, curbase, v, blossom)
                    for i in range(n):
                        if blossom[base[i]]:
                            base[i] = curbase
                            if not used[i]:
                                used[i] = True
                                q.append(i)
                elif p[to] == -1:
                    p[to] = v
                    if match[to] == -1:
                        return to
                    to2 = match[to]
                    used[to2] = True
                    q.append(to2)
        return -1

    # Greedy initialization
    for v in range(n):
        if match[v] == -1:
            for to in adj[v]:
                if match[to] == -1:
                    match[v] = to
                    match[to] = v
                    break

    for i in range(n):
        if match[i] == -1:
            v = find_path(i)
            while v != -1:
                pv = p[v]
                ppv = match[pv]
                match[v] = pv
                match[pv] = v
                v = ppv

    return sum(1 for x in match if x != -1) // 2


def exact_matching_number_triples(
    triples: list[tuple[int, int, int]],
) -> tuple[int, list[tuple[int, int, int]]]:
    """Exact maximum matching of a 3-uniform hypergraph."""
    if not triples:
        return 0, []
    verts = sorted({v for t in triples for v in t})
    vidx = {v: i for i, v in enumerate(verts)}
    tmasks: list[int] = []
    for t in triples:
        m = 0
        for v in t:
            m |= 1 << vidx[v]
        tmasks.append(m)
    n = len(triples)
    best_sol: list[int] = []
    used = 0
    for i, m in enumerate(tmasks):
        if (used & m) == 0:
            used |= m
            best_sol.append(i)

    def dfs(avail: list[int], used_mask: int, chosen: list[int]) -> None:
        nonlocal best_sol
        if len(chosen) > len(best_sol):
            best_sol = list(chosen)
        if not avail:
            return
        avail_verts = 0
        for i in avail:
            avail_verts |= tmasks[i]
        if len(chosen) + min(len(avail), avail_verts.bit_count() // 3) <= len(best_sol):
            return
        best_conf: list[int] | None = None
        for i in avail:
            mi = tmasks[i]
            conf = [j for j in avail if (tmasks[j] & mi) != 0]
            if best_conf is None or len(conf) < len(best_conf):
                best_conf = conf
                if len(best_conf) <= 2:
                    break
        _require(best_conf is not None, "internal error: empty conflict set")
        excluded: set[int] = set()
        for j in best_conf:
            mj = tmasks[j]
            next_avail = [k for k in avail if k not in excluded and (tmasks[k] & mj) == 0]
            chosen.append(j)
            dfs(next_avail, used_mask | mj, chosen)
            chosen.pop()
            excluded.add(j)

    dfs(list(range(n)), 0, [])
    return len(best_sol), [triples[i] for i in best_sol]


# ============================================================
# 1. Independent check of Chvatal-Hanson & Tutte-Berge lemma
# ============================================================
def test_tutte_berge_and_ch() -> None:
    print("=== TEST 1: Chvatal-Hanson & Tutte-Berge structure ===")
    for d in (4, 5, 6):
        def ch(dd: int, m: int) -> int:
            return dd * m + (dd // 2) * (m // math.ceil(dd / 2))

        for nu in (d, d - 1, 2):
            best_edges = 0
            dense_configs: list[tuple[int, tuple[int, ...], int]] = []

            def enum_comps(rem_budget: int, min_m: int, cur: list[int]) -> None:
                nonlocal best_edges
                e = u * d + sum(min(m * (m - 1) // 2, (m * d) // 2) for m in cur)
                if e > best_edges:
                    best_edges = e
                if nu == d and d % 2 == 0 and e > ch(d, d) - d // 2:
                    dense_configs.append((u, tuple(cur), e))
                for m in range(min_m, 2 * rem_budget + 2):
                    cost = m // 2
                    if cost <= rem_budget:
                        enum_comps(rem_budget - cost, m, cur + [m])

            for u in range(nu + 1):
                enum_comps(nu - u, 2, [])
            _require(
                best_edges == ch(d, nu),
                f"Mismatch CH({d},{nu}): TB={best_edges}, CH={ch(d, nu)}",
            )
            if nu == d and d % 2 == 0:
                for cfg in dense_configs:
                    _require(
                        cfg[0] == 0 and cfg[1] == (d + 1, d + 1),
                        f"COUNTEREXAMPLE to TB structure: {cfg}",
                    )
                print(
                    f"  d={d}: D={best_edges}, ONLY dense TB config with "
                    f"e > {best_edges - d // 2}: {dense_configs}"
                )
        print(
            f"  d={d}: CH(d,d)={ch(d, d)}, CH(d,d-1)={ch(d, d - 1)}, "
            f"CH(d,2)={ch(d, 2)} VERIFIED via Tutte-Berge."
        )

    for d in (4, 5, 6):
        D = d * d + (d // 2) * (d // math.ceil(d / 2))
        for _ in range(300):
            n = random.randint(d + 2, 2 * d + 6)
            edges: list[tuple[int, int]] = []
            deg = [0] * n
            all_pairs = list(combinations(range(n), 2))
            random.shuffle(all_pairs)
            for u, v in all_pairs:
                if deg[u] < d and deg[v] < d:
                    edges.append((u, v))
                    deg[u] += 1
                    deg[v] += 1
                    if exact_matching_number_graph(edges) > d:
                        edges.pop()
                        deg[u] -= 1
                        deg[v] -= 1
            nu = exact_matching_number_graph(edges)
            _require(
                len(edges) <= d * nu + (d // 2) * (nu // math.ceil(d / 2)),
                f"Chvatal-Hanson violation: d={d}, nu={nu}, edges={len(edges)}",
            )
            if d % 2 == 0 and len(edges) > D - d // 2:
                adj: dict[int, set[int]] = defaultdict(set)
                for u, v in edges:
                    adj[u].add(v)
                    adj[v].add(u)
                vis: set[int] = set()
                comps: list[int] = []
                for v in range(n):
                    if v not in vis and adj[v]:
                        q = [v]
                        vis.add(v)
                        c = 0
                        while q:
                            x = q.pop()
                            c += 1
                            for y in adj[x]:
                                if y not in vis:
                                    vis.add(y)
                                    q.append(y)
                        comps.append(c)
                _require(
                    sorted(comps) == [d + 1, d + 1],
                    f"COUNTEREXAMPLE graph: d={d}, e={len(edges)}, comps={comps}",
                )
    print("  Fuzzed 900 random maximal (Delta<=d, nu<=d) graphs: 0 counterexamples.\n")


# ============================================================
# 2. Adversarial fuzzer for Section 1 Light Block Star Lemma
# ============================================================
def test_light_block_lemma() -> None:
    print("=== TEST 2: Section 1 Light Block Star Lemma ===")
    total_checked = 0
    for d in (4, 5, 6):
        checked = 0
        star_cases = 0
        for trial in range(4000):
            n = random.randint(4, 2 * d + 4)
            mode = trial % 4
            S: list[set[tuple[int, int]]] = [set(), set(), set()]
            if mode == 0:
                if n >= 4:
                    e1, e2 = (0, 1), (2, 3)
                    S[0].add(e1)
                    S[0].add(e2)
                    c4 = [(0, 2), (0, 3), (1, 2), (1, 3)]
                    random.shuffle(c4)
                    for e in c4:
                        opp_pair = sorted({0, 1, 2, 3} - set(e))
                        opp = (opp_pair[0], opp_pair[1])
                        choice = random.randint(0, 3)
                        if choice in (1, 3) and opp not in S[2]:
                            S[1].add(e)
                        if choice in (2, 3) and opp not in S[1]:
                            S[2].add(e)
                    deg0: Counter[int] = Counter()
                    for a, b in S[0]:
                        deg0[a] += 1
                        deg0[b] += 1
                    pool = list(combinations(range(n), 2))
                    random.shuffle(pool)
                    req = S[1] | S[2]
                    for e in pool:
                        if e in S[0]:
                            continue
                        if deg0[e[0]] < d and deg0[e[1]] < d:
                            if all(e[0] in f or e[1] in f for f in req):
                                if len(S[0]) < 2 * d + 2:
                                    S[0].add(e)
                                    deg0[e[0]] += 1
                                    deg0[e[1]] += 1
            elif mode == 1:
                S[0] = {(0, 1), (1, 2), (0, 2)}
                for k in (1, 2):
                    deg: Counter[int] = Counter()
                    pool = list(combinations(range(n), 2))
                    random.shuffle(pool)
                    for e in pool:
                        if deg[e[0]] < d and deg[e[1]] < d and len(S[k]) < 2 * d + 2:
                            if all(e[0] in f or e[1] in f for f in S[0]):
                                if all(e[0] in f or e[1] in f for f in S[3 - k]):
                                    S[k].add(e)
                                    deg[e[0]] += 1
                                    deg[e[1]] += 1
            else:
                degs: list[Counter[int]] = [Counter(), Counter(), Counter()]
                pool_k = [(k, e) for k in range(3) for e in combinations(range(n), 2)]
                random.shuffle(pool_k)
                for k, e in pool_k:
                    if len(S[k]) >= 2 * d + 2:
                        continue
                    if degs[k][e[0]] >= d or degs[k][e[1]] >= d:
                        continue
                    ok = True
                    for j in range(3):
                        if j == k:
                            continue
                        for f in S[j]:
                            if e[0] not in f and e[1] not in f:
                                ok = False
                                break
                        if not ok:
                            break
                    if ok:
                        S[k].add(e)
                        degs[k][e[0]] += 1
                        degs[k][e[1]] += 1
            s = sum(len(g) for g in S)
            checked += 1
            if s > 2 * d + 2:
                star_cases += 1
                _require(s <= 3 * d, f"COUNTEREXAMPLE s > 3d: d={d}, s={s}")
                common = set.intersection(*[set(e) for g in S for e in g])
                _require(len(common) >= 1, f"COUNTEREXAMPLE not common star: d={d}, S={S}")
                _require(
                    all(len(g) >= 3 for g in S),
                    f"COUNTEREXAMPLE star size < 3: d={d}, sizes={[len(g) for g in S]}",
                )
        total_checked += checked
        print(f"  d={d}: {checked} trials ({star_cases} with s > {2 * d + 2}): 0 counterexamples.")
    print(f"  Total cross-intersecting triples tested: {total_checked}\n")


# ============================================================
# 3. Adversarial fuzzer for Section 2 Matrix & Two-Side-Point Lemmas
# ============================================================
def test_section2_matrix_and_exchanges() -> None:
    print("=== TEST 3: Section 2 Heavy-Light Matrix g(s) & Two-Side-Point Exclusion ===")
    total_cross_heavy = 0
    total_heavy_light = 0
    for d in (4, 5, 6):
        heavy_graphs: list[tuple[int, list[tuple[int, int]]]] = []
        for attempt in range(40):
            nO = random.randint(2 * d + 1, 3 * d + 4)
            edges: list[tuple[int, int]] = []
            deg = [0] * nO
            if attempt % 2 == 0:
                for u, v in combinations(range(d + 1), 2):
                    edges.append((u, v))
                    deg[u] += 1
                    deg[v] += 1
            pool = list(combinations(range(nO), 2))
            random.shuffle(pool)
            for u, v in pool:
                if (u, v) in edges:
                    continue
                if deg[u] < d and deg[v] < d:
                    edges.append((u, v))
                    deg[u] += 1
                    deg[v] += 1
                    if exact_matching_number_graph(edges) > d - 1:
                        edges.pop()
                        deg[u] -= 1
                        deg[v] -= 1
            if len(edges) >= 2 * d + 3:
                heavy_graphs.append((nO, edges))
        _require(len(heavy_graphs) >= 10, f"Could not generate heavy graphs for d={d}")

        # Test 3A: Two side points of different heavy blocks + z in O
        for _ in range(200):
            total_cross_heavy += 1
            n1, g1 = random.choice(heavy_graphs)
            n2, g2 = random.choice(heavy_graphs)
            nO = max(n1, n2)
            perm = list(range(nO))
            random.shuffle(perm)
            g2_r = [
                (min(perm[u], perm[v]), max(perm[u], perm[v]))
                for u, v in g2
            ]
            for z in range(nO):
                g1_z = [e for e in g1 if z not in e]
                g2_z = [e for e in g2_r if z not in e]
                found = False
                for e1 in g1_z:
                    s1 = set(e1)
                    for e2 in g2_z:
                        if e2[0] not in s1 and e2[1] not in s1:
                            found = True
                            break
                    if found:
                        break
                _require(found, f"COUNTEREXAMPLE to two-side-point exclusion! d={d}, z={z}")

        # Test 3B: Heavy-light matrix g(s) over all 3 regimes
        for regime in ("s=0", "1<=s<=2d+2", "s>2d+2"):
            max_seen = 0
            cap = 3 * d if regime == "s=0" else (d + 6 if regime == "1<=s<=2d+2" else 6)
            for _ in range(150):
                total_heavy_light += 1
                nO, Sc = random.choice(heavy_graphs)
                if regime == "s=0":
                    Sv: list[list[tuple[int, int]]] = [[], [], []]
                elif regime == "1<=s<=2d+2":
                    a, b = random.sample(range(nO), 2)
                    Sv = [[(min(a, b), max(a, b))], [], []]
                else:
                    y = random.randrange(nO)
                    others = [x for x in range(nO) if x != y]
                    Sv = []
                    for _ in range(3):
                        k_edges = random.randint(3, min(d, len(others)))
                        leaves = random.sample(others, k_edges)
                        Sv.append([(min(y, lv), max(y, lv)) for lv in leaves])

                def has_avoiding_edge(forbid: set[int]) -> bool:
                    for u, v in Sc:
                        if u not in forbid and v not in forbid:
                            return True
                    return False

                L: list[list[set[int]]] = [[set() for _ in range(3)] for _ in range(2)]
                cand_per_cell: list[list[list[int]]] = [
                    [[] for _ in range(3)] for _ in range(2)
                ]
                for r in range(2):
                    for t in range(3):
                        for z in range(nO):
                            ok = True
                            for tp in range(3):
                                if tp == t:
                                    continue
                                for E in Sv[tp]:
                                    if z not in E and has_avoiding_edge({E[0], E[1], z}):
                                        ok = False
                                        break
                                if not ok:
                                    break
                            if ok:
                                cand_per_cell[r][t].append(z)
                if regime == "1<=s<=2d+2":
                    for r in range(2):
                        for t in (1, 2):
                            _require(
                                len(cand_per_cell[r][t]) <= 3,
                                f"COUNTEREXAMPLE cell > 3: {cand_per_cell[r][t]}",
                            )
                if regime == "s>2d+2":
                    for r in range(2):
                        for t in range(3):
                            _require(
                                len(cand_per_cell[r][t]) <= 1,
                                f"COUNTEREXAMPLE star cell > 1: {cand_per_cell[r][t]}",
                            )

                items = [
                    (r, t, z)
                    for r in range(2)
                    for t in range(3)
                    for z in cand_per_cell[r][t]
                ]
                random.shuffle(items)
                for r, t, z in items:
                    if len(L[r][t]) >= d:
                        continue
                    ok = True
                    for tp in range(3):
                        if tp == t:
                            continue
                        for z2 in L[1 - r][tp]:
                            if z2 != z and has_avoiding_edge({z, z2}):
                                ok = False
                                break
                        if not ok:
                            break
                    if ok:
                        L[r][t].add(z)
                tot = sum(len(L[r][t]) for r in range(2) for t in range(3))
                max_seen = max(max_seen, tot)
                _require(
                    tot <= cap,
                    f"COUNTEREXAMPLE matrix sum {tot} > {cap} for d={d}, {regime}",
                )
            print(f"  d={d}, {regime:10s}: max matrix sum seen = {max_seen} <= {cap} (PASS)")
    print(
        f"  Totals: {total_cross_heavy} cross-heavy trials, "
        f"{total_heavy_light} heavy-light graph pairs: 0 counterexamples.\n"
    )


# ============================================================
# 4. Exhaustive check of Section 3 Dense-Link Cut & Penalty Bounds
# ============================================================
def test_section3_dense_links(*, verbose: bool = True) -> None:
    if verbose:
        print("=== TEST 4: Section 3 Dense-Link Cut & Penalty Bounds ===")
    for d in (4, 6):
        D = d * (d + 1)
        max_z_dense = d // 2 - 1
        for a1, a2 in product(range(d + 2), repeat=2):
            eT_max = a1 * (a1 - 1) // 2 + a2 * (a2 - 1) // 2
            eO_max = (d + 1 - a1) * (d - a1) // 2 + (d + 1 - a2) * (d - a2) // 2
            eC_max = a1 * (d + 1 - a1) + a2 * (d + 1 - a2)
            for z in range(max_z_dense + 1):
                for zT in range(min(z, eT_max) + 1):
                    for zO in range(min(z - zT, eO_max) + 1):
                        zC = z - zT - zO
                        if zC > eC_max:
                            continue
                        r_x = eT_max - zT
                        s_x = eO_max - zO
                        b_x = eC_max - zC
                        if r_x < 1:
                            continue
                        _require(
                            r_x + s_x + b_x == D - z,
                            f"Edge balance mismatch: d={d}, z={z}, r={r_x}, s={s_x}, b={b_x}",
                        )
                        _require(
                            z + s_x + r_x >= (8 if d == 4 else 18),
                            f"Cut fail: d={d}, z={z}, s={s_x}, r={r_x}",
                        )
                        p_x = 3 * z + r_x
                        if d == 4:
                            _require(
                                7 * p_x + 6 * s_x >= 49,
                                f"d=4 penalty fail: p={p_x}, s={s_x}",
                            )
                        else:
                            if s_x <= 14:
                                _require(
                                    7 * p_x + 3 * s_x >= 70,
                                    f"d=6 penalty fail: p={p_x}, s={s_x}",
                                )
                            if s_x <= 6:
                                _require(p_x >= 10, f"d=6 star penalty fail: p={p_x}, s={s_x}")
        if d == 4:
            for b1, b2 in product(range(6), repeat=2):
                edges = list(combinations(range(b1), 2)) + [
                    (u + b1, v + b1) for u, v in combinations(range(b2), 2)
                ]
                if len(edges) >= 3:
                    common = set.intersection(*[set(e) for e in edges])
                    _require(
                        len(common) == 0,
                        f"COUNTEREXAMPLE K_{b1}+K_{b2} is a star with {len(edges)} edges!",
                    )
    if verbose:
        print("  Exhaustive check of all dense-link partitions for d=4, 6: 0 counterexamples.\n")


# ============================================================
# 5. End-to-End Audit on Concrete Lean Witnesses & Random Families
# ============================================================
def is_k_sunflower_free_and_verify(
    triples: list[tuple[int, int, int]],
    k: int,
) -> tuple[bool, object]:
    """Independent exact checker for k-sunflower-freeness of 3-uniform family."""
    F = [tuple(sorted(t)) for t in triples]
    _require(len(F) == len(set(F)), "Duplicate triple!")
    for t in F:
        _require(len(t) == 3 and len(set(t)) == 3, f"Non-3-uniform triple: {t!r}")
    pair_deg: Counter[tuple[int, int]] = Counter()
    for a, b, c in F:
        pair_deg[(a, b)] += 1
        pair_deg[(a, c)] += 1
        pair_deg[(b, c)] += 1
    if pair_deg and max(pair_deg.values()) >= k:
        return False, "core2"
    links: dict[int, list[tuple[int, int]]] = defaultdict(list)
    for a, b, c in F:
        links[a].append((b, c))
        links[b].append((a, c))
        links[c].append((a, b))
    for v, edges in links.items():
        if exact_matching_number_graph(edges) >= k:
            return False, f"core1({v})"
    nu, matching = exact_matching_number_triples([(t[0], t[1], t[2]) for t in F])
    if nu >= k:
        return False, f"core0(nu={nu})"
    return True, (nu, matching)


def audit_proof_on_family(
    name: str,
    triples: list[tuple[int, int, int]],
    k: int,
) -> tuple[int, int, int, int, int]:
    """Check every single inequality of paper/proof.md on a k-sunflower-free family."""
    d = k - 1
    D = d * d + (d // 2) * (d // math.ceil(d / 2))
    c = d * (d - 1) + (d // 2) * ((d - 1) // math.ceil(d / 2))
    ok, info = is_k_sunflower_free_and_verify(triples, k)
    _require(ok, f"Family {name} is NOT {k}-sunflower-free: {info}")
    nu, blocks = info  # type: ignore[misc]
    _require(nu <= d, f"{name}: matching number {nu} > {d}")
    T = {v for b in blocks for v in b}
    V = {v for t in triples for v in t}
    O = V - T

    links: dict[int, list[tuple[int, int]]] = defaultdict(list)
    for a, b, e in triples:
        links[a].append((b, e))
        links[b].append((a, e))
        links[e].append((a, b))

    res: dict[int, list[tuple[int, int]]] = {}
    for x in T:
        res[x] = [e for e in links[x] if e[0] in O and e[1] in O]

    heavy: list[tuple[int, list[int]]] = []
    light: list[tuple[int, int, int]] = []
    for b in blocks:
        sx = [len(res[x]) for x in b]
        _require(all(v <= c for v in sx), f"{name}: s_x > c")
        if max(sx) > 2 * d + 2:
            ci = sx.index(max(sx))
            center = b[ci]
            sides = [b[i] for i in range(3) if i != ci]
            for u in sides:
                _require(len(res[u]) == 0, f"{name}: heavy side has residue!")
            heavy.append((center, sides))
        else:
            light.append(b)

    h = len(heavy)
    l_cnt = len(light)
    heavy_sides = {u for _, sides in heavy for u in sides}

    # Section 1: Light block star check
    for b in light:
        s = sum(len(res[x]) for x in b)
        _require(s <= 3 * d, f"{name}: light s={s} > 3d")
        if s > 2 * d + 2:
            common = set.intersection(*[set(e) for x in b for e in res[x]])
            _require(len(common) >= 1, f"{name}: light block not common star")
            _require(all(len(res[x]) >= 3 for x in b), f"{name}: light star arm < 3")

    # Section 2: No (0, 2, 2) triples
    for t in triples:
        inT = [v for v in t if v in T]
        if len(inT) == 2:
            _require(
                not (inT[0] in heavy_sides and inT[1] in heavy_sides),
                f"{name}: forbidden (0,2,2) triple {t}!",
            )

    # Section 2: Heavy-light matrix bound g(s)
    q_list: list[int] = []
    for b in light:
        s = sum(len(res[x]) for x in b)
        g_s = 3 * d if s == 0 else (6 if s > 2 * d + 2 else d + 6)
        q_j = 0
        for _, sides in heavy:
            mat = 0
            for t in triples:
                in_s = [v for v in t if v in sides]
                in_l = [v for v in t if v in b]
                in_o = [v for v in t if v in O]
                if len(in_s) == 1 and len(in_l) == 1 and len(in_o) == 1:
                    mat += 1
            _require(mat <= g_s, f"{name}: matrix {mat} > g({s})={g_s}!")
            q_j += mat
        q_list.append(q_j)

    # Section 3: Penalty bounds
    p_list: list[int] = []
    for b in light:
        s = sum(len(res[x]) for x in b)
        p_j = 0
        for x in b:
            r_x = sum(1 for u, v in links[x] if u in T and v in T)
            _require(r_x >= 1, f"{name}: r_x < 1")
            z_x = D - len(links[x])
            _require(z_x >= 0, f"{name}: z_x < 0")
            if d % 2 == 0 and z_x < d // 2:
                _require(
                    z_x + len(res[x]) + r_x >= (8 if d == 4 else 18),
                    f"{name}: dense-link cut bound failed",
                )
            p_j += 3 * z_x + r_x
        pen = (13 if s <= 10 else 18) if d == 4 else ((24 if s <= 14 else 30) if d == 6 else 3)
        _require(p_j >= pen, f"{name}: penalty {p_j} < {pen}")
        p_list.append(p_j)

    # Section 4: Master weighted inequality
    s_list = [sum(len(res[x]) for x in b) for b in light]
    lhs = 6 * len(triples)
    rhs = (
        h * (8 * D + 2 * c - 2)
        + 9 * l_cnt * D
        + sum(3 * s_list[j] + q_list[j] - p_list[j] for j in range(l_cnt))
    )
    _require(lhs <= rhs, f"{name}: MASTER INEQUALITY FAILED: {lhs} > {rhs}!")
    return (len(triples), h, l_cnt, lhs, rhs)


def test_real_and_random_families(
    cetin_path: pathlib.Path,
    seven_path: pathlib.Path,
    *,
    include_random: bool = True,
    verbose: bool = True,
) -> None:
    if verbose:
        print("=== TEST 5: Independent Witness Verification + End-to-End Proof Audit ===")
    total_families = 0
    witness_specs = [
        ("Cetin.lean", cetin_path, "Cetin", 266, 44),
        ("Seven.lean", seven_path, "Seven", 262, 32),
    ]
    for fname, fpath, ns, exp_n, exp_pts in witness_specs:
        data = parse_lean_family(
            fpath,
            namespace=ns,
            expected_triples=exp_n,
            expected_points=exp_pts,
        )
        _require(len(data) == exp_n, f"{fname}: expected {exp_n}, got {len(data)}")
        res = audit_proof_on_family(fname, data, 7)
        total_families += 1
        if verbose:
            print(
                f"  {fname:14s}: VERIFIED 7-SF-free (n={res[0]}), "
                f"(h={res[1]}, l={res[2]}), 6|F|={res[3]} <= RHS={res[4]} "
                f"(ratio={res[3] / res[4]:.3f})"
            )

    if not include_random:
        return

    def has_matching_of_size(tmasks_sub: list[int], target: int) -> bool:
        if target <= 0:
            return True
        if len(tmasks_sub) < target:
            return False

        def rec(avail: list[int], need: int) -> bool:
            if need <= 0:
                return True
            if len(avail) < need:
                return False
            u = 0
            for m in avail:
                u |= m
            if u.bit_count() < 3 * need:
                return False
            if need == 1:
                return True
            best_conf: list[int] | None = None
            for m in avail:
                conf = [x for x in avail if (x & m) != 0]
                if best_conf is None or len(conf) < len(best_conf):
                    best_conf = conf
                    if len(best_conf) <= 2:
                        break
            _require(best_conf is not None, "internal error: empty conflict set")
            excl: set[int] = set()
            for x in best_conf:
                nxt = [y for y in avail if y not in excl and (y & x) == 0]
                if rec(nxt, need - 1):
                    return True
                excl.add(x)
            return False

        return rec(tmasks_sub, target)

    for k in (5, 6, 7):
        d = k - 1
        h_counts: Counter[tuple[int, int]] = Counter()
        for trial in range(20):
            planted = trial % 2 == 1
            F: list[tuple[int, int, int]] = []
            F_masks: list[int] = []
            pair_deg: Counter[tuple[int, int]] = Counter()
            links: dict[int, list[tuple[int, int]]] = defaultdict(list)

            def try_add(t: tuple[int, int, int]) -> bool:
                a, b, c_ = t
                if pair_deg[(a, b)] >= d or pair_deg[(a, c_)] >= d or pair_deg[(b, c_)] >= d:
                    return False
                links[a].append((b, c_))
                links[b].append((a, c_))
                links[c_].append((a, b))
                if (
                    exact_matching_number_graph(links[a]) >= k
                    or exact_matching_number_graph(links[b]) >= k
                    or exact_matching_number_graph(links[c_]) >= k
                ):
                    links[a].pop()
                    links[b].pop()
                    links[c_].pop()
                    return False
                tm = (1 << a) | (1 << b) | (1 << c_)
                disj = [m for m in F_masks if (m & tm) == 0]
                if has_matching_of_size(disj, k - 1):
                    links[a].pop()
                    links[b].pop()
                    links[c_].pop()
                    return False
                F.append(t)
                F_masks.append(tm)
                pair_deg[(a, b)] += 1
                pair_deg[(a, c_)] += 1
                pair_deg[(b, c_)] += 1
                return True

            if planted:
                n_heavy = random.randint(1, max(1, d // 2))
                for i in range(d):
                    try_add((3 * i, 3 * i + 1, 3 * i + 2))
                cur_o = 3 * d
                for i in range(n_heavy):
                    ctr = 3 * i
                    for u, v in combinations(range(cur_o, cur_o + d + 1), 2):
                        s_triple = sorted((ctr, u, v))
                        try_add((s_triple[0], s_triple[1], s_triple[2]))
                    for w in range(cur_o + d + 2, cur_o + 2 * d + 2):
                        s_triple = sorted((ctr, cur_o + d + 1, w))
                        try_add((s_triple[0], s_triple[1], s_triple[2]))
                    cur_o += (d + 2) if (trial % 4 == 1) else 2
                nV = max(cur_o + 3, 3 * d + 6)
                cands = list(combinations(range(min(nV, 3 * d + 10)), 3))
                random.shuffle(cands)
                limit_cands = 220 if k == 7 else 500
                for t in cands[:limit_cands]:
                    if t not in F:
                        try_add(t)
            else:
                nV = 3 * d + random.choice([0, 2, 3])
                cands = list(combinations(range(nV), 3))
                random.shuffle(cands)
                limit_cands = 180 if k == 7 else 400
                for t in cands[:limit_cands]:
                    try_add(t)

            res = audit_proof_on_family(f"fuzz_k{k}_{trial}", F, k)
            total_families += 1
            h_counts[(res[1], res[2])] += 1
        if verbose:
            print(
                f"  k={k}: Audited 20 random+heavy-planted {k}-SF-free families, "
                f"(h,l) dist={dict(sorted(h_counts.items()))}: ALL PASSED."
            )
    if verbose:
        print(f"  Total end-to-end families audited: {total_families}: 0 counterexamples.\n")


# ============================================================
# 6. Independent recomputation of all 64 matching profiles
# ============================================================
def test_profiles(profiles_path: pathlib.Path, *, verbose: bool = True) -> None:
    if verbose:
        print("=== TEST 6: Clean-Room Recomputation of All 64 Matching Profiles ===")
    csv_rows = _vu.parse_profiles_csv(profiles_path)

    recomputed: list[tuple[int, int, int, int, int, int]] = []
    for k, d, D, c, pen_lo, pen_hi, exp_max in [
        (5, 4, 20, 14, 13, 18, 134),
        (6, 5, 27, 22, 3, 3, 237),
        (7, 6, 42, 33, 24, 30, 416),
    ]:
        best_k = 0
        for h in range(d + 1):
            A_h = -(10**9)
            for s in range(3 * d + 1):
                g_s = 3 * d if s == 0 else (6 if s > 2 * d + 2 else d + 6)
                pen = pen_lo if s <= 2 * d + 2 else pen_hi
                val = 3 * s + h * g_s - pen
                if val > A_h:
                    A_h = val
            for l_cnt in range(d + 1 - h):
                sixths = h * (8 * D + 2 * c - 2) + l_cnt * (9 * D + A_h)
                ub = sixths // 6
                best_k = max(best_k, ub)
                recomputed.append((k, h, l_cnt, A_h, sixths, ub))
        _require(best_k == exp_max, f"Max mismatch for k={k}: {best_k} != {exp_max}")
        if verbose:
            print(f"  k={k}: clean-room max = {best_k} (matches {exp_max})")
    _require(recomputed == csv_rows, f"Mismatch against {profiles_path}!")
    if verbose:
        print(f"  ALL {len(recomputed)} rows match {profiles_path.name} identically!\n")


def _expect_failure(label: str, fn: object) -> None:
    try:
        fn()  # type: ignore[operator]
    except ValueError:
        return
    raise ValueError(f"Negative control unexpectedly PASSED: {label}")


def run_selftest(paths: _vu.RepoArtifactPaths) -> None:
    # 1. Pre-validate all shipped baselines first.
    _vu.validate_repo_artifacts(paths, verbose=False)
    test_section3_dense_links(verbose=False)
    test_real_and_random_families(
        paths.cetin_lean,
        paths.seven_lean,
        include_random=False,
        verbose=False,
    )
    test_profiles(paths.profiles, verbose=False)

    baseline_zenodo = _vu.validate_zenodo_file(paths.zenodo)
    baseline_cetin_text = _vu._read_strict_utf8_lf(paths.cetin_lean)
    baseline_seven_text = _vu._read_strict_utf8_lf(paths.seven_lean)
    baseline_profiles_text = _vu._read_strict_utf8_lf(paths.profiles)

    checks = 0
    # 2. Synthetic sunflower negative controls.
    core0_sf = [(3 * i, 3 * i + 1, 3 * i + 2) for i in range(5)]
    core1_sf = [(0, 2 * i + 1, 2 * i + 2) for i in range(5)]
    core2_sf = [(0, 1, i + 2) for i in range(5)]
    dup_family = [(0, 1, 2), (0, 1, 2)]
    for label, fam in [
        ("core0_sunflower", core0_sf),
        ("core1_sunflower", core1_sf),
        ("core2_sunflower", core2_sf),
        ("duplicate_triple", dup_family),
    ]:
        _expect_failure(label, lambda f=fam: audit_proof_on_family(label, f, 5))
        checks += 1

    with tempfile.TemporaryDirectory(prefix="adversarial_audit_selftest_") as tmpdir:
        tmp = pathlib.Path(tmpdir)

        # 3. Hostile Lean witness mutations.
        cetin_bad_sf = baseline_cetin_text.replace("[0, 2, 3]", "[0, 1, 4]", 1)
        cetin_cases = [
            ("sorry", baseline_cetin_text.replace("decide +kernel", "sorry", 1)),
            ("leading_zero", baseline_cetin_text.replace("[0, 1, 2]", "[0, 01, 2]", 1)),
            ("dup_triple", baseline_cetin_text.replace("[0, 1, 3]", "[0, 1, 2]", 1)),
            ("crlf", baseline_cetin_text.replace("\n", "\r\n")),
            ("dup_def_F", baseline_cetin_text + "\ndef F : Family := []\n"),
        ]
        for label, content in cetin_cases:
            p = tmp / f"Cetin_{label}.lean"
            p.write_bytes(content.encode("utf-8"))
            _expect_failure(
                f"cetin:{label}",
                lambda path=p: parse_lean_family(
                    path,
                    namespace="Cetin",
                    expected_triples=266,
                    expected_points=44,
                ),
            )
            checks += 1

        # 7-sunflower injected into Cetin.lean (7 triples sharing pair (0,1)).
        p_sf = tmp / "Cetin_7sf.lean"
        p_sf.write_bytes(cetin_bad_sf.encode("utf-8"))
        _expect_failure(
            "cetin:injected_7sf",
            lambda: audit_proof_on_family(
                "Cetin_7sf",
                parse_lean_family(
                    p_sf,
                    namespace="Cetin",
                    expected_triples=266,
                    expected_points=44,
                ),
                7,
            ),
        )
        checks += 1

        seven_oob = tmp / "Seven_oob.lean"
        seven_oob.write_bytes(
            baseline_seven_text.replace("[17, 30, 31]", "[17, 30, 32]", 1).encode("utf-8")
        )
        _expect_failure(
            "seven:vertex_oob",
            lambda: parse_lean_family(
                seven_oob,
                namespace="Seven",
                expected_triples=262,
                expected_points=32,
            ),
        )
        checks += 1

        # 4. Strict JSON and .zenodo.json negative controls using copy.deepcopy.
        for label, raw_json in [
            ("neg_zero_int", '{"x": -0}\n'),
            ("neg_zero_float", '{"x": -0.0}\n'),
            ("float_overflow", '{"x": 1e400}\n'),
            ("float_underflow", '{"x": 1e-400}\n'),
            ("nan", '{"x": NaN}\n'),
            ("dup_decoded_key", '{"a": 1, "\\u0061": 2}\n'),
            ("unpaired_surrogate", '{"a": "\\ud800"}\n'),
            ("decoded_nul", '{"a": "\\u0000"}\n'),
        ]:
            _expect_failure(
                f"json:{label}",
                lambda s=raw_json: _vu._loads_strict_json(s, source=label),
            )
            checks += 1

        bad_z = copy.deepcopy(baseline_zenodo)
        bad_z["creators"][0]["orcid"] = "0009-0002-3379-4541"
        bad_z_path = tmp / "bad_zenodo.json"
        bad_z_path.write_bytes((_vu._dump_strict_json(bad_z) + "\n").encode("utf-8"))
        _expect_failure("zenodo:bad_orcid", lambda: _vu.validate_zenodo_file(bad_z_path))
        checks += 1

        # 5. Subprocess CLI tests propagating -B and -O/-OO with symlinks and case aliases.
        script_path = pathlib.Path(__file__).resolve()
        bad_csv = tmp / "PROFILES.CSV"
        bad_csv.write_bytes(
            baseline_profiles_text.replace("7,3,3,54,2496,416", "7,3,3,54,2496,415").encode("utf-8")
        )
        bad_csv_link = tmp / "profiles_symlink"
        bad_csv_link.symlink_to(bad_csv)
        for cli_args in ([str(bad_csv)], [str(bad_csv_link)], ["--zenodo", str(bad_z_path)]):
            proc = subprocess.run(
                _vu._python_subprocess_cmd(script_path, *cli_args),
                capture_output=True,
                text=True,
                check=False,
            )
            _require(
                proc.returncode != 0,
                f"adversarial_audit CLI negative control unexpectedly passed: {cli_args!r}",
            )
            checks += 1

        # Temp directory copy with tampered README.md passed positionally.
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
        readme_text = _vu._read_strict_utf8_lf(repo_copy / "README.md")
        (repo_copy / "README.md").write_bytes(
            readme_text.replace("**416**", "**415**").encode("utf-8")
        )
        proc_dir = subprocess.run(
            _vu._python_subprocess_cmd(script_path, str(repo_copy)),
            capture_output=True,
            text=True,
            check=False,
        )
        _require(
            proc_dir.returncode != 0,
            "adversarial_audit directory negative control unexpectedly passed",
        )
        checks += 1

    print(
        f"SELFTEST PASS: shipped baselines and Lean witnesses verified + {checks} "
        f"hostile negative controls rejected (optimize={sys.flags.optimize}, "
        f"dont_write_bytecode={sys.flags.dont_write_bytecode})"
    )


def build_arg_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        description="Adversarial graph-lemma fuzzer and end-to-end proof auditor for Erdos #20."
    )
    parser.add_argument(
        "paths",
        nargs="*",
        help="Optional repo directory or individual artifact paths.",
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
    overrides = _vu.apply_positional_paths(args.paths, overrides, allow_output_png=False)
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

    if args.selftest:
        run_selftest(paths)
        return 0

    _vu.validate_repo_artifacts(paths, verbose=False)
    random.seed(20261229)
    test_tutte_berge_and_ch()
    test_light_block_lemma()
    test_section2_matrix_and_exchanges()
    test_section3_dense_links()
    test_real_and_random_families(paths.cetin_lean, paths.seven_lean)
    test_profiles(paths.profiles)
    print("ALL ADVERSARIAL TESTS COMPLETED WITH 0 COUNTEREXAMPLES.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
