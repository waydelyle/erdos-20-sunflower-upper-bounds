# Improved Upper Bounds on 3-Uniform Sunflower-Free Families (Erdos Problem #20)

This repository provides a complete proof, Lean 4.36.0 arithmetic and profile certificates, and an independent adversarial verification suite establishing three improved upper bounds on the maximum size `M(k)` of a 3-uniform `k`-sunflower-free family (equivalently, forcing thresholds `f(3, k) = M(k) + 1` in [Erdos Problem #20](https://www.erdosproblems.com/20)):

| Petals `k` | Prior Upper Bound on `M(k)` (Axante et al.) | New Upper Bound on `M(k)` | Improvement | Forcing Threshold `f(3, k)` |
|---|---:|---:|---:|---:|
| 5 | 146 | **134** | -12 (-8.2%) | **<= 135** |
| 6 | 255 | **237** | -18 (-7.1%) | **<= 238** |
| 7 | 474 | **416** | -58 (-12.2%) | **<= 417** |

Prior upper bounds (`146`, `255`, `474`) are from Axante, Budala, Chitic, Dumitru, and Nacu, [arXiv:2609.06175](https://arxiv.org/abs/2609.06175) (September 2026, Corollary 4.3). Only the three upper bounds above are claimed as new records.

![Improved upper bounds for 5, 6, and 7 petals](figures/diagnostic.png)

## Lower-Bound Context (`k = 7`)

For `k = 7` petals, the combined interval is **`266 <= M(7) <= 416`**.

* **266-triple lower bound (record credit):** Constructed by **Doruk Cetin** (December 2026, [Zenodo 10.5281/zenodo.25758084](https://doi.org/10.5281/zenodo.25758084), CC BY 4.0). We include an independent Lean 4.36.0 verification in [`lean/Cetin.lean`](lean/Cetin.lean).
* **262-triple secondary reference:** [`lean/Seven.lean`](lean/Seven.lean) preserves an earlier 262-triple 7-petal construction solely as a transparent reference. It is superseded by Doruk Cetin's 266-triple construction and is **not** claimed as a lower-bound record.

## Proof Overview

Starting from a maximum matching of blocks in a 3-uniform `k`-sunflower-free family (`d = k - 1`), the proof in [`paper/proof.md`](paper/proof.md) combines four ingredients:

1. **Heavy/light dichotomy and light-block star theorem:** Blocks with a point whose outside residue link exceeds `2d + 2` edges are heavy (forcing its two side points to have empty outside residue). Every light block with total outside residue `s > 2d + 2` consists of three stars sharing a common center in the outside set `O`.
2. **Two-block matching exchanges and heavy-light matrix cap `g(s)`:** No triple can meet the matching union `T` in two heavy side points (`(0, 2, 2)` exclusion), and cross-triples between a heavy block's two side points and a light block's three points sum to at most `g(s) in {3d, d + 6, 6}`.
3. **Tutte-Berge dense-link cut penalties (`d in {4, 6}`):** For even `d`, any link with degree deficit `z_x < d / 2` consists (up to isolated vertices) of two components of order `d + 1`, capping the `T`-to-`O` cut and enforcing sharp lower bounds on `p_x = 3 z_x + r_x`.
4. **Unequal weighted incidence count:** Weighting heavy centers by `4`, heavy side points by `2`, and light points by `3` yields `6|F| <= h(8D + 2c - 2) + 9lD + sum_j (3 s_j + q_j - p_j)`, which is evaluated over all 64 valid `(k, h, l)` matching profiles (`data/profiles.csv`).

## Scope of Formal Certification and Epistemic Boundary

We draw an explicit boundary between machine-checked and human-verified components:

* **Certified in Lean 4.36.0 (standard library only, zero `sorry`, zero `native_decide`):**
  * [`lean/Upper.lean`](lean/Upper.lean) certifies the heavy-light matrix inequalities (`TripleBounds.matrix`), local dense-link penalty arithmetic (`local4`, `star4`, `local6`, `star6`, `block4`, `block6`), light-block summation (`total`), and all 64 matching profiles (`TripleBounds.five`, `TripleBounds.six`, `TripleBounds.seven`, `TripleBounds.conclude`).
    * `TripleBounds.five`, `TripleBounds.six`, and `TripleBounds.seven` depend on **0 axioms**.
    * `TripleBounds.conclude` and `TripleBounds.matrix` depend only on standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
  * [`lean/Cetin.lean`](lean/Cetin.lean) and [`lean/Seven.lean`](lean/Seven.lean) formally verify the 266-triple (Doruk Cetin) and 262-triple (secondary reference) 7-petal witnesses for arbitrary core predicates (`[propext, Classical.choice, Quot.sound]` only).
* **Written proofs corroborated by exact enumeration and adversarial fuzzing:**
  * The graph-theoretic matching-exchange lemmas, light-block star characterization, and Tutte-Berge dense-link structure arguments are verified written proofs in [`paper/proof.md`](paper/proof.md). They are not formalized end-to-end inside Lean.
  * [`verification/verify_upper.py`](verification/verify_upper.py) independently enumerates all 179,930 matrix assignments, all 329 unordered light profiles, Tutte-Berge component shapes, weight multisets, and all 64 matching profiles.
  * [`verification/adversarial_audit.py`](verification/adversarial_audit.py) stress-tests every graph-theoretic lemma and the full master inequality across 900 maximal `(Delta <= d, nu <= d)` graphs, 12,000 cross-intersecting graph triples, 600 cross-heavy two-side-point trials, 1,350 heavy-light graph pairs, exhaustive dense-link partitions, and 62 full end-to-end `k`-sunflower-free families (including both Lean witnesses and 60 random/heavy-planted families) with **0 counterexamples**.

## Repository Structure

```text
.
├── paper/
│   └── proof.md                    # Complete mathematical proof and bridge to Lean
├── lean/
│   ├── Upper.lean                  # Lean 4.36.0 upper-bound & 64-profile certificate
│   ├── Cetin.lean                  # Independent Lean 4.36.0 verification of Cetin's 266-triple witness
│   └── Seven.lean                  # Secondary 262-triple 7-petal reference witness (superseded)
├── data/
│   └── profiles.csv                # All 64 (k, h, l) matching profiles and upper bounds
├── verification/
│   ├── adversarial_audit.py        # Independent graph-lemma fuzzer & end-to-end proof auditor
│   ├── verify_upper.py             # Exact integer enumeration checker for all 64 profiles
│   └── replay.sh                   # End-to-end verification & SHA-256 replay script
├── figures/
│   ├── diagnostic.png              # Publication figure summarizing bounds and receipts
│   └── make_diagnostic.py          # Reproducible Pillow figure generator
├── .zenodo.json                    # Zenodo dataset metadata
├── LICENSE                         # MIT License (Copyright 2026 Wayde Lyle)
└── SHA256SUMS                      # SHA-256 checksums for all tracked artifacts
```

## Reproducing All Checks

Requirements: **Lean 4.36.0** and **Python 3.10+** (standard library only for verification; Pillow is only needed if regenerating `figures/diagnostic.png`).

```bash
chmod +x verification/replay.sh
./verification/replay.sh
```

To regenerate the diagnostic figure:

```bash
python3 figures/make_diagnostic.py
```

## Citation and License

Repository code, proof text, and verification scripts are released under the [MIT License](LICENSE) (Copyright 2026 Wayde Lyle). The 266-triple family verified in `lean/Cetin.lean` is due to Doruk Cetin ([Zenodo 10.5281/zenodo.25758084](https://doi.org/10.5281/zenodo.25758084), CC BY 4.0).
