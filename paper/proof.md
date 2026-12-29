# Upper bounds for sunflower-free families of triples

Let M(k) be the largest number of distinct three-element sets with no k members having identical pairwise intersections. The common intersection can be empty. We prove

| k | M(k), upper bound in [Axante et al., Corollary 4.3](https://arxiv.org/pdf/2609.06175#page=11) | Upper bound here | Forcing threshold f(3,k) at most |
|---|---:|---:|---:|
| 5 | 146 | 134 | 135 |
| 6 | 255 | 237 | 238 |
| 7 | 474 | 416 | 417 |

The threshold convention of [Erdos #20](https://www.erdosproblems.com/20) is f(3,k) = M(k)+1. These are finite upper bounds. They do not identify the exact maxima or prove the conjecture in arbitrary uniformity.

## 1. Graph bounds and a maximum matching

Write d=k-1, so d is 4, 5 or 6. Work with any finite sunflower-free triple family F. A pair has degree at most d. The link of a point x is the simple graph of pairs left on removing x from triples through x. It has maximum degree and matching number at most d, by the exclusions of cores of size two and one.

We use the [Chvatal-Hanson formula, Eq. (2.5)](https://arxiv.org/pdf/2609.06175#page=4). A graph of maximum degree at most d and matching number at most m has at most

    CH(d,m) = dm + floor(d/2) floor(m/ceil(d/2))

edges. Use D=CH(d,d) for the degree bound at a point and c=CH(d,d-1).

| d | D | c | CH(d,2) |
|---|---:|---:|---:|
| 4 | 20 | 14 | 10 |
| 5 | 27 | 22 | 10 |
| 6 | 42 | 33 | 12 |

Choose a maximum matching of triples, call its members blocks, and let T be their union. There are at most d blocks by the empty-core exclusion. Every triple meets T. Put O equal to the support outside T. For x in a block, let S_x be its link induced on O and write s_x for the number of edges. The other two points of the block form another link edge, disjoint from O, so s_x <= c. Two residue graphs S_x, S_y from different points of the same block are cross-intersecting. Disjoint edges would replace that block by two disjoint triples.

Call a block heavy if some s_x > 2d+2. Call x its center. An edge in another residue graph of this block would meet every edge of S_x, giving s_x <= 2d. Thus the other two points have no residue edges. Call them the side points. All remaining blocks are light. Denote the counts by h and l.

### Light blocks

For a light block j put s = sum of its three residue sizes. If s > 2d+2, all three graphs are stars with the same center in O, each with at least three edges. In particular s <= 3d in every light block.

Here are details. At least two graphs are nonempty by lightness. If one graph A has two disjoint edges, the other graphs B and C lie in the four edges joining those two pairs. Each of these four edges has one opposite, so cross-intersection gives |B|+|C| <= 4. If their union is a single edge then |A| <= 2d and the total is at most 2d+2. If it contains two distinct edges, the edges of A must meet both. For adjacent prescribed edges at most d+1 edges do so, and for disjoint prescribed edges at most four do so. Thus the total is at most d+5 <= 2d+2. This rules out disjoint edges in any one graph. A pairwise intersecting simple graph is a star or a subgraph of a triangle, as is seen by fixing two adjacent edges. Some graph has at least four edges since s > 2d+2 >= 10. Its star center must belong to every edge of all three graphs. Each graph has at least s-2d >= 3 edges.

## 2. Two-block exchanges

A triple meeting T in exactly two side points is impossible. If they belong to one block, replace it by this triple and a center triple whose residue edge avoids its outside point z. Such an edge exists since at most d edges use z. For different heavy blocks, delete z from each center residue graph. Each still has more than d+2 edges, hence contains two disjoint edges (an intersecting graph has at most d edges). If no disjoint pair could be chosen across the two graphs, the second graph would have at most four edges by the two-edge argument above. Choosing a disjoint pair replaces two blocks by three triples, a contradiction.

Fix a heavy block i and a light block j. For each side point u of i and each point v of j form the cell of labels z in O such that {u,v,z} belongs to F. Each cell has size at most d. We claim that the sum of the six sizes is at most

    g(s) = 3d       if s = 0
           d+6      if 1 <= s <= 2d+2
           6        if s > 2d+2.

Two cells in different rows and different columns cannot admit distinct labels. Otherwise those two triples, together with a triple at the heavy center avoiding the two labels, would replace blocks i and j. The center has more than 2d edges, which ensures this avoidance. If just one row is used its sum is at most 3d. With both rows used, if all cells have size at most one the sum is at most six. A cell of size at least two forces the opposite row into the same column. If that opposite cell also has size at least two, the sum is at most 2d. If it has size one, the two remaining cells of the original row each have size at most one, giving at most d+3. These bounds also give at most d+6 for two nonempty rows because d <= 6.

If s > 0, fix a residue edge E at a point v of j. In either other column a label z outside E forces every heavy center edge to meet E or contain z. Otherwise we could use the cell triple, the triple through v with residue E, and the avoiding center triple. More than two center edges avoid E since s_center > 2d+2. Their common intersection has size at most one. Thus each cell off column v admits at most three labels, giving d+6 even for one row.

Finally suppose s > 2d+2. Write y for the common star center. A label z different from y leaves at least two distinct residue edges avoiding z at any other point of j. All heavy center edges avoiding z must meet both, by the same exchange. There are more than d+2 such center edges, whereas two adjacent edges can be met by at most d+1 edges in a graph of maximum degree d. Thus only label y is possible, giving the last bound.

For light block j write q_j for the total over heavy blocks i. We have q_j <= h g(s_j).

## 3. A penalty for dense links

For a point x of a light block let r_x be the number of its link edges inside T, at least one by its own block. Let z_x = D - deg(x). Define p_x = 3z_x + r_x. We use the following bounds on the sum p over a light block.

| d | s <= 2d+2 | s > 2d+2 |
|---|---:|---:|
| 4 | 13 | 18 |
| 5 | 3 | 3 |
| 6 | 24 | 30 |

The odd case uses only r_x >= 1. For even d a link with z_x < d/2 consists, apart from isolates, of two components of order d+1. To see this, apply the classical [Tutte-Berge formula](https://en.wikipedia.org/wiki/Tutte%E2%80%93Berge_formula) to the link G. There is a set X for which

    |X| + sum over components K of G-X of floor(|K|/2) = matching number of G <= d.

Edges incident to X number at most d|X|. A component of order m contributes at most d floor(m/2), except that an odd component of order at least d+1 can contribute an additional d/2. This follows from the smaller of the complete graph and degree bounds. To exceed d^2+d/2 requires at least two exceptions, each using at least d/2 of the matching budget. Therefore X is empty, both orders are d+1, and every remaining component is isolated.

Each component has at most floor((d+1)^2/4) edges across the cut from T to O. Consequently

    z_x + s_x + r_x >= 8 for d=4, or >= 18 for d=6, whenever z_x < d/2.

For d=4 this gives 7p_x + 6s_x >= 49. Indeed for z_x >= 2 use p_x >= 7, and otherwise use p_x >= max(1,8-s_x). For d=6 and s_x <= 14 it gives 7p_x + 3s_x >= 70, by p_x >= 10 when z_x >= 3 and p_x >= 18-s_x otherwise. Sum and round up using s <= 10 or s <= 14 to get the first column.

In the other column each s_x <= d. At d=6 the cut inequality or z_x >= 3 gives p_x >= 10. At d=4, if z_x >= 2 we have p_x >= 7, and if z_x=1 then r_x >= 3 gives p_x >= 6. If z_x=0 both components are complete graphs on five points. The induced graph on O is then a union of cliques and cannot be a star with at least three edges. This excludes the last case and proves the table.

## 4. Weighted incidence count

Assign weight 4 to each heavy center, 2 to each side point, 3 to each light point and 0 elsewhere. Count the sum of weights over the triples. Compared with six units per triple, a triple meeting T once falls short by two at a heavy center or three at a light point. A triple meeting T twice can fall short only by one at a side point paired with a light point, by the exclusion in Section 2. A triple inside T gives at least one surplus unit per light point on it, since every weight there is at least two. Each heavy matching block gives two additional surplus units, with no light points on it.

The weighted sum of degrees is at most (8h+9l)D minus three times the sum of the light degree deficits. Accounting for the surpluses and shortfalls now gives

    6|F| <= h(8D+2c-2) + 9lD + sum over light j of (3s_j + q_j - p_j).

Here the r_x contributions count one surplus per light incidence in a triple inside T. They are disjoint from the heavy matching surplus. No estimate requires different maximum matchings for different blocks.

For each h let A(h) be the maximum of 3s + h g(s) minus the applicable penalty in Section 3 for integers 0 <= s <= 3d. The coefficient 9D+A(h) is positive, so l <= d-h permits replacing l by d-h. Taking floors after division by six gives the following complete table.

| d | A(h) in order from h=0 to d | Upper bounds in the same order |
|---|---|---|
| 4 | 18, 27, 37, 47, 57 | 132, 134, 134, 130, 124 |
| 5 | 42, 48, 55, 66, 77, 88 | 237, 237, 235, 232, 225, 215 |
| 6 | 24, 30, 42, 54, 66, 78, 90 | 402, 406, 413, 416, 414, 409, 400 |

Thus M(5) <= 134, M(6) <= 237 and M(7) <= 416. The same bounds apply on arbitrary ground sets, since any larger family would contain a finite subfamily violating the finite bound.

## 5. Bridge to the Lean certificate and scope of certification

[lean/Upper.lean](../lean/Upper.lean) checks the matrix size inequalities (`TripleBounds.matrix`), local penalty arithmetic (`local4`, `star4`, `local6`, `star6`, `block4`, `block6`), summation (`total`), and all 64 finite matching-profile bounds (`five`, `six`, `seven`, `conclude`), conditional on the graph reductions above. In `TripleBounds.conclude`, take `W = (8h + 9l)D` and `R` equal to the sum of heavy residue counts `s_x` over the `h` heavy centers, with `L` recording `(s_j, q_j, p_j)` for the `l` light blocks. The accounting inequality

    6*n + 2*h + losses L <= W + 2*R + charges L

is the exact integer form of the Section 4 master bound.

[verification/verify_upper.py](../verification/verify_upper.py) independently enumerates component sizes, all 179,930 matrix entries, weight patterns, local link counts, and all 64 matching profiles in [data/profiles.csv](../data/profiles.csv). [verification/adversarial_audit.py](../verification/adversarial_audit.py) independently stress-tests the graph-theoretic matching-exchange, light-block star, heavy-light matrix, Tutte-Berge dense-link, and end-to-end incidence inequalities across randomized and adversarial instances with zero counterexamples. Neither program formalizes the matching exchanges or the Tutte-Berge theorem inside Lean; those are verified written mathematical arguments above. The starting decomposition follows [Axante et al., Section 4](https://arxiv.org/abs/2609.06175). The two-block exchanges, unequal weights, and dense-link cut penalties produce the improvements here.
