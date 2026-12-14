# §5 · Upper bounds from finite constructions

[中文](constructions.zh.md) · [Contents](../index.en.md) · [Lean scope](../lean.en.md) · [← §4](girth.en.md) · [§§6.1–6.8 →](reductions.en.md)

> Partial formalization. Lean checks cubicity and a 64-cycle at order 370. The length exclusions and restricted optimality rely on programs and written arguments.

Following Exoo, $f(k)$ is the minimum order of a **cubic graph** avoiding $4,8,\ldots,2^k$. Exoo's replacement construction and Garcia's port-path calculations provide the comparison. Garcia corrected the port orientations of the 450-vertex construction and obtained $f(5)\le450$ and $f(6)\le32640$. [Exoo, 2014](https://arxiv.org/abs/1403.5636) · [Garcia, 2026, §§3–5](https://arxiv.org/html/2609.04686v1)

| Order | Excluded lengths | Shortest confirmed power length | Evidence |
| --- | --- | ---: | --- |
| 370 | 4, 8, 16, 32 | 64 | [Edges](../../computations/erdos64_370_edges.txt) · [Vertices of a 64-cycle](../notes/forest-adjacency-rank.zh.md) |
| 9,076 | 4, 8, 16, 32, 64 | 128 | [Verification](../computations.en.md) |
| 8,862 | 4, 8, 16, 32, 64 | 128 | [Construction and checks](../notes/f6-splice.zh.md) · [Verification](../computations.en.md) |

Thus $f(5)\le370$ and $f(6)\le8862$. Optimality of 370 holds for the fixed 30-vertex Tutte–Coxeter base with the specified piece library. Sum the shortest expansion lengths of its 90 base octagons, then use parity and modular linear constraints to exclude smaller orders. The constructions do not determine the global minima of $f(5)$ or $f(6)$. [Fixed-base lower bound](../notes/tutte-optimum.zh.md)

**Exhaustiveness of the 8,862-vertex certificate.** Replace the 610 base vertices by 574 pieces of order fifteen and 36 of order seven. Each piece has just three external edges. A simple cycle crossing a piece uses a positive even number of them, necessarily two. Thus every cycle traversing several pieces projects to a simple base cycle. Each base edge together with a path through a piece costs at least three steps, so candidates of length at most 64 come from base cycles of length at most 21. An independent check of 101,634 such base cycles gives minimum crossing length 65 and a base cycle that expands to length 128. A second check works on the expanded graph, verifying 8,862 vertices, 13,293 edges, connectivity, internal cycles and short alternative paths for all external edges. [Data, methods and inputs](../notes/f6-splice.zh.md)

There is also an unrestricted-order theorem. In any simple cubic base using just these two replacement pieces, some base cycle expands to a power cycle. For a port turn let $a,b$ be the least and greatest contributions and assign weight $b-2a$. For both pieces the available lengths fill integer intervals. In a bridgeless component take a uniform element of the binary cycle space. At each cubic vertex the three turns and the empty state have equal probabilities. The piece tables give nonnegative expected weight, and nonempty states exist. Some simple cycle therefore has nonnegative weight. Its expansion interval $[L,U]$ satisfies $U\ge2L$ and contains a power of two. In the presence of bridges apply the same count in a leaf component after deleting the bridges. The bound allows for the loss at one bivalent vertex. [Turn weights and averaging](../notes/constructions.en.md)
