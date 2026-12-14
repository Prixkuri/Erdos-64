# A simple quotient of a decagon factor suffices in a cubic bipartite graph

[中文原文](decagon-factor-simple-bipartite.zh.md) · [Catalogue](../library.en.md#n020) · [Lean scope](../lean.en.md)

> Written result. No complete Lean proof is claimed.

Let $G$ be a nonempty finite simple cubic bipartite graph with a decagon factor, a family of disjoint 10-cycles covering all vertices. Contract the factor cycles and retain the matching edges outside the factor. If the quotient $H$ is simple, then $G$ contains a simple power cycle. The quotient may have triangles. We use the [longest path with prescribed turns for an equal-length cycle factor](polygon-factor-girth.zh.md), with turns $1,2,4$ for decagons.

The ten edges at each quotient vertex correspond to ten distinct ports on its decagon. When a simple quotient cycle enters at one port and leaves at another, let their circular distance be $d\in\{1,\ldots,5\}$. Counting one matching edge at that vertex gives contributions $d+1$ or $11-d$, with half-increment $5-d$. A quotient cycle visits each vertex just once, so all arcs may be chosen independently and every expansion is simple in $G$. By bipartiteness its baseline length $S$ is even.

Starting from an edge in $H$, take a longest simple path whose turn distances follow the fixed period $1,2,4$. At its last vertex the required distance $d$ is one of these three, each allowing two distinct exits. Since the quotient is simple the two edges lead to different old path vertices, neither the penultimate vertex. Closing separately with the return edges gives two simple quotient cycles of **different lengths** $k\ge3$. For each, $k-1$ turns form a consecutive segment of the periodic word $1,2,4$, and the closing distance $e$ may be any of $1,\dots,5$.

If $k\ge7$, the prescribed segment contains two copies of $\{1,2,4\}$. Their half-increments are two copies of $\{4,3,1\}$. Starting with the two ones and then adding an increment of three realizes every integer from zero to five. All remaining half-increments are at most four, so adding them successively preserves completeness. With $U$ the length taking every long arc, we obtain $S,S+2,\dots,U$ with $S+U=12k$.

For $k=7,8,9$ the maximum $S$ including the closing turn is at most $26,31,34$ respectively, always at most $4k$. Increasing $k$ by three adds the contributions $2,3,5$ to the prescribed part, increasing the upper bound by ten. Thus $S\le4k$ for every $k\ge7$, whence $U\ge2S$ and the even interval contains a power of two.

For $3\le k\le6$ the following table lists failing closing distances. Only closures with even $S$ enter the check. The column specifies the last prescribed turn, maintaining cyclic order $1,2,4$.

| Quotient length $k$ | Last turn 1 | Last turn 2 | Last turn 4 |
|---:|:---:|:---:|:---:|
| 3 | None | None | None |
| 4 | 1 | 1 | 1 |
| 5 | None | None | None |
| 6 | None | None | None |

For each $k$, last turn and $e=1,\ldots,5$, take the prescribed $k-1$ terms followed by $e$. Start at $T=\{0\}$ and for each term $d$ replace it by $(T+d+1)\cup(T+11-d)$. If the minimum is even, test whether $T$ intersects $\{4,8,16,32\}$, since the total length is at most sixty. For example, $k=4,e=1$ gives baseline $12$ with increments the subset sums of $8,6,2,8$, so neither $16$ nor $32$ can be reached. Thus all failing single-return cycles have length four. The two old path vertices are distinct, so the two return cycles cannot both be 4-cycles. This proves the theorem.

Simplicity of the quotient ensures that the two specified exits lead to different other pieces. Parallel edges and internal matching edges can invalidate the count, so these graphs lie outside the proof.
