# Distinct outside neighbors for blocks of six vertices on induced paths

[中文原文](eg64-dec10-paths.zh.md) · [Catalogue](../library.en.md#n085) · [Lean scope](../lean.en.md)

> Written result. No complete Lean proof is claimed.

All graphs are finite, simple and undirected. A power cycle is a simple cycle of length $2^j$ for $j\ge2$. A minimum counterexample has minimum order among graphs of minimum degree at least three without a power cycle. No further minimization of the edge count is needed. We give an explicit reduction to a smaller graph and combine it with a spanning tree argument.

## A matching for six-vertex segments

**Proposition 1.** Let $G$ be a minimum counterexample and $F$ an induced subgraph whose components are paths. Take any collection of pairwise vertex-disjoint segments of six consecutive vertices on these paths. Forbid up to two vertices of $V(G)\setminus V(F)$ in advance. One can select an edge from each segment, starting at its first, third, fourth or sixth vertex and ending outside $F$ at an unforbidden vertex. All selected ends are distinct. Even if one arbitrarily prescribes just one outside neighbor at every candidate position in advance, the edges can be chosen from the prescribed ones.

**Proof.** Each path vertex has degree at most two in $F$, hence has a neighbor outside. Fix the prescribed neighbors. Split each of any $t\ge1$ six-vertex segments into two consecutive triples. Append the prescribed edge at either end of each triple. Equal outside ends already give a 4-cycle. Compress each resulting four-step path to one edge. The triples of internal vertices are disjoint from one another and from all outside ends. Two edges on the same pair of ends would already give an 8-cycle. Thus we obtain a simple graph $H$ with $2t$ edges. Each simple cycle of $H$ expands to a simple cycle of four times its length in $G$, so $H$ has no power cycle. All vertices lie outside $F$, so the order is strictly smaller than that of $G$. Minimality gives a vertex of degree at most two in $H$ and in every nonempty subgraph.

A 2-degenerate simple graph on $q\ge2$ vertices has at most $2q-3$ edges by deletion in a degeneracy order. Thus the number of prescribed neighbors outside the paths satisfies
$$
                 q\ge \lceil(2t+3)/2\rceil=t+2
$$
At least $t$ candidates remain even after the two forbidden vertices are removed. This holds for every subcollection, so Hall's theorem gives distinct representatives. The selected starting points are automatically distinct. ∎

The proof also gives a criterion without minimality. If the matching fails after at most two exclusions, take a subcollection of $t$ segments violating Hall's condition. Either $G$ already has a 4- or 8-cycle or the four-step projection $H$ has at most $t+1$ vertices and $2t$ edges. In the latter case repeatedly deleting vertices of degree at most two leaves a nonempty subgraph of minimum degree at least three. Every cycle of this smaller graph lifts without repetitions to four times its length in $G$. We do not need to know in advance whether either graph has a power cycle.

There is also an order-independent version for any counterexample. Choose an absolute $A$ such that every finite simple graph of average degree at least $A$ has a power cycle, by the [Liu–Montgomery theorem](https://arxiv.org/abs/2010.15802). To exclude $r\ge0$ outside vertices, use consecutive segments of $3d$ vertices with $d=\lceil A(r+1)/2\rceil$. The same projection for any $t$ segments has $dt$ edges and no power cycle, so the number $q$ of prescribed outside vertices satisfies $q>2dt/A\ge(r+1)t\ge r+t$. Hall's conclusion follows as before. The exact constants of six vertices and two exclusions use minimum order.

## How many paths can be chosen simultaneously in a minimum counterexample?

**Proposition 2.** Fix $k\ge3$. There are $c_k>0$ and $n_k$ such that any minimum counterexample on $n\ge n_k$ vertices contains at least $c_kn$ induced paths on $k$ vertices. These paths are vertex-disjoint with no edges between different paths. Divide each path from one end into blocks of six, leaving any remainder unused. Proposition 1 selects distinct outside vertices simultaneously for all the blocks. Even requiring no edges between the sets formed by each path and all its selected outside vertices leaves a linear number of paths, changing only $c_k$. This also applies to any connected cubic counterexample using the preceding constants independent of minimality for the selection step. The spanning tree and edge bounds below hold directly for cubic graphs.

**Proof.** Take $N=N(k)$ so large that any graph with no 4-cycle containing an ordinary path on $N$ vertices contains an induced path on $k$ vertices. For this Galvin–Rival–Sands type consequence and an explicit $N$, see the [earlier proof](p-free-termination.zh.md) and [Hunter–Milojević–Sudakov–Tomon](https://www.math.ethz.ch/~sudakovb/short-proof-long-induced-path.pdf). Put
$$
                  B=1+3(2^{N-2}-1).
$$
By the [spanning tree lemma](eg64-separator-spanning-tree.zh.md), $G$ has a spanning tree $T$ of maximum degree at most three. One can also start at any vertex and whenever a reached vertex has degree less than three in the induced graph on reached vertices, append tree edges to unreached neighbors until it has three reached neighbors. A nonroot already has a parent and adds at most two edges. At termination the reached graph has minimum degree at least three, so minimality forces it to span.

If $X$ meets every induced path on $k$ vertices, $T-X$ has at most $2|X|+1$ components. None contains an ordinary path on $N$ vertices, since the original graph on its vertices would give an induced path on $k$ vertices avoiding $X$. Each tree component rooted anywhere has depth at most $N-2$ and at most $B$ vertices. Thus
$$
             |X|\ge (n-B)/(2B+1).
$$
Take a maximal collection of vertex-disjoint induced paths on $k$ vertices and let $X$ be their union. This gives at least $(n-B)/(k(2B+1))$ paths.

Now choose a subcollection with no edges between paths. Every proper induced subgraph is 2-degenerate. The whole graph has at most $2n-2$ edges since there must be a vertex of degree three (otherwise delete any vertex and retain minimum degree three), and after deleting it the degeneracy bound applies. Thus any $s\ge1$ paths induce at most $2ks-2$ edges, of which $(k-1)s$ are path edges. Make the paths vertices of a graph, adjacent when there is an edge between them. It and each nonempty induced subgraph have average degree less than $2(k+1)$. Greedy coloring in reverse deletion order needs only $2k+2$ colors. Take a largest color class.

After the outside selection each set has order at most $b=k+\lfloor k/6\rfloor$ and the sets are disjoint. Any $s$ sets span at most $2bs-2$ edges in the original graph. Again form the graph of adjacencies between sets and color it to keep at least $1/(4b)$ of them with no edges between them. A selected outside vertex may have several edges to its own path. ∎

## What remains for the general question

[Uyar's result for $P_{17}$-free graphs](https://aliuyar.dev/math/erdos-gyarfas-cycles/) gives at least one induced $P_{17}$ in every counterexample with no order threshold. Proposition 2 counts paths for each fixed $k$ at the cost of a large order threshold. Proposition 1 has no further order threshold once the paths are given. Its four-step projection adapts the equal-length subdivision idea from the [edge bound for minimum counterexamples](eg64-minimal-counterexample-edge-density.zh.md) to obtain distinct outside neighbors simultaneously for any given family of short segments. The outside vertices may have no connections to one another and may be adjacent to additional positions of their own paths. These results do not yet connect separated segments into one simple cycle of power length.
