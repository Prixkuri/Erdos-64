# Intervals of contractible cycle lengths on closed surfaces and partial triangle expansions

[中文原文](eg64-contractible-cycle-lengths-in-cubic-surface-maps.zh.md) · [Catalogue](../library.en.md#n053) · [Lean scope](../lean.en.md)

> Written result. No complete Lean proof is claimed.

Let a finite simple cubic graph $Y$ be cellularly embedded in a connected closed surface of Euler genus $g\ge1$. Each face is bounded by a simple cycle of length at least five. The geometric dual $Y^*$ is a simple triangulation in which every three-cycle bounds a triangular face. Write $w,w^*$ for the lengths of shortest noncontractible simple cycles in the primal and dual graphs, measured in edges of the respective graphs.

**Theorem.** For an integer $k\ge40$ put
$$
 U=\lceil 7k/5\rceil+2,\qquad T=U+4-k .
$$

If $2w>U$ and one of the following holds, then $Y$ has a **contractible simple cycle** of length in $[k,U]$.

1. $g\le4$.
2. $g>4$ and $w^*>2R+1$, where $R=1+\lceil\log_{5/4}(4g)\rceil$.
3. $g>4$ and $w>\tfrac{10}{3}(g-2)(k+3)$.

If a face of length at least $T$ is already known, the hypothesis $2w>U$ can be dropped.

Lo and Zamfirescu proved an interval $[k,2k+4]$ for $k>5$ for cubic graphs polyhedrally embedded on the torus. Here we use the face intersection and width conditions above. The proof adopts Lo's lemma constructing an acyclic directed subgraph from face adjacencies in the planar problem. Five independent incident edges and estimates for dual balls handle the Euler characteristic of closed surfaces. See the [paper on toroidal cycle spectra](https://www.sciencedirect.com/science/article/pii/S0012365X22003764), [Lo's digraph lemma](https://arxiv.org/html/2605.03786v1#S2) and the [planar proof after deleting two adjacent vertices](eg64-plane-cubic-cycle-interval-after-deleting-an-edge-pair.zh.md).

**Finding a sufficiently long face in the universal cover.** Suppose the base graph has no required contractible cycle. If there is a face of length at least $T$, go directly to the face adjacency argument. Assume $2w>U$. In the graph lifted to the universal cover every simple cycle of length at most $U$ projects injectively. Otherwise choose two distinct vertices on it projecting to the same point. Each arc between them projects to a noncontractible closed walk since a lift of a contractible closed walk ends where it starts. A noncontractible closed walk contains a noncontractible simple cycle of no greater length. Hence each arc has at least $w$ edges, a contradiction. Simple connectivity of the universal cover makes each projected cycle contractible. Thus the lifted graph also has no simple cycle of length in $[k,U]$.

The lifted graph is connected since the 1-skeleton of the cellular embedding generates the surface fundamental group. There is no cut vertex. Any two neighbors of a vertex can be joined along the remaining boundary of an incident face after the vertex is removed. Take a vertex $v$ and its image $v'$ under a nonidentity deck transformation. Every $v,v'$ path projects to a noncontractible closed walk, so their distance is at least $w$. The lifted graph has a simple cycle through both of length at least $2w$. Even in an infinite graph finite Menger suffices. First choose one finite path between the ends, then one finite path avoiding each of its internal vertices. Apply Menger to their union.

The universal cover is the sphere or the plane. Among cycles of length at least $k$ choose a cycle $C$ bounding a disk with the fewest faces, considering both disks on the sphere. Each connected component $D$ strictly inside the disk with at least two vertices has at least four edges to $C$. If the cut had at most three edges, its dual edge set would be even at every dual vertex since each primal face boundary crosses the cut an even number of times. The lifted dual is simple and each three-cycle is still facial. Indeed a lifted three-cycle projects to a three-cycle in the simple base dual and so lifts the boundary of a triangular face. A nonempty even dual set with at most three edges must therefore be the boundary of a triangular face. The primal cut edges would all be incident with one primal vertex. As $D$ has at least two vertices and the other side contains a cycle, deleting that vertex disconnects the graph, a contradiction.

These four edges meet $C$ at distinct vertices. Replacing the shortest intervening peripheral arc by a path through $D$ gives a cycle bounding a proper subdisk of length at least $3|C|/4+2\ge k$, contrary to minimality. Hence inside only isolated tripods and chords remain. As in the planar proof, without any tripod or chord $C$ itself is facial. Otherwise take an empty ear face bounded by a peripheral arc and a one- or two-edge interior path. The interior path with the complementary arc bounds a proper subdisk and has total length at most $k-1$. The ear face has length at least $|C|+2-(k-1)\ge T$. A lifted face projects to a base face of the same length. Thus the family $\mathcal A$ of base faces of perimeter at least $T$ is nonempty.

**Face adjacencies.** For $F\in\mathcal A$, mark the edges whose opposite faces are also in $\mathcal A$. Since the dual is simple, two intersecting primal faces share just one edge. Cubicity ensures that meeting at a vertex also entails sharing an edge. As every dual three-cycle is facial, the opposite faces across two nonadjacent edges of $F$ are vertex-disjoint. Consecutive opposite faces along a run of edges share an edge.

Every $F\in\mathcal A$ has five pairwise vertex-disjoint marked edges. Suppose otherwise and write $f=|F|$. The face across any unmarked edge has length $s$ between $5$ and $T-1$. Gluing such a face to a disk just along one edge leaves a disk and increases the simple boundary length by $s-2$. If the old boundary is shorter than $k$, the new one has length at most $k-1+(T-1)-2=U$, so by hypothesis it too remains shorter than $k$.

If $f<k$, among $\lfloor f/2\rfloor$ independent edges at most four are marked. Adjoin the opposite faces of the others successively. The final boundary length is at least
$$
 f+3(\lfloor f/2\rfloor-4)
 \ \ge\ 5f/2-27/2
 \ \ge\ k+3/2 ,
$$
since $f\ge T\ge 2k/5+6$. If $f\ge k$, the face boundary itself is contractible, so $f\ge U+1$. There are at most eight marked edges in at most four runs. Take $t=\lceil(f-8)/4\rceil$ consecutive unmarked edges. Take such a run also if there are no marked edges, with $1\le t\le f-2$. Unite the opposite faces in succession. Only successive faces meet. The first face is shorter than $k$, yet the final boundary has length at least
$$
       2+3t\ \ge\ 2+3(f-8)/4\ \ge\ 21k/20-7/4\ \ge\ k .
$$

Both cases are contradictions.

**Excluding five marked edges by genus or dual edge-width.** From each face of $\mathcal A$ draw a directed dual edge across each of five independent marked edges. By Lo's lemma take a spanning subgraph with no directed cycle in which every vertex has indegree plus outdegree at least its former outdegree. Let $K$ be a component of the underlying undirected graph. It is simple of minimum degree at least five. It has no triangle, since a source in a triangle would point across two independent selected edges to adjacent opposite faces, contrary to the face intersection property.

Write $v=|V(K)|$. Cap the boundary components of a regular neighborhood of the embedding to obtain a cellular embedding of $K$ of Euler genus at most $g$. Every facial boundary walk has length at least four by simplicity, absence of triangles and minimum degree five, which precludes immediate reversal. Euler's formula gives $2|E(K)|\le4v+4(g-2)$, so $v\le4(g-2)$. The endpoints of any edge have disjoint neighborhoods each of size at least five, so $v\ge10$. This already excludes $g\le4$.

Under condition 2 take an induced ball $B_j$ of radius $j\le R$ around a vertex of $K$. Fundamental closed walks of its breadth-first tree have length at most $2j+1$. As $w^*>2R+1$, they are all contractible on the surface. Thus the whole ball embedding lifts to the universal cover and remains injective since projection recovers the original embedding. The ball $B_j$ is therefore simple, planar and triangle-free, with $2|E(B_j)|\le4|B_j|$. Every vertex of $B_{j-1}$ keeps all its at least five incident edges in $B_j$, so $5|B_{j-1}|\le4|B_j|$ for $1\le j\le R$. Iterating gives $v\ge(5/4)^R>4(g-2)$, a contradiction.

Under condition 3 select a maximum number $h_F\ge5$ of independent marked edges for each $F\in\mathcal A$. Taking the acyclic subgraph as before gives $d_K(F)\ge h_F$. For each $F$ in $K$,
$$
 |F|\le (k+3)h_F/3 .
$$

For $|F|<k$ this is immediate. If all edges are marked then $|F|\le2h_F+1$. Otherwise there are at most $2h_F$ marked edges and $h_F$ runs of unmarked ones. Each unmarked run has length $t\le(k-3)/3$ since the resulting small-face chain ends with boundary at least $2+3t$ and the boundary stays below $k$ throughout. Here each run has length at most $|F|-2$ because $h_F\ge5$. Combining the three estimates proves the bound. Sum over one component $K$ to obtain
$$
 \sum_{F\in V(K)} |F|\le (k+3)\,2|E(K)|/3
       \le \tfrac{20}{3}(k+3)(g-2).
$$

Here we used $2|E(K)|\le4v+4(g-2)$ and $v\le4(g-2)$. There is a noncontractible simple cycle in $K$. Otherwise all fundamental closed walks would be contractible, lifting all of $K$ to a planar graph, impossible with minimum degree five and no triangles. In each face traversed by this dual cycle replace its segment by the shorter boundary arc between the midpoints of entry and exit edges. The resulting walk is homotopic to the original cycle. Its length is at most half the sum of perimeters of the faces visited. Treating edges as pairs of half-steps and removing backtracks gives a noncontractible primal simple cycle of no greater length. Hence $w\le\tfrac{10}{3}(k+3)(g-2)$, a contradiction. ∎

**Exact powers of two.** Under the same face and dual conditions assume $g\le4$ or condition 2. Perform a triangle expansion inside a small disk at each chosen base vertex. A base cycle of length $s$ passing through $u$ unexpanded vertices gives homotopic cycles of every integer length in $[2s-u,3s-2u]$.

* If $w\ge32$ and at most two vertices in all remain unexpanded, there is a **contractible simple 128-cycle**. In fact use $k=44,\ U=63,\ T=23$. For the shortest medium face $23+3(\lfloor23/2\rfloor-4)=44$. For the shortest large face $2+3\lceil(64-8)/4\rceil=44$. Both left sides are monotone in the face length. The remaining estimates persist and $2w>63$. Thus $44\le s\le63$ with $2s-u\le126$ and $3s-2u\ge128$.
* If $w\ge17$ and at most one vertex remains unexpanded, there is a **contractible simple 64-cycle**. Use $k=22,\ U=32,\ T=14$. The corresponding checks give $14+3(7-4)=23$ and $2+3\lceil(33-8)/4\rceil=23$. Rerouting through four disk attachments also gives $3(33)/4+2\ge22$. Thus $22\le s\le32$ and $2s-u\le64\le3s-2u$.
* With $r$ unexpanded vertices in all, every integer $\max(120,28r+112)\le L<4w$ is attainable as a contractible simple cycle length. Take $k=\lceil(L+2r)/3\rceil\ge40$. Then $2U\le(14L+28r+112)/15\le L$, in particular $U<2w$. The theorem gives $s\in[k,U]$ with $2s-u\le L\le3s-2u$. For arbitrary genus this also works with the primal edge-width assumption of condition 3 at the corresponding $k$.

These statements use the given surface embedding and have written proofs.

## A logarithmic dependence on genus using only primal edge-width

There is a fourth sufficient condition for the theorem. For $g>4$, $k\ge40$ put
$$
 R'=1+\left\lceil\log_{44/43}(20g)\right\rceil.
$$

If $w>60k(2R'+1)$ then $Y$ has a contractible simple cycle of length in $[k,\lceil7k/5\rceil+2]$. This uses only the primal edge-width and already implies $2w>U$. Thus the expansion consequences using the interval theorem also hold when this condition is met at the corresponding $k$.

Suppose the desired cycle is absent. As for condition 3 choose a maximum independent set of marked edges of size $h_F$ on each long face $F\in\mathcal A$. A component $K$ of the acyclic directed subgraph, ignoring orientations, is simple and triangle-free with $d_K(F)\ge h_F\ge5$ at each vertex. As above,
$$
 N=2|E(K)|\le20(g-2).
$$

Truncate every vertex of $K$ on the surface, replacing the vertex for $F$ by a $d_K(F)$-cycle and reconnecting its incident edges to distinct vertices of that cycle in the original rotation order. The embedded graph $P$ obtained is simple cubic with $N$ vertices. Each simple cycle of $P$ using edges between distinct vertex cycles gives a nonempty closed trail without repeated edges in $K$ after contraction of the vertex cycles. A closed trail contains a simple cycle, and $K$ is triangle-free, so at least four joining edges occur. Consecutive joining edges are separated by at least one further step within the intermediate vertex cycle. Thus every simple cycle in $P$ shorter than eight is itself a vertex cycle of length five, six or seven, and these cycles are pairwise vertex-disjoint.

Consequently every planar subgraph $B$ of $P$ satisfies
$$
 |E(B)|\le\tfrac{43}{30}|V(B)|.
$$

Take any plane embedding of a 2-connected block of at least three vertices which is not itself a cycle. Every face boundary is a simple cycle. The same cycle cannot bound two faces since the block would then be that cycle. Thus faces shorter than eight are vertex-disjoint, at most $v/5$ in number, each falling short of eight by at most three. If the block has $v,e,f$ vertices, edges and faces, then $8f\le2e+3v/5$. Euler's formula gives $e\le43v/30-8/3\le43(v-1)/30$. Cycle blocks have length at least five, and single-edge blocks also satisfy the latter bound. Adding over the blocks gives the planar subgraph estimate, counting isolated vertices directly.

To control how far one truncation step travels in the original graph, mark two kinds of midpoints on the perimeter of each $F\in V(K)$. Mark those of the original $h_F$ chosen marked edges and those of the primal edges crossed by all $d_K(F)$ incident dual edges of $K$. Count coincidences only once. Over all these faces the total number of recorded midpoints is at most
$$
 \sum_{F\in V(K)}(h_F+d_K(F))\le 2N.
$$

Successive recorded midpoints on a face are at peripheral distance at most $k$ along the intervening arc. This is clear for $|F|<k$. If $|F|\ge k$, the maximum independent set of marked edges is also inclusion-maximal. Thus any unchosen marked edge is adjacent to a chosen one. Between successive chosen edges, apart from the two edges immediately next to them, there can only be a run of unmarked edges. When nonempty it has length at most $(k-3)/3$ by the small-face chain count. Including the two end half-edges and the two possible neighboring marked edges, this arc has length at most $(k-3)/3+3\le k$. Recording the additional incident midpoints of $K$ only shortens the arcs.

Each edge of a vertex cycle of $P$ corresponds to the peripheral arc in the original face from one incident midpoint of $K$ to the next. Charge it the number of successive recorded midpoint gaps traversed. The sum of these counts over all vertex-cycle edges is the number of recorded midpoints above, at most $2N$. Delete edges of vertex cycles charged more than sixty, at most $N/30$ edges. The remaining graph has $N$ vertices and at least $(3/2-1/30)N=44N/30$ edges. Take a nonempty subgraph $Q$ maximizing the edge-to-vertex ratio $a$, so $a\ge44/30$. For each $S\subseteq V(Q)$ at least $a|S|$ distinct edges meet $S$ since otherwise deleting $S$ increases the ratio. For $S=V(Q)$ this is equality.

There is a noncontractible simple cycle in $Q$ of length at most $2R'+1$. Otherwise take any root. For each $j\le R'$ every fundamental cycle of a breadth-first tree in the induced radius-$j$ ball $B_j$ is contractible. As before the entire ball lifts injectively to the sphere or plane. All edges meeting $B_{j-1}$ lie in $B_j$. By the planar subgraph estimate,
$$
 \tfrac{44}{30}|B_{j-1}|\le |E(B_j)|\le\tfrac{43}{30}|B_j| .
$$

Iteration gives $|B_{R'}|\ge(44/43)^{R'}>20(g-2)$, exceeding the order of $P$.

Along this noncontractible cycle move each incidence vertex of the truncation from inside its original face to the corresponding primal edge midpoint. An edge joining two faces contracts to their common midpoint. A step along one vertex cycle follows its corresponding primal face boundary arc instead. Each original face is a disk, so the original curve segments and replacement arcs are homotopic with fixed endpoints inside it. These local homotopies combine into a homotopy of the entire closed curve. Each retained vertex-cycle edge crosses at most sixty gaps of at most $k$ steps each. Thus the original graph has a noncontractible closed walk of length at most $60k(2R'+1)$. Treat midpoints as subdivision vertices, remove backtracks and split at repeated vertices to obtain a noncontractible simple cycle no longer than this walk. The two half-edges at each subdivision midpoint combine into one original edge. Hence $w\le60k(2R'+1)$, contradicting the hypothesis.
