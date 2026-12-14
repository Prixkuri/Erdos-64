# An exact power of two as the total length of a cycle family at minimum degree three

[中文原文](dyadic-cycle-packings.zh.md) · [Catalogue](../library.en.md#n029) · [Lean scope](../lean.en.md)

> Partial Lean coverage. Only the identified statements are formalized.

All graphs are finite, undirected and simple. The total length of a family of simple cycles is the sum of their edge counts. We give results at two scales. The first holds at every order. The second also fills an interval with subfamily totals of a single family of short cycles. Neither assumes the Erdős–Gyárfás conjecture. Lean covers the first part. The second is a written proof.

## 1. Prescribing the total at the scale of the cycle-space dimension

**Theorem.** Let $G$ be connected with minimum degree at least three, and put $r=|E|-|V|+1$. Let $P$ be the power of two with $P<r\le 2P$. For every prescribed edge $e$, there is a family of pairwise edge-disjoint simple cycles in $G-e$ of total length $P$ or $2P$. For cubic graphs the same cycles are also vertex-disjoint. In a disconnected graph one can work in any component.

Write $m=|E|,n=|V|$ and let $o$ count the odd-degree vertices. An even edge set uses an even number of edges at every vertex. It has size at most $U=m-o/2$, since every odd-degree vertex misses at least one incident edge. As $d+(d\bmod 2)\ge4$ for $d\ge3$, we have

$$U\le 2r-2.$$

Let $s=r-P\ge1$. First delete exactly $s$ edges, retaining cycle-space dimension at least $P$ and reducing the size bound for even edge sets to strictly below $3P$. If $e$ is not a bridge, take a spanning tree avoiding $e$. The symmetric difference of all $r$ fundamental cycles is even and contains every nontree edge, so has size at least $r$ and contains $e$. Concatenate the Euler tours of its nontrivial components as an edge list, beginning the first tour at $e$. Delete the first $s$ edges of the list. If $e$ is a bridge use any spanning tree and the same prefix rule. A bridge is already absent from every even edge set.

The deleted edges comprise complete Euler tours and at most one partial trail, giving at most two odd-degree vertices. The remaining graph $H$ keeps all vertices and has at least $o-2$ odd-degree vertices. Each edge deletion drops cycle-space dimension by at most one, hence $r(H)\ge P$. The size of any even edge set of $H$ is at most

$$m-s-(o-2)/2\le 2r-2-(r-P)+1=r+P-1<3P.$$

Choose a binary basis of the cycle space of $H$ with $r(H)$ independent Boolean coordinates. Each edge indicator is a linear form in them. Write $E_j$ for the elementary symmetric polynomial of degree $j$ in the indicators. For an edge set of size $w$, $E_{2^i}=\binom{w}{2^i}\bmod2$ equals bit $i$ of $w$, also immediate from $(1+X)^w=\prod_{i:\,w_i=1}(1+X^{2^i})$. Thus

$$F=\prod_{0\le i<\log_2 P}(1+E_{2^i})$$

detects exactly the even edge sets whose sizes are divisible by $P$. Its degree is at most $P-1<r(H)$, so its sum on the Boolean cube vanishes because each monomial omits some variable. Since $F(0)=1$, a nonzero even edge set also passes. Its size is $P$ or $2P$. Decompose it into edge-disjoint simple cycles. In a simple graph a nonempty even edge set cannot consist of just two edges. In a cubic graph its nonisolated vertices have selected degree exactly two, so every nontrivial component is itself a simple cycle. ∎

Lean verifies the prescribed-edge version at arbitrary order directly from the graph hypotheses in [exists_dyadic_cycle_family_avoiding_edge](../../lean/Erdos64/CycleDeletion.lean). Vertex disjointness in the cubic case follows from [vertex_disjoint_of_cycle_family](../../lean/Erdos64/EvenCyclePartition.lean).

## 2. A full interval of even subfamily totals from one family of short cycles

For a graph $G$ of order $n$ and minimum degree at least three, set

$$R=\lceil\log_{1+1/512}(6n)\rceil+1,\qquad L=4R+2.$$

For edge disjointness take $D=1$, and for vertex disjointness take $D=\Delta(G)$. Put $B=\lfloor n/(64D)\rfloor$. If $B\ge 8L^3$, there is a family of simple cycles of the requested disjointness, each of length at most $L$, such that

* every even $t\in[2L^2,B/2]$ is the exact total of some subfamily,
* some subfamily of at most $3L$ cycles has total exactly a power of two at most $2L^2$.

Thus for all sufficiently large $n$, minimum degree alone gives a power-of-two total with $O(\log n)$ edge-disjoint cycles. The vertex-disjoint version applies, for instance, with fixed maximum degree and sufficiently large order. The constants make the order of choices explicit.

**Short cycles remaining after deletions.** Choose three edges at each vertex and let $G_0$ be their union with at most $3n$ edges. Give each vertex the fixed weight of its degree in $G_0$. After deleting at most $B$ edges, or at most $B$ vertices in the vertex-disjoint case, the remainder still has simple cycles of length at most $L$ whose lengths have gcd one or two.

To see this let $\Phi(J)=\sum_v(3-d_J(v))_+$ be the positive degree deficit. After edge deletion the deficit is at most $2B$, and after vertex deletion at most $\Delta(G)B$. Both bounds are at most $n/32$, with at least $63n/64$ vertices remaining. Grow a breadth-first ball from any remaining vertex. As soon as the next layer has total weight at most $1/512$ of the ball's weight, remove the ball and continue partitioning. Total weight is at most $6n$, so the radius is at most $R$. The edges leaving each ball in the current graph number at most the weight of the next layer, so there are at most $6n/512$ edges between balls. Cutting them gives total internal deficit at most $n/32+12n/512$.

Every connected simple graph $K$ with no chorded cycle satisfies $\Phi(K)\ge |K|/6+2$. Here is the count. In a chordless 2-connected noncycle block the vertices of degree at least three induce a forest with at least two components, by Plummer's structure theorem. With $h$ high-degree and $l$ bivalent vertices, $3h\le2(h-2)+2l$, giving $l\ge(|K|+4)/3\ge |K|/6+2$ for such a block. A cycle also satisfies the weaker bound. In a bridgeless component with $a$ blocks the block-cut tree has at most $2(a-1)$ incidences between cut vertices and blocks. The constant terms from the blocks absorb these. Isolates left by bridge deletion satisfy the weaker bound as well. Restoring each bridge loses at most two deficit units, proving the connected case. Since the total deficit of our balls is strictly below one sixth of the remaining order, some ball contains a chorded simple cycle. [Plummer's theorem and proof, Theorem 2.9](https://eprints.whiterose.ac.uk/id/eprint/78859/1/propeller-free-journal.pdf#page=7)

Within this ball all cycle lengths up to $L$ have the same gcd as all cycle lengths together. Here is a direct breadth-first proof. Let $g$ be the gcd of the short cycle lengths. Each fundamental cycle for a spanning tree of depth at most $R$ has length at most $2R+1$. The symmetric difference of two distinct fundamental cycles decomposes into simple cycles of total length at most $4R+2$. Thus twice their common edge count is divisible by $g$. For two or more distinct fundamental cycles the common edges are precisely the intersection of their tree paths. If the common segment is nonempty, label directions of continuation at either end, using private labels for paths terminating there. Neither end has constant labels or the common segment would extend. Two paths must differ in both labels. Otherwise any two ordered pairs with different first labels have the same second label, forcing all second labels to agree. Those two paths meet exactly on the common segment. Thus twice the size of any intersection of at least two fundamental cycles is divisible by $g$. Write any simple cycle as a symmetric difference of fundamental cycles. Expanding the indicator that each edge occurs an odd number of times gives coefficient $(-2)^{j-1}$ on a $j$-fold intersection, hence the length is divisible by $g$. A chord splits a cycle into two whose lengths sum to the original length plus two, so $g\mid2$. This proves the post-deletion assertion. [Full breadth-first lemma](bipartite-boundary-codes.en.md)

**Filling residues and then extending the interval.** Remove each chosen cycle's edges for edge disjointness or its vertices for vertex disjointness. A cycle of length $j$ costs exactly $j$ units of budget in either case. By the assertion above take $3L^2$ disjoint short cycles at a cost at most $3L^3$. Some length $d\in[3,L]$ occurs at least $3L$ times. Keep just $3L$ cycles of this length and restore everything else removed.

Choose additional short cycles to generate residues modulo $d$. Initially the set of subfamily sums is $A=\{0\}\subseteq\mathbb Z/d\mathbb Z$. Its translation stabilizer $H=\{h:A+h=A\}$ is a subgroup. While its index $s$ exceeds two, after removing the occupied part there is still a short cycle of length $j\notin H$. Otherwise every available short length would be divisible by $s$, contrary to gcd at most two. Take it and replace $A$ by $A\cup(A+j)$, strictly enlarging the sumset. After at most $d-1$ additional choices, $H$ has index one or two. Now $0\in A$ implies $H\subseteq A$, so every even residue modulo $d$ is represented at actual length at most $(d-1)L$. The budget used in this stage is at most $3Ld+(d-1)L<4L^2$.

Every even $t\in[dL,3dL]$ is attainable by taking the representative congruent to $t$ and adding an appropriate number of the $d$-cycles. In particular the least power of two at least $dL$ is at most $2dL$ and needs at most $(d-1)+2L\le3L$ cycles. The total is at most $2L^2$.

Continue choosing disjoint short cycles until the budget used first exceeds $B$. The deletion hypothesis holds before each choice. Group new even cycles singly and new odd cycles in pairs, leaving at most one unused. Each group contributes a positive even number at most $2L$ and their sum exceeds $B-4L^2-L$. The preceding interval of even numbers $[dL,3dL]$ is wide enough for every increment. Including or skipping whole groups therefore extends it while retaining every previous even value. The upper end reaches at least $B/2$ and the lower end is at most $2L^2$. All cycles come from the same disjoint family. ∎

Both proofs allow the edge set attaining the target to have several components. Even for vertex-disjoint cycles, connecting them into one simple cycle requires fresh control of linking paths, deleted arcs and intersections.
