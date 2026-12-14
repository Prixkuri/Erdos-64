# Seven- and fifteen-vertex substitutions on arbitrary bases

[中文原文](constructions.zh.md) · [Catalogue](../library.en.md#n014) · [Lean scope](../lean.en.md) · [Computations](../../computations)

> Partial Lean coverage. Only the identified statements are formalized.

[Lean native checks](../../lean/Erdos64/SpliceCertificate.lean#L194) cover specified base and block data. The cycle-selection argument for arbitrary bases is written. A [bipartite reduction theorem](../../lean/Erdos64/BipartiteCore.lean#L167) is formalized, separately from the particular operations and support classifications below.

## Proposition

Let $B$ be a nonempty finite simple cubic graph. Replace each vertex by either the seven-vertex piece $H_7$ or the fifteen-vertex piece $H_{15}$ of the accompanying 370-vertex certificate, assigning its incident edges bijectively to the three ports in any order. The resulting graph contains a simple power cycle. The base order, girth, bridges, proportions of pieces and port orientations are arbitrary. The proposition covers only graphs admitting this decomposition.

## Local path lengths

Enumerating simple paths between ports in the supplied edge lists gives the table below. Intervals contain every integer including the endpoints. The distinguished port in the standard labeling is $u$. Including one cross edge with the internal path, put $a=1+\min |P|$ for the minimum contribution, $b=1+\max |P|$ for the maximum, and $w=b-2a$ for the weight.

| Piece | Port pair | Internal length | $a$ | $b$ | $w$ |
|---|---|---:|---:|---:|---:|
| $H_7$ | $uv,uw$ | 2 to 6 | 3 | 7 | 1 |
| $H_7$ | $vw$ | 3 to 6 | 4 | 7 | −1 |
| $H_{15}$ | $uv,uw$ | 3 to 14 | 4 | 15 | 7 |
| $H_{15}$ | $vw$ | 5 to 14 | 6 | 15 | 3 |

On a simple base cycle $C$ the internal paths in distinct pieces can be chosen independently. Thus the simple expansions realize exactly the integer lengths $L\le j\le U$ with $L=\sum_C a$, $U=\sum_C b$. A nonnegative weight sum gives $U\ge2L$, so take $j=2^{\lceil\log_2 L\rceil}$. This uses [Garcia's window lemma, Lemma 3.2](https://arxiv.org/abs/2609.04686). The further step needed here is to choose a base cycle of nonnegative weight.

## Choosing the cycle

It suffices to consider a connected base. For a bridgeless base take $D=B$. Otherwise delete all bridges and contract the remaining components, obtaining a tree. Take a component $D$ corresponding to a leaf. It has exactly one edge to the exterior. A singleton component cannot be a leaf because a single vertex of a cubic graph has three incident edges. Thus $D$ is connected and bridgeless, with one vertex of degree two and the rest of degree three. By simplicity, $m=|V(D)|\ge3$.

Choose a uniform even edge set $F$ in the binary cycle space of $D$, so each vertex has even selected degree. As $D$ is subcubic, $F$ is a union of vertex-disjoint simple cycles, possibly empty.

At a cubic vertex $v$ the four local states are empty and the three possible pairs of edges. They are equiprobable. A bridgeless connected subcubic graph has no cut vertex, since after its deletion some component would have just one edge back to that vertex, a bridge. Thus for any two neighbors of $v$ a simple path in $D-v$ joins them, giving a simple cycle using the prescribed pair. The local projection is a surjective linear map onto the four even states, whose fibers have equal size. At a degree-two vertex both empty and nonempty states have probability one half because the vertex lies on a simple cycle.

Give the empty state weight zero and a nonempty state its table weight $w$. The expected contribution at each cubic vertex is at least $(1+1-1)/4=1/4$. The only possible bivalent vertex contributes at least $-1/2$ in expectation. Thus the total expectation is positive in a bridgeless base and at least $(m-1)/4-1/2\ge0$ in a base with bridges. Nonempty even edge sets occur. If every simple cycle had negative weight, every nonempty even edge set would have negative weight and the empty set zero, giving strictly negative expectation. This contradiction supplies a nonnegative-weight simple cycle and proves the proposition.

## Scope and a testable extension

Garcia's symmetric piece $H'_7$ has internal path lengths two through six for every pair of ports, so all three weights are one. The averaging proof allows this version at any of the seven-vertex positions. See [Garcia, Section 6](https://arxiv.org/html/2609.04686v1#S6).

For a bridgeless cubic base this also gives a mixed criterion. Allow triangles at some vertices or retain the original single vertices. For both choices each pair of ports has $w=-1$ (the contribution ranges from two to three for a triangle and is one for a single vertex). Write $n_1,n_3,n_7,n_{15}$ for the counts of these four choices. If

$$
n_7+17n_{15}\ge3(n_1+n_3),
$$

the expected total weight is nonnegative, again forcing a power cycle. Strict failure of the inequality is only a necessary condition for a counterexample. In particular, starting from the 370-vertex construction, changing just the base and the two piece types cannot give a full counterexample. The criterion also screens mixtures with other pieces. This proof supplies no uniform constant bound on the exponent forced.

Exoo gave the concrete substitution and Garcia gave the full window algorithm. The exclusion for every base here follows by averaging even edge sets. No priority claim is made. [Exoo 2014](https://arxiv.org/abs/1403.5636) · [Garcia 2026](https://arxiv.org/abs/2609.04686)

## Two exceptional vertices in a bipartite graph suffice to produce a genuine counterexample

Let $H$ be a finite connected simple bipartite graph with two distinct degree-two vertices $s,t$ and all other degrees at least three. If $H$ has no power cycle, one can construct a counterexample to the original conjecture.

- If $s,t$ are on the same side, add $st$. They were nonadjacent, and each new cycle consists of the new edge and an even $s,t$ path in the original graph, hence is odd.
- If they are on opposite sides and nonadjacent, identify them as $z$. Opposite-side vertices have no common neighbor in a bipartite graph, so the result is simple and $d(z)=4$. Every simple cycle through $z$ corresponds to an original simple cycle or a simple $s,t$ path, the latter of odd length.
- If adjacent, delete $st$ and then identify $s,t$ as $z$. Now $d(z)=2$ and all other degrees are unchanged. The cycle parity analysis is the same as in the previous case. Take two disjoint copies and identify their copies of $z$. The new vertex has degree four and every simple cycle stays within a copy.

Each operation gives a simple graph of minimum degree at least three without a power cycle. One can also use three copies in a ring, connecting them with three edges for same-side ports and successively identifying the ports of consecutive copies for opposite-side ports. Each simple cycle crossing between pieces visits all three copies and has odd length.

In particular if just two vertices have degree two and all others are cubic, the two ports must be on opposite sides. If the class sizes are $p,q$ and the first has $r$ bivalent vertices, counting edges gives $3(p-q)=2r-2$, hence $r=1$. This gives a test on cubic bipartite graphs. If all power cycles use one edge, deleting that edge gives the desired piece. If deletion disconnects the graph, each component has just one bivalent vertex, which can be identified across two identical copies of that component. No such example was found here. Ducoffe and Dumitru give an equivalence for one low-degree vertex in Theorem 4.2 and suggest considering more such vertices in [Section 4.1](https://arxiv.org/html/2609.28594v1#S4.SS1).

When all nonports are cubic, a smallest bipartite piece can even be required to have nonadjacent ports. If adjacent, delete both ports. Their other neighbors lie on opposite sides and become the two new bivalent vertices. All other vertices remain cubic. If the remainder is disconnected, every component must contain a new port, since only those two vertices could reach the deleted pair and the input was connected. But a bipartite graph with just one bivalent vertex and all others cubic cannot exist, since the two degree sums would differ modulo three. Thus the remainder is connected, and all its cycles are original cycles. Repeatedly deleting adjacent ports terminates in a smaller graph with the same degree conditions. A smallest candidate therefore has nonadjacent ports. Identifying them gives a counterexample with just one vertex of degree four and all others cubic.

### Three degree-two vertices

If $H$ is bipartite with exactly three degree-two vertices and all other degrees at least three, choose two of the three on the same side and join them. Every simple cycle using the new edge is odd since removing it gives a bipartite path between vertices on the same side. If $H$ has no power cycle, the result still has none and has just one bivalent vertex. Identifying that vertex in two copies gives a counterexample. If the nonports were all cubic, bridging the two copies at the bivalent vertices instead gives a cubic counterexample.

With all other vertices cubic, counting edges on both sides puts all three ports on the same side. If that side has $m$ vertices, the other has $m-1$. Regarding the latter as triples of neighbors gives the incidence graph of a 3-uniform hypergraph. A counterexample needs no further conditions on shortest or longest paths between ports or their orientations. An equivalent search asks for a cubic bipartite graph with one vertex whose deletion destroys all power cycles. A disconnected remainder may be handled componentwise, while a connected cubic bipartite graph has neither bridges nor cut vertices. Conversely adding one vertex adjacent to the three same-side ports completes the piece to a cubic bipartite graph.

`search-bipartite-poles.mjs` uses this representation for finite search. Given a bound $m$ on the point-side order, number the three ports in advance, then specify the remaining triples point by point, numbering internal points in order of first discovery by triples. When adding $\{p,q,r\}$, reject it if two of its points already have a simple path of length $2^k-2$, since the two edges through the new triple would give a $2^k$-cycle. Tranquilli also uses this representation in a search with both sides fully cubic. See [Tranquilli, Section 3](https://arxiv.org/html/2608.02675v1#S3).

## Detecting the two seven-vertex pieces by small supports

Let $G$ be cubic with no 4- or 8-cycle, and let $A$ be its adjacency matrix over the binary field. For a marked set $S$, $A\mathbf 1_S$ marks vertices with an odd number of neighbors in $S$. The following conditions recognize the symmetric and ordinary pieces respectively.

**Zero syndrome, support of size four.** If $A\mathbf1_S=0$, every vertex of $S$ has zero or two neighbors in $S$. A nonempty solution of weight two is impossible, since the two vertices would be nonadjacent with the same three neighbors, giving a 4-cycle. At weight four the induced subgraph is four isolated vertices or a triangle and an isolated vertex. If all are isolated, project each exterior vertex meeting two selected vertices to an edge pairing those two. The graph on the four vertices is simple by absence of a 4-cycle, and cubic, hence $K_4$. A 4-cycle there lifts to an 8-cycle in the original graph, a contradiction. For a triangle $abc$ and isolated $w$, all three neighbors of $w$ must also join a triangle vertex, and each triangle vertex has only one spare incidence. Thus three exterior vertices $p_a,p_b,p_c$ join $w$ to the respective triangle vertices. This is the symmetric piece $H'_7$. No two $p$ vertices are adjacent, since their corresponding triangle vertices would complete a 4-cycle. The three ports have distinct exterior neighbors, since otherwise there is a 4-cycle via $w$. Conversely selecting the triangle vertices and $w$ in such a piece gives a four-vertex zero syndrome.

**Unit syndrome, support of size five.** If $A\mathbf1_S=e_j$, the identity $\mathbf1_S^{\mathsf T}A\mathbf1_S=0$ gives $j\notin S$. Again all internal degrees in $G[S]$ are zero or two. For $|S|=5$ it is independent, a triangle plus two isolated vertices, or a 5-cycle.

- In the independent case pair selected neighbors at each exterior vertex, leaving just one unpaired incidence at $j$. The resulting simple graph on five vertices has degrees $2,3,3,3,3$. It has $1+4\binom32=13$ paths of length two, more than the $\binom52=10$ unordered endpoint pairs, forcing a 4-cycle. Distinct pairing edges come from distinct exterior vertices, so this lifts to an 8-cycle, a contradiction.
- For a triangle $abc$ and isolated $d,e$, no exterior vertex meets two triangle vertices, since this would give a 4-cycle. At most one exterior vertex meets both $d,e$. If $j$ has three selected neighbors they are $d,e$ and a triangle vertex. The other two triangle vertices have just one exterior edge each, while $d,e$ need four more incidences, an impossibility. If $j$ meets only one selected vertex, covering the six incidences of $d,e$ requires one exterior pair $\{d,e\}$, one singleton on an isolate, and three pairs between an isolate and a triangle vertex, the maximum number the triangle can supply. Each isolate pairs with at least one triangle vertex. Choose two triangle vertices paired to different isolates and join them in two steps through the third triangle vertex. Together with the two-edge pairing paths at both ends and the two-edge path between $d,e$, this gives an 8-cycle.
- In a 5-cycle two vertices separated by one vertex already have a common neighbor and cannot share an exterior neighbor. Thus no exterior vertex meets three selected vertices and $j$ meets just the unpaired cycle vertex. The other four vertices pair along two disjoint cycle edges, each forming a triangular ear through an exterior vertex. The two ear tips and the unpaired cycle vertex are the three ports of $H_7$. An extra edge between ports gives a 4-cycle, since each pair already has an internal path of length three. A common exterior neighbor gives an 8-cycle via a path of length six. Thus this is an induced piece with three distinct exterior neighbors. Conversely the 5-cycle carrying the two triangular ears in the ordinary $H_7$ gives a unit syndrome on support of size five.

For example, the binary adjacency matrix of the 370-vertex certificate is invertible. Exactly 50 of the unique preimages of its 370 unit vectors have support of size five. The construction uses ten $H_7$ directly and twenty $H_{15}$ each containing two $H_7$. The independent small-support enumerator `unit-support.mjs` considers supports inducing cycles and isolated vertices, and groups adjacent to one, two or three support vertices. It does not assume that a partial graph extends to a cubic graph.

**Programs and inputs**
[`search-bipartite-poles.mjs`](../../computations/search-bipartite-poles.mjs) · [`unit-support.mjs`](../../computations/unit-support.mjs)
