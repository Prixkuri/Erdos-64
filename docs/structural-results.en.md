# Further structural results

[中文](structural-results.zh.md) · [Earlier results](results.en.md)

These are written arguments from the November 29 stage. The edge-avoidance and planar conclusions use the indicated external theorems as inputs. None of the conclusions on this page has an end-to-end Lean proof in this repository. All paths and cycles below are simple unless specified otherwise.

## An edge that the cycle must avoid

Let $F$ be a nonempty finite simple graph of minimum degree at least three. Fix any edge $ab$ and put $H=F-ab$. Under each hypothesis in the table, $H$ contains a cycle of one of the stated lengths.

| Hypothesis | Cycle lengths |
| --- | --- |
| $F$ has treewidth at most four | $4,8,16,32$ |
| $F$ has treewidth at most five and $H$ is triangle-free | $4,8,16$ |
| $F$ is cubic and planar | $4,8,16,32$ |
| $F$ is planar and $H$ lacks cycles of at least one of the lengths $3,5,6$ | $4,8,16$ |

**Proof.** Arrange 33 copies of $H$ in a ring, joining $b_i$ to $a_{i+1}$ cyclically. Every vertex recovers its degree in $F$. A cycle crosses the boundary of any one copy an even number of times. If it uses one joining edge, it must therefore use all 33. Every cycle of length at most 32 is contained in a single copy, so the ring inherits every required short-cycle exclusion.

To control treewidth, start with a 66-cycle, glue a copy of $F$ to each alternating edge along $ab$, then delete the shared edges. The two tree decompositions at each gluing have bags containing both ends of the shared edge. Joining these bags preserves the larger width. The width is at most $\max(2,\operatorname{tw}(F))$. For planarity, embed $ab$ on the outer face of each copy and carry out the gluings in disjoint disks. Apply the relevant whole-graph theorem to the ring. Its short cycle lies in a copy of $H$. This also works when $ab$ is a bridge. [Treewidth theorems](https://github.com/feixing-Aemeath/erdos-gyarfas-lean4/tree/c13e1fc801b9072482623ad14e53d91e13b2a0e6) · [Planar theorems](https://github.com/lollipoll/erdos-gyarfas/tree/6f21787967fc25b6487931eac7bc7560bc0c5603/paper1_planar)

## Reconnecting a hexagon

Let a hexagon have vertices $x_0,\ldots,x_5$ and one spoke $x_it_i$ at each vertex, with six distinct exterior endpoints in a graph $H$ disjoint from the hexagon. Choose $2r$ spokes, with $1\le r\le3$. On their indices in circular order, the two alternating choices of intervening arcs give pairings $Q_j$ and total arc lengths $D_j$. For each exterior pairing $P$, let $T_H(P)$ be the set of total lengths of systems of vertex-disjoint paths realizing all pairs at once. The lengths of cycles using precisely the selected spokes are

$$
\bigcup_{P}\ \bigcup_{j:\,P\cup Q_j\ {\rm connected}}
       \{L+2r+D_j:L\in T_H(P)\}.
$$

The union of pairings is a multigraph, so a pair of parallel edges counts as connected on two vertices. To prove the formula, cut a cycle at the spokes. The selected arcs must alternate, since each used hexagon vertex incident with a spoke needs exactly one arc edge there. The outside pieces realize $P$ simultaneously. Conversely, gluing gives a single simple cycle exactly when the pairing union is connected. Two arcs with the same endpoints can have different lengths, so both choices are retained even for $r=1$.

In a completion that pairs outside endpoints by new edges, a cycle using $r$ new edges and the same outside paths has length $L+r$. Replacing the matching edges by spokes and arcs adds $r+D_j$, between $2r$ and $6$. Thus if the completed cycle has power-of-two length at least eight, every valid lift that keeps its entire exterior path system lies strictly between that power and the next. A proof for general exteriors still needs control of alternative path lengths. [Six-port reduction and its precise hypotheses](https://github.com/lefttosolve2/open-math-agents/blob/e49feeddf7464697a80f4ee31e0d65ff17997214/reductions/Erdos64.erdos_64.R1.H1.R1.H1.R1.H2.R3.lean)

## Switching arcs on many pentagons

In a finite simple 3-connected cubic graph with $m\ge1$ disjoint induced pentagons, a single cycle can visit a selected family of size

$$
k=\Omega\!\left(\frac{\log(2+m)}{\log(2+\log(2+m))}\right)
$$

with a single entry and exit at each selected pentagon. The argument greedily separates the pentagons, contracts the selected ones to marked vertices, and studies the SPQR decomposition of the resulting 2-connected graph. Each separating pair contains a mark. A cycle through private vertices of two distant end pieces contains the separating pairs along their tree path. In each rigid piece the marked-edge cycle bound controls the number of marks in terms of the maximum number on one cycle. Together the bounds on branching and diameter give $\log(2+m)=O(k\log(2+k))$. [Marked-edge cycle bound, Theorem 3](https://eccc.weizmann.ac.il/report/2006/156/download/)

The length calculation after contraction is exact. Suppose the quotient cycle has length $q$. At $a$ visits the entry and exit are adjacent on their pentagon, and at $b$ visits they have distance two. The two arc lengths are respectively $(1,4)$ and $(2,3)$. Disjointness and the single visit to each pentagon make every choice independent. The lengths obtained are precisely

$$q+a+2b+3i+j,\qquad 0\le i\le a,\quad 0\le j\le b.$$

There is an arithmetic progression of at least $1+\lceil(a+b)/2\rceil$ terms, of step one or three. Its position relative to the next power of two is an additional constraint.

## Matching, separation and planar consequences

- **A prescribed matching edge.** Suppose $G$ is simple, cubic and 3-edge-connected, and every 3-edge cut has a singleton shore. Let $C$ be an induced pentagon whose five outside neighbors are distinct. If no perfect matching meets $E(C)$ in precisely a prescribed edge $e$, then either deleting at most one edge of $G-V(C)$ makes it bipartite, or a connected set $D$ disjoint from $C$ has a five-edge boundary and $G-V(C)-D$ is bipartite. In the latter case an acyclic $D$ has three vertices. To see the obstruction, prescribe $e$ and the three outgoing matching edges at the remaining vertices. After deletion of their eight endpoints, a Tutte obstruction $S$ leaves at least $|S|+2$ odd components. Their total boundary is at most $3|S|+8$. Each nonsingleton odd component needs at least five edges, leaving room for at most one. Counting the remaining internal edges gives the two cases. With edge expansion bounded below and individually realizable allowed choices, one can enforce a choice on a positive fraction of a disjoint family of such pentagons simultaneously. Distinct components of the complementary 2-factor can still contain the resulting four-edge paths.
- **A large side of a separation.** In a graph of minimum degree three with no power-of-two cycle, put $s=|N(D)\setminus D|$ for a nonempty vertex set $D$. A piece consists of a cycle of at most $M$ edges with two distinct exterior endpoints attached at distinct vertices whose two arcs differ by one or two edges. Write $\nu(D)$ for the maximum number of disjoint pieces entirely in $D$, counting their exterior endpoints. The written hitting-set bound gives $(M+2)\nu(D)\ge c|D|-(1-c)s$ for absolute $c>0,M$. Apply that bound in the graph induced by $D$ and its exterior neighbors. A maximal packing together with those $s$ neighbors hits every piece and contains every vertex of degree below three in the induced graph. This locates pieces on a specified side without controlling a single path through them.
- **Planar completions.** Suppose all vertices of a nonempty simple plane graph are cubic except for $t$ degree-two ports on a common face. A cycle of length $4,8,16$ or $32$ is forced for $t\le2$, for $t=3$ at pairwise port distance at least six, for $t=4,5$ at distance at least ten, or for any $t\ge2$ at distance at least sixteen. For one port join two copies by a bridge, and for two use the 33-copy ring. For the remaining cases replace every vertex of a planar regular base by a copy and reconnect the ports in cyclic order. A cycle crossing between copies traverses a closed trail of the base, of length at least its girth $g$, and has length at least $g(d+1)$ for port distance $d$. The dodecahedron, octahedron, icosahedron and two vertices with parallel edges give $g=5,3,3,2$ respectively. In each case the bound exceeds 32, so the planar cubic theorem gives the desired cycle inside one copy. In particular a plane graph with a single vertex of degree four or five and all others cubic has such a cycle. [Planar cubic input](https://github.com/lollipoll/erdos-gyarfas/tree/6f21787967fc25b6487931eac7bc7560bc0c5603/paper1_planar)
- **A degree-six vertex.** In a 3-connected simple plane graph with one degree-six vertex $x$ and all others cubic, assume there are no 4- or 8-cycles. The three splits of $x$ into two nonadjacent degree-three vertices inheriting consecutive triples of edges all have 8-cycles exactly when $x$ has its six neighbors on a 12-cycle at successive gaps $1,3,1,3,1,3$. An 8-cycle in a split projects to a triangle and a pentagon meeting at $x$. The three splits force three facial triangles, and the pentagons force disjoint length-three connections between their three neighbor pairs. They form the stated rim. Conversely, opposite rim arcs of lengths one and three and four spokes give an 8-cycle in each split.
- **Two monochromatic edges.** In a counterexample of minimum order, suppose a two-coloring has at most two monochromatic edges. The written reduction forces two disjoint such edges. One in each color implies equal class sizes. If both are in the same class, that class has one more vertex. The proof counts choices of alternating edges over $\mathbb F_2$ after deleting a vertex. In the equal-size case it gives a spanning 2-factor after any vertex deletion with exactly one odd component. For cubic graphs the degree count and a bipartite neighborhood bound exclude every two-coloring with at most two monochromatic edges.

## Three cofacial ports with unequal distances

Let a nonempty finite simple plane graph $H$ have three degree-two vertices on one face and all other vertices of degree three. Let $d_1\le d_2\le d_3$ be their three pairwise distances, with distance $\infty$ between components. If this triple dominates any of $(2,5,7),(3,4,7),(3,5,6),(1,7,8)$ coordinatewise, then $H$ contains a cycle of length $4,8,16$ or $32$.

**Proof.** Subdivide each face of the icosahedron into $36$ congruent triangles and take the spherical dual $B$, a plane cubic graph with $720$ vertices and $1080$ edges. At every vertex assign the three turns the costs in the chosen triple plus one. The finite certificate below makes the least cycle cost $33$ in each of the four cases. Replace every vertex by a copy of $H$, assigning its three ports to the incident edges according to these costs. Every permutation of three ports can be drawn by rotating or reflecting the disk. A simple cycle using a joining edge projects to a nonempty closed trail in $B$. It visits each base vertex at most once since a repeated visit would use four distinct incident edges. Its length is therefore at least the turn cost of a simple base cycle, hence at least $33$. The planar cubic theorem applied to the replacement graph gives a cycle of one of the four required lengths inside a single copy. [Planar cubic theorem, arbitrary connectivity](https://github.com/lollipoll/erdos-gyarfas/blob/6f21787967fc25b6487931eac7bc7560bc0c5603/paper1_planar/manuscript/planar_eg.tex)

**Finite certificate.** Number the poles of the icosahedron $0,11$ and its two five-vertex rings $a_i=1+i$, $b_i=6+i$, reading subscripts modulo five. For each $i$ use the ordered faces $(0,a_i,a_{i+1}),(a_{i+1},a_i,b_i),(a_{i+1},b_i,b_{i+1}),(11,b_{i+1},b_i)$. On each face let $(i,j)$ represent barycentric coordinates $(6-i-j,i,j)$. In lexicographic order for $0\le i\le5$, $0\le j<6-i$, list the little triangle with vertices $(i,j),(i+1,j),(i,j+1)$, then, if $i+j+2\le6$, the triangle $(i+1,j),(i+1,j+1),(i,j+1)$. Its three dual ports are opposite these three corners, in order. A digit $0,\ldots,5$ selects the corresponding zero-indexed lexicographic permutation of the three costs. Its entry at a port is the cost of the turn **omitting** that port. Repeat the same 36 digits on each face.

| Turn costs | Digits |
| --- | --- |
| $(3,6,8),(4,6,7),(2,8,9)$ | `524125313120255522500111221521543541` |
| $(4,5,8)$ | `455454555201133444021330002130221123` |

If the three costs sum to $s$, assign the half-edge at a port the weight $s-2w$ for its omitted-port cost $w$. The two half-edges used in a turn have combined weight twice its cost. Weight each base edge by the sum at its two ends. All weights are positive. For each edge $uv$, remove it, find the shortest weighted $u,v$ path and add the removed weight. The minimum over the $1080$ edges was $66$ for each assignment. Direct enumeration of all simple cycles with at most $\lfloor32/\min w\rfloor$ edges independently excluded every cost at most $32$. These are finite computational checks.

For the degree-six configuration above this excludes all three splits containing 4- or 8-cycles simultaneously when the original graph avoids $4,8,16,32$. Number the rim from $0$ to $11$ with spokes at $0,1,4,5,8,9$. Any path between distinct interior vertices of the three long rim arcs, with all its edges outside the wheel and its internal vertices off the wheel, has length at least nine. Indeed, for each such pair the wheel supplies paths of lengths $4,5,6,8,9,10,11$, excluding exterior lengths two through eight by closing to an 8- or 16-cycle. An exterior edge would duplicate a rim edge or close a wheel path of length seven. These path lengths can be checked by taking a rim arc or joining two disjoint rim subpaths by two spokes. Delete rim vertices $0,1$ and the spoke to $9$. The three degree-two vertices $9,11,2$ now share a face. The remaining rim is the chain from $2$ to $11$, with spokes at $4,5,8$. It gives pair distances $2,5,7$ in the order $(9,11),(9,2),(11,2)$, and exterior excursions cannot shorten them. The three-port result gives a forbidden cycle in this subgraph. Hence at least one split has shortest power-of-two cycle of length $16$ or $32$.

## Cubic graphs on the real projective plane

For a crossing-free embedding of a nonempty finite simple cubic graph, let $w$ be the minimum length of a noncontractible simple cycle, or $\infty$ if none exists. If $w\ge16$, the graph contains a cycle of length $4,8,16$ or $32$. If $w\ge17$, it has a contractible cycle of one of these lengths.

Lift the graph to its spherical double cover and apply the planar cubic theorem. A simple cycle of length at most $32$ in the lift projects to a contractible cycle of the same length when its projected vertices are distinct. Otherwise cut at two distinct vertices of the cycle with the same image. Since they are different lifts of that image, each projected arc is a noncontractible closed walk. Splitting at repeated vertices and removing backtracks yields a noncontractible simple cycle no longer than the walk. Each arc thus has at least $w$ edges. For $w\ge17$ this is impossible. At $w=16$ both arcs must have length exactly $16$ and each is already a shortest noncontractible simple cycle. [Planar cubic input](https://github.com/lollipoll/erdos-gyarfas/blob/6f21787967fc25b6487931eac7bc7560bc0c5603/paper1_planar/manuscript/planar_eg.tex)
