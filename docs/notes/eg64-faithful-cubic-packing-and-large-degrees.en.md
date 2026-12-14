# How many cycles of prescribed lengths survive contraction of a cubic expansion?

[中文原文](eg64-faithful-cubic-packing-and-large-degrees.zh.md) · [Catalogue](../library.en.md#n132) · [Lean scope](../lean.en.md)

> Written result. No complete Lean proof is claimed.

Let $G$ be a finite simple graph of minimum degree at least three. At each vertex of degree $d$, take a tree with $d$ labeled leaves and all internal degrees three. Delete the labeled leaves and attach each original edge at the former neighbor of the corresponding leaf. This gives a cubic graph $F$. Cubic vertices of $G$ need no change. For any set $\mathcal L\subseteq\{3,4,\ldots\}$ let $\nu_{\mathcal L}$ denote the maximum number of vertex-disjoint simple cycles with lengths in $\mathcal L$. [Tree expansions and the length of a single cycle](eg64-cubic-path-expansions.en.md)

**Theorem.** For every choice of trees and port assignments,

$$
       \nu_{\mathcal L}(G)\ \ge\ \nu_{\mathcal L}(F)
           -\sum_{v\, :\, d_G(v)\ge4}
                  \left\lfloor\frac{d_G(v)-2}{2}\right\rfloor .
$$

Each surviving cycle has the same number of edges in the two graphs. Conversely, with the trees fixed and the attachments free, one can always retain an entire optimal packing of $G$ unchanged in $F$.

Take any qualifying family of disjoint cycles in $F$. Consider the gadget of a degree-$d$ vertex $v$. It has $d-2$ internal vertices. A cycle meeting it in just one vertex uses two external edges there and keeps its length on contraction. Make a separate discard list for each gadget. If some cycle meets the gadget in one vertex, choose one such cycle and discard all others meeting the gadget. Every cycle meeting it uses at least two external edges, so at most $\lfloor d/2\rfloor-1$ are discarded. Otherwise discard all cycles meeting the gadget. Each uses at least two gadget vertices, so at most $\lfloor(d-2)/2\rfloor$ are discarded. The bounds agree. Take the union of the lists. Each surviving cycle uses just one attachment vertex at each gadget it meets, and at most one survivor meets any gadget. Thus the cycles project simultaneously to simple, disjoint cycles of unchanged lengths in the original graph. Conversely, given disjoint cycles of $G$, each vertex is used by at most one. A leaf of the internal tree of its gadget has two incident slots available for the two cycle edges, with the single-vertex case immediate. The assignments are independent at different original vertices.

**Sharpness even for 3-connected graphs with only one vertex of high degree.** For each $d\ge4$ there exists a 3-connected simple graph $G$ with a single degree-$d$ vertex and all other degrees three, having no 4-cycle, yet admitting a path expansion with $\lfloor(d-2)/2\rfloor$ disjoint 4-cycles.

Let $m=\lfloor d/2\rfloor$ and take $m$ triangles meeting only at $v$. Leave one external slot at each of the other two vertices of each triangle, and for odd $d$ one also at $v$. This gives $d$ slots on distinct vertices. For the outer gadget take two cycles on $k=\max(d,5)$ vertices each, join corresponding vertices by $k$ rungs, and subdivide $d$ of the rungs once each. Match the $d$ subdivision vertices to the $d$ slots. Before subdivision the outer gadget had no triangles, and its only 4-cycles were the squares on adjacent rungs and two rim edges. At most one rung remains unsubdivided, so the outer gadget is also free of 4-cycles. A cycle crossing between the gadgets needs at least two matching edges. The subdivision vertices are pairwise nonadjacent and the external slots are used only once each, so no 4-cycle results. The inner gadget has only triangles, proving that $G$ has no 4-cycle.

To check 3-connectivity, delete at most two vertices. Surviving original rim vertices in the outer gadget remain connected. If both deletions are on the same rim, the other rim is intact and the survivors have their own rungs. Otherwise each rim loses at most one vertex and remains connected, and at least one rung survives with both ends and its subdivision vertex, if any. Each surviving subdivision vertex can also reach the rim vertices except possibly when both original ends of its rung have been deleted. Then the inner gadget and all its matching edges are intact, and this vertex reaches a rim through the inner gadget and another subdivision vertex. If $v$ survives, the remainder of the inner gadget is connected. Each deletion of an inner or subdivision vertex breaks at most one matching edge. Two deletions cannot sever all $d$ routes to the rim part. If $v$ is deleted, each remaining triangle lobe originally had two independent matching edges. With at most one further deletion every surviving vertex of the lobe can still reach a rim. Thus the graph stays connected after any two or fewer deletions.

Replace $v$ by a path on $d-2$ vertices and select $\lfloor(d-2)/2\rfloor$ disjoint edges of the path. Assign a different triangle to each selected edge and attach its two spokes at $v$ to the two path vertices of that edge. This immediately gives a 4-cycle. Place the remaining edges in the remaining slots. The resulting 4-cycles are disjoint. The path can be obtained by successive vertex splits with a connecting edge and at least two incident edges in each group, each step [preserving 3-connectivity](eg64-splitting-a-high-vertex.zh.md). This example tests the exact loss for length four alone. The parent graph need not avoid other power lengths.

In particular, with only one vertex of degree four or five and the rest cubic, if any cubic tree expansion has two disjoint power-of-two cycles, at least one projects back at its original length. Their lengths may differ. When the unique high degree is four there is also a direct transfer of counterexamples. Delete any edge incident to that vertex. Only the other endpoint drops to degree two. Join two copies of the resulting graph by a bridge between the degree-two vertices. The graph is cubic and every simple cycle stays in a single copy of a subgraph of the original graph. This turns any such counterexample into a cubic one. If the deleted edge was a bridge, the result may be disconnected and one can take any component. [Closing one degree deficit in the planar case](planar-cubic-completions.zh.md)

## Length-preserving cubic reduction when the unique vertex of degree five or six meets every odd cycle

Let $v$ have degree five or six, all other vertices degree three, and let $G-v$ be bipartite. There is a simple cubic graph on $2(n+1)$ vertices in the degree-five case and $2n$ vertices in the degree-six case in which **every even simple cycle lies unchanged in a copy of a subgraph of $G$**. Hence any such counterexample gives a cubic counterexample, and any applicable length bound for a power-of-two cycle in the resulting cubic graph transfers unchanged. Global minimality of $G$ is unnecessary.

Two-color $G-v$ and let $p,q$ count the neighbors of $v$ in the respective classes $X,Y$. Summing degrees on the two sides of $G-v$ yields $p-q=3(|X|-|Y|)$. For degree five the only possibilities are $(4,1)$ and its reverse. For degree six they are $(6,0),(3,3),(0,6)$. We can thus retain only the edges from $v$ to three neighbors of one color, deleting two edges in the degree-five case and three in the degree-six case. The resulting spanning graph $H$ is bipartite, $v$ is now cubic, and only the other endpoints of the deleted edges have degree two.

For degree five the two deficient vertices have opposite colors. Add a two-edge path between them through a fresh vertex and bridge the two new vertices in two copies of this graph. Any cycle using the new path inside one copy completes it by an odd path in the bipartite graph, giving odd length. For degree six the three deficient vertices have the same color. Add an edge directly between any two of them. Bipartiteness ensures they were nonadjacent and every cycle using this edge also has odd length. Bridge the remaining degree-two vertices of two copies. Both constructions make the graph cubic, and the bridge lies on no cycle. Hence all even cycles come from $H$. In a disconnected result take any component. After choosing $H$ this uses the [bipartite two- and three-port closures](constructions.en.md).

## Exact even cycles avoiding high-degree vertices with few outgoing edges in expanders

Fix $D\ge3$ and $h>0$. There exist $\varepsilon,C,c>0$ such that the following holds for sufficiently large $n$. Let $G$ be a 2-connected simple graph on $n$ vertices of minimum degree at least three, with $|\partial_G A|\ge h|A|$ whenever $A$ has at most half the vertices. Suppose

$$
 |X|\le n/2,\qquad |\partial_G X|\le\varepsilon n,\qquad
 \Delta(G-X)\le D,
$$

After any further deletion of up to $\varepsilon n$ vertices from $G-X$, every even integer in $[C\log^2(2n),cn]$ occurs as the length of a simple cycle. For a unique high-degree vertex $v$ one may take $D=3,X=\{v\}$ and require only $d(v)\le\varepsilon n$, allowing linear growth in the order. Take the least power of two in the interval and repeatedly delete the chosen cycles to get $\Omega_{D,h}(n/\log^2 n)$ disjoint cycles of that common power length, all avoiding $X$.

Write $t=|\partial_G X|$. Expansion gives $|X|\le t/h$. Starting from $G-X$, whenever there is a nonempty set $S$ with $|S|\le n/4$ and fewer than $h|S|/2$ outgoing edges in the current graph, delete it. Write $P$ for the union of these further deletions. As long as $|P|\le n/2$, the original cut satisfies

$$
       h|P|\le |\partial_G P|\le t+h|P|/2.
$$

The first term on the right counts an upper bound on edges back to $X$. Every edge to a surviving vertex is charged to the remaining term when its endpoint in $P$ is deleted. Thus $|P|\le2t/h$. Choose $2\varepsilon/h<1/4$. Each step adds at most $n/4$ vertices, so induction ensures that the half-order limit is never exceeded. The remaining induced graph $J=G-(X\cup P)$ has $m\ge n-3t/h\ge n/2$ vertices.

Let $A\subseteq V(J)$ have $|A|\le m/2$. For $|A|\le n/4$ the stopping condition gives $|\partial_J A|\ge h|A|/2$. Otherwise removing the edges to $X,P$ from the original cut loses at most $t+D|P|$, since vertices of $P$ have degree at most $D$ in $G-X$. Take $\varepsilon(1+2D/h)\le h/8$ to get the same expansion bound. At most $t+D|P|$ vertices of $J$ have a neighbor outside the shore. Thus this induced shore has maximum degree at most $D$, edge expansion at least $h/2$ and a proportion of vertices adjacent to its exterior at most $2\varepsilon(1+2D/h)$.

Apply the [exact even-cycle theorem for a shore of an arbitrary 2-connected parent graph](eg64-even-cycle-lengths-in-expanders-with-deletions.en.md). First fix its boundary and deletion fractions using $D,h/2$, then choose $\varepsilon$ small enough to meet the boundary threshold and keep $\varepsilon n$ within the deletion budget on the shore. Adjust $C,c$ using $n/2\le m\le n$ to obtain the stated interval. Only original edges between $X$ and its complement are counted. Internal degrees, the number of edges and the component structure within $X$ are arbitrary.

## Connected parent graphs and a bounded cubic counterexample

Fix $h>0$. Keep the assumptions on original cuts, minimum degree and $X$ from the preceding section, requiring only connectivity of the parent graph and taking $\Delta(G-X)\le3$. One can choose $\varepsilon>0$ depending only on $h$ so that for sufficiently large $n$ either $G-X$ contains

$$
       \Omega_h(n/\log^2 n)
$$

vertex-disjoint simple cycles of a common power-of-two length $O_h(\log^2 n)$, or two copies of a connected induced subgraph of $G-X$ can be joined by a bridge to form **a cubic counterexample on at most $2\lfloor 1/h\rfloor$ vertices**. In particular, if $G$ itself is a counterexample the latter must occur. The order of the cubic graph is independent of $n$ and all degrees within $X$.

The pruning step above does not require 2-connectivity. It still gives a connected remainder $J$ of order $m\ge n/2$, edge expansion at least $h/2$ and maximum degree at most three. In its block-cut tree put the weight of each cut vertex at the corresponding cut node, and the weight of each other vertex at its block node. Take a weighted centroid, so every branch has weight at most $m/2$. The centroid cannot be a cut vertex. Each component after its deletion has at most three outgoing edges and hence at most $6/h$ vertices, and there are at most three components. If the centroid were a bridge block, each endpoint could support at most three branches, and each hanging component after removing the endpoints would likewise have at most $6/h$ vertices. Both cases contradict large $m$. Thus the centroid is a 2-connected block $B$ on at least three vertices. [Block centroid count](pruning-block-separators.zh.md)

Each component $Q$ of $J-B$ has at most $m/2$ vertices and just one neighbor $a$ in $B$. Since $a$ has degree at least two in $B$ and at most three in $J$, exactly one edge joins $Q$ to $a$, so $|Q|\le2/h$. If $Q$ has no original edge to $X\cup P$, that edge is its entire boundary in $G$ as well. Original expansion gives $|Q|\le\lfloor1/h\rfloor$. Every vertex of $Q$ has degree three in $G$ by the original minimum degree, absence of edges to $X$ and $\Delta(G-X)\le3$. Thus only the bridge endpoint is of degree two in $Q$. If $Q$ has no power-of-two cycle, joining two copies by a bridge between the degree-two vertices gives the claimed bounded cubic counterexample.

Suppose all such components without original edges to $X\cup P$ contain power-of-two cycles and let $b$ count them. Each remaining component has a distinct edge to $X\cup P$, so there are at most $t+3|P|$ others. First fix a sufficiently small $\eta>0$ depending only on $h$, then take $\varepsilon$ sufficiently small. If $b\ge\eta n$, pick a power-of-two cycle in each of those $b$ components. Their lengths are at most $\lfloor1/h\rfloor$, so linearly many disjoint cycles have the same length. Otherwise

$$
 |B|\ge m-(2/h)(\eta n+t+3|P|),\qquad
 \#\{v\in B:d_B(v)<3\}\le \eta n+2(t+3|P|).
$$

The second inequality counts attachment vertices of hanging components and endpoints in $B$ of original edges to $X\cup P$. For any cut of $B$, place each hanging component on the side of its attachment vertex. Neither side shrinks and the cut edges stay the same, so $B$ still has edge expansion at least $h/2$. Choose $\eta,\varepsilon$ to ensure $|B|\ge n/3$ and a fraction of deficient vertices below the threshold of the [2-connected expander theorem](eg64-even-cycle-lengths-in-expanders-with-deletions.en.md). This gives an exact even interval in the block avoiding any prescribed set of up to $\Omega_h(n)$ vertices. Repeatedly take the same power length to complete the packing alternative.

**Numerical corollary relying on finite checks.** For $h>1/25$ the resulting cubic graph has at most 48 vertices and is excluded by the finite check of Ducoffe–Dumitru. Thus the packing exists. Using the project's single-port enumeration one needs only $h>1/37$. Then $|Q|<37$ and the handshake lemma makes the single-port order odd. Up to 23 vertices, bridging two copies allows the preceding order-48 bound. All odd orders from 25 through 35 have separately been excluded. This uses earlier finite computations. [Ducoffe–Dumitru, Theorem 5.1](https://arxiv.org/html/2609.28594v1#S5.Thmtheorem1) · [Single-port enumeration range and replay commands](inverse-distance.zh.md)

## Possible asymptotic expansion of cubic counterexamples

Let $q_*$ be the least order of a connected simple graph with no power-of-two cycle and exactly one vertex of degree two, all other degrees three. Put $q_*=+\infty$ if none exists. Let $h_*$ be the supremum of the edge expansion lower bounds attainable on connected simple cubic counterexamples of arbitrarily large order, taking zero if no positive bound is attainable. There is an absolute $c_0>0$ such that

$$
                   c_0/q_*\ \le\ h_*\ \le\ 1/q_* .
$$

In particular, **a cubic counterexample with a bridge exists if and only if there are cubic counterexamples of arbitrarily large order with uniformly positive edge expansion**. The least order of a cubic counterexample with a bridge is exactly $2q_*$ when finite. Both shores of a bridge have one degree deficit, and conversely two copies of a smallest graph with one deficit can be joined by a bridge.

For the upper bound apply the preceding theorem at each attainable $h>0$ with $X=\varnothing$. A sequence of counterexamples forces a graph with one degree deficit of size $|Q|\le1/h$. For the lower bound we need only treat finite $q_*$. Fix a smallest such graph $Q$, and take a family of arbitrarily large simple cubic base graphs with a common positive lower bound $\alpha_0$ on external vertex expansion, for instance the [cubic expander family cited in the bridgeless reduction](expander-reduction.zh.md). Replace each base edge by a three-edge path and at each new internal vertex attach a copy of $Q$ by a bridge to its degree-two vertex. The graph is cubic. Every simple cycle is either inside one copy of $Q$ or in the subdivided base with length divisible by three. Thus no power-of-two cycle occurs.

Each base vertex together with its three adjacent new internal vertices and their three copies of $Q$ forms a connected gadget of the same size $M=3q_*+4$. For a set of at most half the vertices let $f$ count full gadgets and $s$ partial ones. Each partial gadget has an external neighbor within it. In the base graph the full gadgets are adjacent to at least $\alpha_0 f-s$ empty gadgets, each supplying an external neighbor. As the set has at most $M(f+s)$ vertices, the resulting graph has edge expansion at least $\alpha_0/((2+\alpha_0)M)$. Since $M\le7q_*$ this gives an absolute $c_0$. The bridges remain in the construction, proving the equivalence together with the upper bound.
