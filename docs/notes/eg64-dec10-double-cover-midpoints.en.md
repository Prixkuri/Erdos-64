# Double covers with edges interchanging the lifts of subdivision midpoints

[中文原文](eg64-dec10-double-cover-midpoints.zh.md) · [Catalogue](../library.en.md#n078) · [Lean scope](../lean.en.md)

> Written result. No complete Lean proof is claimed.

Let $J$ be a nonempty finite loopless multigraph of minimum degree at least three. Leave $b$ of its edges unsubdivided and subdivide each remaining edge once. At most one unsubdivided edge joins any two vertices. Take any double cover of the resulting graph and add an edge between the two lifts of each subdivision vertex. Call the resulting simple graph $G$.

**Theorem 1.** If $b\le2$, then $G$ contains a simple power cycle. If every edge is subdivided, $G$ even has a consecutive range of even cycle lengths containing every even integer of some interval $[2m,4m]$, where $m\ge2$ is a cycle length of $J$.

It is enough for a host graph to contain the specified vertices and edges. The general two-mark problem remains unresolved. Even if all midpoints of a once-subdivided graph are marked $F$, simple paths between marks have even length. This proof uses the actual edge between the two lifts of each midpoint.

## Choosing a cycle and switching sheets

At each original vertex label its two lifts 0 and 1. Traversing the path corresponding to an edge $e$ of $J$ changes the sheet label by $\sigma_e\in\mathbb F_2$. Write $w_e\in\{1,2\}$ for its length. Call a base cycle $C$ suitable if $\sum_{e\in C}(\sigma_e+w_e)=0$ in $\mathbb F_2$. Among the three cycles of any theta one is suitable, since each edge occurs twice and the three label sums cannot all be one. The graph $J$ contains a theta. Otherwise each block is a bridge or cycle, allowing two parallel edges as a cycle. An end block gives a vertex of degree at most two, also when there is only one block in its component. Here and below a theta consists of three edge-disjoint, internally vertex-disjoint paths with the same two ends.

Fix a suitable cycle with $m$ edges, $t$ unsubdivided and $k=m-t$ subdivided, of original traversal length $L=m+k$. At the midpoint of each subdivided cycle edge one may switch sheets, adding one step. At a cycle vertex incident with a subdivided edge outside the cycle, one may go along it to the midpoint, switch and return to the other lift of that cycle vertex, adding three steps. Different cycle vertices must use distinct off-cycle edges for this. At most $2(b-t)$ cycle vertices are incident with unsubdivided off-cycle edges. Each remaining vertex can choose at least one subdivided off-cycle edge. Each edge is chosen at most twice, so we can take at least
$$
            r=\max(0,\lceil m/2\rceil-b+t)
$$
distinct edges, designating a representative vertex choosing each. Suitability ensures that the resulting traversal closes exactly when its total length is even. Thus every even number among
$$
             L+i+3j,\qquad 0\le i\le k,\quad 0\le j\le r
$$
is a simple cycle length in $G$. Each base vertex on the cycle appears on one sheet only or once on each sheet in the same operation. The extra midpoints lie on distinct off-cycle edges and do not occur on the base cycle. Even chords are harmless since one never travels to their other ends. Each interior lift of each base cycle edge is used at most once.

For $b=0$, $k=m\ge2$. The intervals $[3j,3j+k]$ have no integer gaps and $k+3r\ge2m$, giving all the stated even integers. When $b\le2$ and $m\ge8$, $k\ge2$ and $3r\ge3(m/2-2)\ge m-2$. The upper endpoint is therefore at least $2L-2$, enough to reach the smallest power of two at least $L$. Smaller lengths are handled directly in the table. Each cell gives an available $(i,j)$ and the dash indicates a forbidden parallel edge pair.

| $m$ | $t=0$ | $t=1$ | $t=2$ |
|---:|---:|---:|---:|
|2|(0,0)|(1,0)|—|
|3|(2,0)|(0,1)|(0,0)|
|4|(0,0)|(1,0)|(2,0)|
|5|(3,1)|(4,1)|(0,0)|
|6|(4,0)|(5,0)|(3,1)|
|7|(2,0)|(3,0)|(4,0)|

## A linear deficit for cubic base graphs

**Theorem 2.** Suppose $J$ is cubic with $u=|V(J)|$ and $G$ has no power cycle. Let $S$ be the set of endpoints of all unsubdivided edges, $s=|S|$, $H=J-S$, and $c$ the number of connected components of $H$, zero for the empty graph. Then
$$
                         u+3c\le10b .
$$
In particular the number of unsubdivided edges must grow at least linearly in the base order.

The graph $H$ is simple. Two parallel subdivided edges give a 4-cycle in the subdivided base whose double lift yields a 4- or 8-cycle. Each cycle of $H$ must end on the opposite sheet after one lap without extra switches. Otherwise every vertex has a third edge and all these edges are subdivided, so the local $b=0$ construction in Theorem 1 yields a power cycle. Thus $H$ contains no theta by the three cycle label sums, and is a simple cactus. Its maximum degree at most three makes its cycles pairwise vertex-disjoint.

Moreover, cycles in the same component are at distance at least four. Otherwise take a shortest connecting path of length $d\in\{1,2,3\}$, with one attachment on each cycle. Travel around the first cycle to the other lift of its attachment, take the connector, go around the second cycle to change sheets and return by the other lift of the connector. For cycle lengths $m,n$ this gives a simple cycle of length $2(m+n)+4d$. Each cycle edge still permits a midpoint switch and each nonattachment vertex can use its third edge to switch. All third edges in use are distinct. An edge joining two nonattachment vertices of one cycle would be a chord, and an edge between the cycles together with the connector would give a theta, both impossible in a cactus. The third edges can go to $S$ but switching stops before reaching those vertices. The two lifts of the connector are disjoint and use none of these midpoints. Keep the number of extra switches even on each cycle so its segment still joins opposite sheets. A base cycle of length $m$ thus supplies every even increment from zero to $4m-4$, using $m$ one-step options and $m-1$ three-step options. With $M=m+n$, attainable even lengths cover
$$
                     [\,2M+4d,\;6M+4d-8\,].
$$
For $M\ge2d+3$ the upper endpoint is at least twice the lower endpoint minus two, giving a power of two. As $M\ge6$ the only remaining pairs are $(d,M)=(2,6),(3,6),(3,7),(3,8)$. Each interval contains 32. This proves the distance claim.

Set $K=3s-2b$. There are at most $K$ edges between $S$ and $H$. Let $H$ have $q$ cycles on a total of $a$ vertices, with $p$ further vertices off all cycles. Each cycle vertex has one third neighbor in $J$. If that neighbor lies in $H$, it is off all cycles, and such neighbors are distinct for distinct cycle vertices. Otherwise on one cycle we get a chord or exterior ear, and on different cycles we violate the distance bound. Thus $a\le p+K$. By the edge formula for a cactus the number of outgoing edges of $H$ is
$$
         3(a+p)-2(a+p-c+q)=a+p+2c-2q\ge a/3+p+2c .
$$
Combine $K\ge a/3+p+2c$ and $K\ge a-p$ with weights $3/2$ and $1/2$ to get $2K\ge a+p+3c$. Substituting $u=s+a+p$, $s\le2b$ gives $u+3c\le7s-4b\le10b$.

**Corollary for the original graph.** Suppose a cubic simple graph on $N$ vertices has a fixed-point-free involution on vertices reversing $h$ edges, and no power cycle. Take the quotient by vertex pairs. Between two distinct orbits there is at most one matching, since otherwise there is a 4-cycle. Two orbits with reversed edges cannot be adjacent, since their reversed edges with a joining matching give a 4-cycle. Thus each orbit with a reversed edge has degree two in the ordinary quotient and has two distinct neighboring orbits without reversed edges. Suppressing these $h$ vertices gives a loopless cubic multigraph $J$ as above. Its unsubdivided edges are direct connections between orbits without reversed edges, at most one per pair. Now $u=N/2-h$ and $b=3u/2-h$. Theorems 1 and 2 give
$$
                      h\le(3N-12)/10,\qquad h\le7N/24 .
$$
The latter follows from $h\le 7u/5$. These conclusions hold at every order without any assumption of global minimality. They leave open the case of a free involution reversing few edges, and no such symmetry is assumed of general graphs.
