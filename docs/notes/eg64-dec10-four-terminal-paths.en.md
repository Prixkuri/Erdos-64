# Four ports after root deletion and prescribed first and last edges

[中文原文](eg64-dec10-four-terminal-paths.zh.md) · [Catalogue](../library.en.md#n080) · [Lean scope](../lean.en.md)

> Written result. No complete Lean proof is claimed.

Use the [order condition for two-terminal networks](eg64-dec10-terminal.en.md). Suppose $n$ is the minimum order among all finite simple graphs of minimum degree at least three with no simple power cycle. A network $H$ has no power cycle and at most $m$ vertices. Its roots $s,t$ have degree at least two and all other vertices degree at least three, $H+st$ is 2-connected and $n>(2m+4)m$. Let $\mathcal P=\{4,8,16,\dots\}$ and $a=d_H(s,t)$. Take $a\ge5$ below, as holds for the critical networks under consideration. If one root had degree above two, one copy of $H$ or two copies glued only at the other root would have minimum degree at least three and order below $n$, a contradiction. Thus $s,t$ both have degree exactly two. Write
$$
 N_H(s)=\{u,v\},\qquad N_H(t)=\{x,y\},\qquad K=H-\{s,t\}.
$$
The four ports are distinct. The minimum degree in $K$ is at least two and only the four ports can have degree two. An $s$-side port and a $t$-side port are neither adjacent nor have a common neighbor in $K$, since otherwise $a\le4$. Write $S_{ux}$ for the lengths of simple $s,t$ paths with first edge $su$ and last edge $xt$, and likewise for the other three pairs. A single path between two ports may visit other ports.

## Prescribing both end edges for a bipartite remainder

**Theorem 1.** If $K$ is bipartite it is connected. In every two-coloring $u,v$ have opposite colors and $x,y$ have opposite colors. For each cross pair the first and last edges can be prescribed together as in the table.

| Colors of cross ports $i,j$ | Sets that $S_{ij}$ in the original graph must meet |
|---|---|
| Same | Both $\mathcal P$ and $\mathcal P+2$, separately |
| Opposite | $\mathcal P+1$ |

The two powers in the same-color conclusions need not agree. The only earlier input is the [three-low-degree theorem for bipartite graphs containing a cycle](../chapters/reductions.en.md#sec-6-8). A finite simple bipartite graph containing a cycle and having at most three vertices of degree below three contains a power cycle or yields a smaller counterexample of minimum degree three. Thus for every cyclic bipartite graph of order below $n$ satisfying these degree conditions here, only the former is possible.

If $K$ is disconnected every component contains a cycle since the minimum degree is at least two. Each component needs at least four vertices of degree below three, since otherwise the theorem gives a power cycle there. The whole graph has just four possible low-degree positions. Thus $K$ is connected and all four ports have degree two. If $u,v$ have the same color, restore $s$ and its two original edges in $K$. This cyclic bipartite graph has only $s,x,y$ possibly below degree three, so it has a power cycle, impossible in a subgraph of $H$. The same applies to $x,y$.

Fix a cross pair $i,j$. If their colors differ, add $ij$ to $K$. This bipartite graph contains a cycle and has just two possible low-degree vertices. Its power cycle must use the new edge. Deleting it and restoring the two root edges gives a path of length in $\mathcal P+1$ with the required end edges.

For equal colors first add a two-step path $izj$. Only the two other old ports and $z$ may have degree below three. The graph is still bipartite and contains a cycle. Replacing the two-step path necessarily used on the power cycle by the two root edges gives the prescribed path of length in $\mathcal P$. Alternatively identify $i,j$ in $K$. They are nonadjacent with no common neighbor, so the quotient is simple, still bipartite, with minimum degree at least two and at most two vertices below degree three. Its power cycle visits the merged vertex. If its incident edges came from the same original port, $K$ would already have a power cycle. Thus splitting the vertex yields a simple power-length $i,j$ path. Adding the root edges gives length in $\mathcal P+2$. Every test graph has order at most $m$. ∎

## Forcing another pairing of four ports in a general remainder

**Theorem 2.** No bipartiteness or connectivity of $K$ is required. Choose the cross pairing $D=\{\{u,x\},\{v,y\}\}$. Assign costs $h,k\in\{0,1,2\}$ to the pairs. One cost may be zero, but the costs cannot both be zero or both be two. Then at least one of the following holds.

1. $S_{ux}\cap(\mathcal P+2-h)\ne\varnothing$.
2. $S_{vy}\cap(\mathcal P+2-k)\ne\varnothing$.
3. There are two vertex-disjoint simple paths in $K$ with endpoints exactly $u,v,x,y$, paired differently from $D$, of total length in $\mathcal P-h-k$.

If the third case pairs $u,v$ and $x,y$, restoring the old roots gives two vertex-disjoint cycles, one through each root. If the pairs are $u,y$ and $v,x$, it gives one simple cycle through both roots. In both cases the total cycle length belongs to $\mathcal P+4-h-k$.

**Proof.** Make two changes in $K$. Cost one adds an edge, cost two a two-step path through a new vertex, and zero identifies a port pair. A single identification creates no parallel edges since the cross ports are nonadjacent without a common neighbor. The other pair remains nonadjacent, since identification does not change edges between its two vertices. All old ports now have degree at least three. If there is a two-step path, only its new internal vertex can have degree below three. Glue two copies at that vertex to obtain a simple graph of minimum degree at least three. Without a two-step path one copy suffices. The order is less than $n$ and the resulting power cycle lies entirely in one copy.

Restore this cycle to $K$. At a merged vertex, if both incident edges come from the same old port, restore them at that port and count the join as unused. If they come from opposite ends, count the cost-zero join as used. Each positive-cost join used must be traversed completely. At least one join is used since $K$ has no power cycle. If just one, the remaining part is a simple path in $K$ connecting that port pair, and restoring the root edges gives the first or second conclusion. If both are used, removing them leaves two nonempty vertex-disjoint simple paths. They cannot pair according to $D$, since then each join would close a separate cycle instead of forming the single cycle chosen. The paths have total length the original power length minus $h+k$, giving the third conclusion. ∎

For instance suppose there is no prescribed $\mathcal P+1$ path $su\cdots xt$ and no prescribed $\mathcal P$ path $sv\cdots yt$. Taking $(h,k)=(1,2)$ in Theorem 2 forces two paths paired differently from $D$ with total length exactly a power of two minus three. This gives vertex-disjointness and the actual pairing in addition to information about lengths of separate terminal paths. For a general nonbipartite four-port remainder this does not rule out the third alternative to force a single length type for every prescribed port pair.
