# Prescribing lengths by intersecting shortest cycles in distance-regular graphs

[中文原文](distance-regular-girth-cycles.zh.md) · [Catalogue](../library.en.md#n025) · [Lean scope](../lean.en.md)

> Partial Lean coverage. Only the identified statements are formalized.

Lean proves [concatenation of complementary arcs](../../lean/Erdos64/Stage.lean#L137) and [the implication from an even interval to a power cycle](../../lean/Erdos64/Stage.lean#L108). The construction of the intersections from path coverage is a written argument.

Let $G$ be a finite connected distance-regular graph of valency at least three and girth $g$. Put $h=\lfloor g/2\rfloor$.

- For even $g$, **every even integer** from $g$ to $2g-2$ is a simple cycle length. In particular there is a power cycle. This covers all bipartite distance-regular graphs and allows longer odd cycles. For general graphs retain the half-girth path coverage assumption below.
- For $g=2h+1\ge5$, every even integer from $g+3$ to $2g-2$ occurs. If for some $x,y$ at distance $h$, at least two neighbors of $y$ are still at distance $h$ from $x$, then $g+1$ occurs too. In a distance-regular graph this number is the intersection number $a_h$ independent of the pair. Thus for odd $g\ge5$ only $g=2^j-1$ with $a_h=1$ can escape this interval argument. For $g=3$ and $a_1\ge2$, two triangles sharing an edge give a 4-cycle directly.

The proof needs only that **every simple path of length $h$ lies on a shortest cycle**. The number of such cycles can vary and the graph need not be regular. For the extra length $g+1$ at odd girth, one such path on two shortest cycles suffices.

## How shortest cycles intersect

A shortest cycle is isometric. Any route shorter than a shorter arc between two of its vertices would give a cycle of length below $g$ together with that arc. Indeed the union of two distinct simple paths with the same ends contains a cycle of length at most their combined length. Thus when the cyclic distance is strictly below $g/2$, the shorter arc is the unique shortest path in the graph.

If two distinct shortest cycles share an edge $uv$, their intersection is **one path**. Every common vertex $w$ is at distance strictly below $g/2$ on the first cycle from at least one of $u,v$, since a vertex of an even cycle has only one antipode. The unique shortest path to that endpoint also lies on the second cycle. All common vertices thus connect to the common edge. The intersection has maximum degree two and cannot contain the entire cycle. In particular, if the cycles contain a $t$-edge segment but leave by different edges at both ends, they intersect exactly in that segment. Their complementary arcs give a simple $(2g-2t)$-cycle.

## Realizing every needed intersection

Take a shortest cycle $C$ and a segment $P$ of length $1\le t\le h-2$ on it. At each end choose an incident edge off $C$, possible by minimum degree. Adding them gives a simple path of length $t+2$. Coincident exterior ends would give a cycle of length $t+2<g$, and an exterior end on $C$ would give a chord. Extend without backtracking to length $h$. A repeated vertex would again give a shorter cycle. Coverage puts this path on another shortest cycle, realizing the intersection $P$.

For $t=h-1$ we need control at both ends. Fix $P$ with ends $x,y$. At each end list all incident edges except the one in $P$. Form a bipartite multigraph on these two lists, with one edge per shortest cycle through $P$ joining its two exits. Every possible one-step extension is an $h$-edge path, hence is covered, so every exit has a neighbor. Minimum degree gives at least two vertices on each side. Choose two disjoint edges. Otherwise all edges share an endpoint and another vertex on its side is isolated. The corresponding shortest cycles meet exactly on $P$. This argument allows both cycles to be chosen afresh.

This realizes $t=1,\ldots,h-1$. At even girth, including $C$ itself gives $g,g+2,\ldots,2g-2$. At odd girth we obtain $g+3,g+5,\ldots,2g-2$. If two distinct shortest cycles contain the same $h$-edge path, their common path cannot be longer since then their complementary arcs would have total length below $g$. At odd girth this gives $2g-2h=g+1$. For odd $g\ge5$, the least power of two strictly above $g$ is at most $2g-2$, so it can be missed only if it is $g+1$.

## Checking coverage in a distance-regular graph

For an ordered pair $x,y$ at distance $i$, the intersection numbers $c_i,a_i$ count neighbors of $y$ at distances $i-1,i$ from $x$ respectively. Distance regularity makes them functions only of $i$. [Definitions of the intersection numbers](https://homepages.cwi.nl/~aeb/math/ipm/ipm.pdf)

Every simple $h$-edge path is shortest, since otherwise we get a cycle of length at most $2h-1<g$. For $g=2h$ its endpoints have exactly $c_h$ shortest paths between them. There are $c_h$ choices of the penultimate vertex, with a unique $(h-1)$-edge path to each. Two distinct shortest paths of length $h$ are internally disjoint by girth. Thus each lies on exactly $r=c_h-1$ shortest cycles, and existence of a $g$-cycle gives $r\ge1$.

For $g=2h+1$ the given $h$-edge path from $x$ to $y$ is the unique shortest path. The next vertex $w$ after $y$ on a shortest cycle must be at distance $h$ from $x$. Conversely each such neighbor has a unique $h$-edge geodesic back to $x$. Any common vertex with the given path other than $x$ would give a shorter cycle using $yw$, since the two unique geodesics out of $x$ share an initial segment. Hence each $h$-edge path is on exactly $r=a_h$ shortest cycles.

In a general graph of minimum degree three some $h$-edge paths may lie on no shortest cycle. The main difficulty is choosing both exits correctly for $t=h-1$. Existence of a shortest cycle somewhere does not guarantee this.

For example, in the Heawood graph join point $i=0,\ldots,6$ to lines $7+((i+d)\bmod 7)$ for $d=0,1,3$. Its girth is six and the proved lengths are 6, 8 and 10. Starting at the least-numbered vertex and removing reversals gives respective counts 28, 21 and 84. One 8-cycle is $0,7,4,11,1,9,2,10,0$.

## In any counterexample at least a quarter of the sampled short paths avoid all shortest cycles

Now take any finite simple graph of minimum degree $\delta\ge3$ whose girth $g$ is not a power of two. Set $p=2^{\lceil\log_2 g\rceil}$ and $t=g-p/2$, so $1\le t\le\lfloor g/2\rfloor$. Suppose there is no $p$-cycle. For any oriented simple $t$-edge path $P$, form the preceding bipartite graph of exits from all $g$-cycles through $P$. Two disjoint edges would give cycles meeting exactly on $P$, producing a cycle of length $2g-2t=p$. Consequently, if $P$ lies on a shortest cycle, **at one end only one exit can keep it on a shortest cycle**. This includes odd girth, irregular graphs and arbitrary maximum degree.

Take the first oriented edge uniformly and choose uniformly at each subsequent step among directions avoiding immediate reversal. The path of length $t+1<g$ is automatically simple. Let $b_j$ be the probability that a sampled path of length $j$ lies on a $g$-cycle. Each successive oriented edge stays uniform. For a given $xy$ each of the $d(x)-1$ possible predecessors turns into it with probability $1/(d(x)-1)$. Reversing the entire path preserves its probability, the product of the first-edge probability and $(d(w)-1)^{-1}$ over internal vertices. Conditional on a given $t$-edge segment, extending it one step from either side thus chooses uniformly. The mean of the two probabilities of retaining coverage is at most $(1+1/(\delta-1))/2$, and is zero if the path was uncovered. Both unconditional extension probabilities are $b_{t+1}$, so

$$ b_{t+1}\le\frac{\delta}{2(\delta-1)}b_t\le\frac34. $$

Thus if **more than three quarters** of the paths sampled this way at this particular length are covered, there is a simple cycle of length exactly $p$. For regular graphs this is the ordinary proportion of oriented simple paths. For irregular graphs the sampling weights matter. The test no longer needs every half-girth path to extend, but minimum degree alone has yet to give the required proportion.

One more check applies to the boundary case of odd-girth distance-regular graphs. If the diameter is at least $h+1$ and $c_{h+1}\ge2$, take two vertices at distance $h+1$ and shortest paths between them with distinct penultimate vertices. An internal meeting would give divergent segments of equal length until the next meeting, since distances from the start increase by one along both paths. This would give a cycle of length at most $2h<g$. Thus their union is a $(2h+2)$-cycle of length $g+1$. This covers all cases $g=2^j-1$, $a_h=1$ with $c_{h+1}\ge2$.
