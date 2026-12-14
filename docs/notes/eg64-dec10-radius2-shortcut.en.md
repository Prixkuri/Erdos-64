# Two-terminal networks of radius at most two after adding one edge

[中文原文](eg64-dec10-radius2-shortcut.zh.md) · [Catalogue](../library.en.md#n087) · [Lean scope](../lean.en.md) · [Computations](../../computations)

> Written and computational evidence. No complete Lean proof is claimed.

**Theorem.** Let $H$ be a connected finite simple graph on at least three vertices with distinct specified roots $s,t$. All other vertices have degree at least three. If $H+st$ has a center at distance at most two from every vertex, $H$ itself has a 4- or 8-cycle. Add no duplicate when $st$ is already an actual edge. Roots may have degree one. There is no hypothesis on maximum degree, order or 2-connectivity.

This extends the [radius-two result for graphs of minimum degree three](diameter-cycles.en.md) and gives an alternative distance condition to the [diameter-three criterion for two-terminal networks](eg64-dec10-compact-shore.en.md). Only distances from one center are required here. The augmented graph may have diameter four, and a graph of diameter three may have radius three.

## Finite proof when both roots have degree at least two

Fix an unknown host and center $c$. Let $d$ be the distance in the augmented graph from $c$ to the nearer root. Relabel the roots if necessary. A shortest path from $c$ to that root, followed by $st$ to the other, gives a seed path with $d+1$ edges. The choices $d=0,1,2$ cover all possibilities. When $d=2$, neither root is adjacent to the center. For each seed check $st$ as an actual edge and as a virtual one separately. Apart from the designated virtual edge, all edges added in the subsequent steps are actual.

At any state choose one violated necessary condition. If an old vertex lies at distance greater than two from the center in the current metric graph, list a direct edge and all possible two-step paths. The middle vertex may be any eligible old vertex or a single new vertex up to labeling. If an old vertex lacks the required actual degree (two for roots, three elsewhere), list one actual edge to each eligible old vertex or to a new vertex. The same old labels always denote the same vertices. Compute distances only in the metric graph and forbidden cycles only in the actual graph. Each step selects one requirement and lists every legal repair. Thus every host containing the state contains at least one child. If the constraint has no legal repair the state cannot embed into the host.

Two programs establish the finite proof separately. The [first](../../computations/verify_dec10_radius2_shortcut.mjs) stores actual adjacency by bit masks. Before inserting an edge it excludes existing simple paths of three or seven steps between the ends. The [second](../../computations/crosscheck_dec10_radius2_shortcut.mjs) uses adjacency lists, directly enumerates 4- and 8-cycles from their least numbered vertices in the entire candidate actual graph and visits constraints in a different order. Both report errors at size or visit limits. If all necessary conditions hold, they print the graph instead of claiming closure. Both completed all six search trees. The table gives state counts and maximum order of a single state, which does not bound the unknown host.

| Root edge | $d$ | First states | First maximum order | Second states | Second maximum order |
|---|---:|---:|---:|---:|---:|
| Actual | 0 | 1,107 | 17 | 1,119 | 17 |
| Actual | 1 | 15,003 | 27 | 2,759 | 22 |
| Actual | 2 | 14,922 | 24 | 9,902 | 24 |
| Virtual | 0 | 128,568 | 27 | 127,844 | 26 |
| Virtual | 1 | 48,292 | 25 | 5,579 | 25 |
| Virtual | 2 | 27,161 | 28 | 18,974 | 29 |

~~~powershell
node verify_dec10_radius2_shortcut.mjs -1 -2 -3 1 2 3
node crosscheck_dec10_radius2_shortcut.mjs -1 -2 -3 1 2 3
~~~

## Roots of degree one

The graph $H$ contains a cycle. Otherwise it is a tree on at least three vertices whose only possible leaves are the two roots. A tree with at most two leaves is a path, whose internal degree-two vertices cannot be roots here. Deleting a degree-one root $s$ preserves a cycle. If its neighbor is $x\ne t$, use $x,t$ as new roots. The new augmented graph is obtained by contracting $sx$ in the old augmented graph and simplifying. The image of the old center has no larger eccentricity. If $x=t$, then $st$ was an actual edge. Removing the leaf preserves distances between other vertices and a nonleaf center can be used. Take any second root besides $t$. Adding the new root edge cannot increase radius. In both operations every nonroot has degree at least three. Repeated deletion of leaves ends with a graph containing a cycle and with both roots of degree at least two. The finite proof gives a short actual cycle, also a cycle of the original graph.

## Two-vertex cuts at diameter four

**Corollary.** Let $G$ be a finite 2-connected simple graph of minimum degree at least three and diameter at most four. If deleting $s,t$ leaves $r\ge2$ components, at least $r-1$ components $D$ have a 4- or 8-cycle on $D\cup\{s,t\}$ avoiding $st$. Cycles from distinct shores can share only $s,t$. They need not be vertex-disjoint.

**Proof.** By 2-connectivity each component meets both roots. Form the shore from the component and the two roots, first removing any actual edge $st$. Suppose two shores have neither a 4- nor an 8-cycle. Each then has radius at least three after adding the virtual edge $st$. In the first shore, by the eccentricity of $s$, choose a private vertex $x$ at distance at least three from $s$, hence at least two from $t$. In the second shore take a private vertex $y$ similarly using $t$, at distance at least three from $t$ and at least two from $s$. These lower bounds persist in the whole graph. Any excursion outside the shore and back can be replaced by the root edge or zero steps in its metric. Every $x,y$ path in the whole graph must visit a root and has length at least five whichever root it visits, a contradiction. ∎

For a cut vertex $z$, each component together with $z$ is a shore where every other vertex retains its original degree. If it has neither a 4- nor an 8-cycle, the eccentricity of $z$ in the shore is at least three. Otherwise choose any second root besides $z$. The center $z$ still has eccentricity at most two after adding the root edge, contrary to the theorem. Two such bad shores each have a vertex at distance at least three from $z$ and these vertices are at distance at least six in the whole graph. Thus any connected graph of minimum degree at least three and diameter at most four avoiding both 4- and 8-cycles must be 3-connected. This leaves open whether 3-connected graphs can avoid both particular lengths under these hypotheses. It also does not assert that a general graph of large diameter has a shore satisfying the radius hypothesis.
