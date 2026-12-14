# Avoiding a prescribed port when six degree-two ports split evenly

[中文原文](eg64-balanced-six-port-paths.zh.md) · [Catalogue](../library.en.md#n039) · [Lean scope](../lean.en.md)

> Written and computational evidence. No complete Lean proof is claimed.

Let $H$ be a finite connected simple bipartite graph with parts $A,B$ of size $a$ each. Each part has three vertices of degree two and all its other vertices have degree three. Call the six degree-two vertices ports. Suppose $H$ has no simple cycle of power-of-two length, and every simple cubic graph on at most $2a$ vertices has such a cycle. These hypotheses apply to a bipartite shore of a six-edge cut in a cubic counterexample of minimum order when the six ends on the shore are distinct and split three to each part. See [reduction at deficit five and the ends of six-edge cuts](eg64-four-defect-projection-rank.zh.md).

**Port avoidance theorem.** For any given port $p$ there are two distinct other ports $x,y$ and a simple path $P$ between them in $H-p$ with
$$
 |E(P)|+2+\mathbf1_{\{x\text{ in the same part as }p\}}
             +\mathbf1_{\{y\text{ in the same part as }p\}}
 \ \in\ \{4,8,16,\ldots\}.
$$
Thus it suffices to have an exterior path for each candidate pair of ports of the prescribed complementary length $2$, $3$ or $4$ to close a simple cycle of power-of-two length. The exterior paths can be chosen separately for the different pairs. Only the interior of the one used needs to avoid $H$. The path inside the shore may pass through other unspecified ports.

**Disjoint cycles.** Except for the six-cycle and the eight-vertex graph consisting of three paths of length three between the same two ends, $H-p$ also contains two vertex-disjoint simple cycles of length $2$ modulo four for every choice of $p$. Below we give the argument for $|H|\ge30$. Exhaustive enumeration by incidence graphs at smaller orders gives just the two exceptions, in both of which all cycles have length six. See [small orders and reproduction commands](eg64-small-balanced-six-port-shores.zh.md).

## Three binary coordinates

Interchange the parts so that $p\in B$. Over the binary field form the adjacency matrix $M$ with rows indexed by the cubic vertices in $A$ and columns by all of $B$. Its rows are independent. Otherwise take the support of a nonzero dependence. Each vertex of $B$ has zero or two neighbors in the support. Joining each such pair yields a cubic graph on the support. There are no loops, and parallel edges would give a four-cycle in $H$. Each cycle in the projection expands through distinct intermediate vertices of $B$ to a simple cycle of twice the length. The graph has at most $a$ vertices, contrary to the order hypothesis. This applies the [two-step projection](https://arxiv.org/html/2609.28594v1#S3.SS3) to this shore.

Thus $\ker M$ has dimension exactly three. Choose a basis. Label each $v\in B$ by the entries $\lambda_v\in\mathbb F_2^3$ of the three basis vectors at column $v$. The labels are nonzero and the neighbors of any one vertex of $A$ have pairwise distinct labels. We check both assertions.

If $\lambda_v=0$, the unit vector $e_v$ belongs to the row space of $M$. Select ordinary rows representing it and at each vertex of $B$ pair up as many selected neighbors as possible. Only $v$ has an unpaired neighbor, and it has just one. The simple projection has one vertex of degree two and all others cubic. Take two copies and join their degree-two vertices by a bridge. This gives a cubic graph on at most $2a$ vertices still having no power-of-two cycle, a contradiction.

If two distinct neighbors $v,w$ of $z\in A$ have the same label, then $e_v+e_w$ lies in the row space. Select all edges of the rows representing it, then toggle $zv,zw$. Now the selected degree at each vertex of $B$ is zero or two. The selected set is nonempty since the original union of complete three-edge stars cannot have been exactly $zv,zw$. After pairing, all active vertices are cubic except that $z$ may have degree one or two. Delete a vertex of degree one if present, making its neighbor the sole vertex of degree two. In the degree-two case use the two-copy bridge construction above. Again we obtain a cubic graph of order at most $2a$ without a power-of-two cycle, a contradiction. This works also when $z$ itself has degree three.

At each ordinary vertex in $A$ the three neighbor labels sum to zero. Give the six ports labels $\gamma$. A port in $B$ uses its own $\lambda$ and a port in $A$ uses the sum of its two neighbors' labels. All six labels $\gamma$ are nonzero. They need not be distinct.

## An actual terminal path from a linear functional

For a nonzero linear functional $l:\mathbb F_2^3\to\mathbb F_2$ take $S_l=\{v\in B:l(\lambda_v)=1\}$. This set is nonempty by independence of the three kernel basis vectors. Form a simple graph $J_l$ on $S_l$ by joining the two selected neighbors of each vertex of $A$ that has two neighbors in $S_l$. An ordinary vertex of $A$ has zero or two selected neighbors, while a degree-two vertex can also have exactly one. Each vertex of $A$ gives at most one edge. Hence every simple cycle in $J_l$ expands edge by edge to a simple cycle in $H$ of twice the length.

The total deficit $D_l=\sum_{v\in S_l}(3-d_{J_l}(v))$ equals the number of ports with $l(\gamma)=1$. A selected port in $B$ contributes a unit at itself. A port in $A$ with exactly one selected neighbor contributes a unit at that neighbor. In the latter case retain the actual edge joining the port in $A$ to the projected vertex and call it a tail. Its $A$ end serves as no projection midpoint. Deficits from different ports can occur at the same projected vertex. For $D_l=0$ the graph $J_l$ is cubic, and for $D_l=1$ two copies can be joined by a bridge. Either gives a cubic counterexample on at most $2a$ vertices. Thus $D_l\ge2$.

Consider the three nonzero functionals satisfying $l(\gamma_p)=0$. Labels equal to $\gamma_p$ contribute nothing, and each different label evaluates to one twice among these three functionals. Hence their deficits sum to at most ten. Choose $l$ with $2\le D_l\le3$. Then $p\notin S_l$.

Add a new center $o$ and join it to the location of each unit of deficit. If two of these edges end at the same vertex, take them as a closed walk of length $q=2$. Otherwise the graph is simple. For $D_l=3$ it is cubic. For $D_l=2$ take two copies and join their centers $o$ by a bridge. The latter graph has at most $2(|S_l|+1)\le2a$ vertices, and the former is also within the order bound. Thus there is a simple cycle of some power-of-two length $q\ge4$. It passes through $o$ within one copy since $J_l$ has no power-of-two cycle. Removing $o$ gives a projected path of length $q-2$, a zero-step path in the parallel-edge case.

Expand this path and restore any tails at its ends. The ends are two distinct active ports $x,y$. Interior midpoints are distinct and no tail uses any of them. The resulting path is simple even in the zero-step case since a projected vertex represents at most one port without a tail. It avoids $p$ since the only vertices used on side $B$ are in $S_l$. If $j$ of the ends lie in $A$, the actual length is $2(q-2)+j$. Adding $4-j$ gives $2q$, proving the first claim.

When $D_l=2$ the same pair also admits a path $P'$ with $|E(P')|+2-j$ a power of two. The two units cannot lie at one vertex, for it would be a leaf whose deletion permits the single-deficit bridge construction. Join the two distinct deficit vertices directly. If adjacent already, use the parallel pair with $q'=2$. Otherwise cubic completion gives a power-of-two cycle using the new edge. The actual path has length $2(q'-1)+j$. The two powers need not agree.

## Lifting two odd cycles simultaneously

Again take the three nonzero functionals annihilating $\gamma_p$. If one has $D_l=2$, its deficits lie at distinct vertices by the leaf argument. The projection is connected since a cubic component gives a smaller counterexample and a component of deficit one permits bridging two copies. It has exactly two vertices of degree two and all others cubic. By the [deficit-three theorem](eg64-three-defects-two-odd-cycles.zh.md) it has two vertex-disjoint odd cycles, as both exceptions there have exactly three vertices of degree two. This branch imposes no extra order condition on the shore.

Otherwise the three deficits are at least three and have even sum at most ten. They must be $3,3,4$. The two functionals $l_1,l_2$ of deficit three are independent and annihilate $\gamma_p$. Equality in the bound of ten means that only $p$ has port label $\gamma_p$. Let $r$ count the vertices in $B$ with label $\gamma_p$. Only $p$ among them has degree two, so they emit $3r-1$ edges. Each vertex in $A$ receives at most one. Thus $r\le\lfloor(a+1)/3\rfloor$.

Write $J_i=J_{l_i}$ and $S_i=V(J_i)$. The two kernels intersect in the line spanned by $\gamma_p$, so $S_1\cup S_2$ misses just these $r$ vertices. For $a\ge15$ we get
$$
 |S_1\cup S_2|=a-r\ge a-\lfloor(a+1)/3\rfloor\ge10.
$$

If one projection contains two vertex-disjoint odd cycles, expand them. Otherwise each projection has one, three or seven vertices. Indeed every component has deficit at least two since it or two bridged copies would otherwise be a cubic counterexample. Hence a deficit-three projection is connected. For a tree the deficit equals the order plus two, leaving just an isolated vertex. If there is both a cycle and a leaf, deleting a leaf leaves a connected graph of deficit two. Another leaf deletion would permit single-deficit bridging, so the preceding deficit-two argument applies. At minimum degree two the [deficit-three theorem](eg64-three-defects-two-odd-cycles.zh.md) gives the two exceptions, a triangle and the seven-vertex graph obtained by joining a center to each corner of a triangle by a spoke of length two.

If one of the two exceptional projections has fewer than seven vertices, the lower bound of ten on the union forces disjoint supports of orders three and seven. Use their triangles. Thus only two seven-vertex graphs remain. Each has an odd cycle avoiding any one vertex. Use the outer triangle if the vertex is off it. To avoid a corner, take the five-cycle formed by the edge between the other two corners and their spokes to the center.

Put $C=S_1\cap S_2$ and $t=|C|$. For $t\le2$ assign the common vertices to different projections to avoid, obtaining disjoint odd cycles. Now assume for a contradiction that there are no disjoint odd cycles chosen one from each projection. Every odd cycle in either graph must contain at least two common vertices, since otherwise the other graph could avoid at most one prescribed vertex. In particular each triangle has at least two corners in $C$.

**Edges at common vertices.** The two projections induce the same graph $F$ on $C$. Indeed if a vertex in $A$ pairs selected neighbors that both belong to $C$, the other projection must pair the same neighbors there. Only two labels occur on $C$ at most, since $l_1(\lambda)=l_2(\lambda)=1$ has two solutions in $\mathbb F_2^3$. Distinctness of neighbor labels at any vertex of $A$ makes $F$ bipartite. Also $F$ has no four-cycle as a subgraph of a projection without power-of-two cycles.

Both projections have order seven, so $r=a-14+t$. Let $Z$ count vertices of $A$ with no neighbor labeled $\gamma_p$ in $B$. The $3r-1$ edges above have distinct ends in $A$, giving
$$
 Z=a-(3r-1)=43-2a-3t.
$$

For $v\in C$ there are $d_{J_1}(v)$ midpoints in $A$ providing its incident edges in $J_1$, and likewise for $J_2$. Both sets lie in $N_H(v)$, so at least $d_{J_1}(v)+d_{J_2}(v)-d_H(v)$ midpoints serve twice. Exclude the $d_F(v)$ midpoints of common edges $vw$. Each remaining one has neighbors $v$, a vertex of $S_1\setminus S_2$ and a vertex of $S_2\setminus S_1$, since a common other end would give the same common edge in both projections. These three neighbors exhaust its degree, so it counts towards $Z$ and corresponds to just one $v\in C$. Hence
$$
 Z\ \ge\ \sum_{v\in C}\bigl(d_{J_1}(v)+d_{J_2}(v)-3-d_F(v)\bigr).
$$

If $t=3$, exactly two of the three common vertices in each graph are triangle corners since all three would form a triangle in $F$. Call those two $u,v$ and the remaining corner $w$. Both five-cycles avoiding $u$ and $v$ respectively must contain the third common vertex. Their intersection is the full spoke from the center to $w$, so the third common vertex is the center or the midpoint of this spoke. Thus $uv$ is the only edge of $F$, identifying the same pair of common corners in both graphs. Each common corner has degree three in each graph and degree one in $F$, contributing two to the bound. The third vertex has degree at least two in both graphs and zero in $F$, adding at least one. This gives $Z\ge5$, whereas $43-2a-9\le4$.

If $t=4$, then $Z=31-2a\le1$. The bipartite four-vertex graph $F$ has no four-cycle, so it is a forest with at most three edges. The sum of the degrees at the four common vertices is at least ten in each projection since every degree is at least two and at least two corners have degree three. Thus $Z\ge10+10-12-6=2$, again impossible. For $t\ge5$ the expression $43-2a-3t$ is negative. We can therefore choose an odd cycle in each projection with disjoint sets of $B$ vertices.

Their expansions cannot share a midpoint in $A$, since that would require four distinct neighbors in $B$. Both expansions avoid $p$ as $p\notin S_1\cup S_2$. Each has twice the length of an odd cycle, hence length two modulo four. This proves the second claim. The arguments here and for port avoidance are written proofs, with the small-order classification used as indicated above.

## Two paths among four specified ports

Retain the order and minimality hypotheses at the start. Except for the six-cycle and the eight-vertex graph of three length-three paths with the same ends, any four ports in any prescribed pairing can be joined in $H$ by two vertex-disjoint paths. By the [planar deficit-six classification](eg64-small-balanced-six-port-shores.zh.md), every other $H$ is nonplanar. We use only the hypotheses on $H$ itself. On the six-cycle, pair four ports alternately in cyclic order. In the eight-vertex graph, take the four internal vertices of two branches. Pair each vertex nearer the first common end with the vertex farther away on the other branch. To avoid the ends of the other pair, a path must leave the nearer port toward the first common end and the farther port toward the second. Both paths must use both common ends, making this pairing impossible as well.

Write the pairing as $(a,c),(b,d)$, ordered $a,b,c,d$ on an abstract circle. Take any vertex separation $(L,R)$ of order at most three with all four ports in $L$. Add a vertex $z$ adjacent to all six ports and keep it on the $L\setminus R$ side. Fix the two private sides and assign vertices of $L\cap R$ to the shores to minimize the number of crossing edges. Each assigned vertex has degree three in the augmented graph, so it meets at most one crossing edge. The only crossing edges missing the assigned vertices can join $z$ to the two unspecified ports. The resulting far shore $W$ therefore has at most five outgoing edges. All vertices of $W$ are cubic after adding $z$, so this count also equals the total deficit of $H[W]$.

If $H[W]$ has a cycle, take the 2-core of a cyclic component. Peeling leaves cannot increase the total deficit. The resulting bipartite graph has at most five vertices of degree two with all others cubic. Reduction at deficit five gives a smaller cubic graph than $H$ without a power-of-two cycle, a contradiction. Thus $H[W]$ is a forest. When nonempty, its boundary equals $|W|$ plus twice the number of components, so $|W|\le3$. The private side of $R$ lies in $W$, giving $|R|\le6$. The simple bipartite graph $H[R]$ has no four-cycle, so it is a forest or exactly a six-cycle. Both admit drawings in a disk with all separator vertices on the boundary. See [reduction at deficit five](eg64-four-defect-projection-rank.zh.md).

This holds for every separation needed. The two-paths theorem then implies that if no two vertex-disjoint paths have alternating ends, all of $H$ admits a disk drawing with $a,b,c,d$ in the prescribed order on the boundary. Nonplanarity rules this out. The alternating pairing of the four ports is precisely $(a,c),(b,d)$. See [the disk version of the two-paths theorem, Theorem 2.17](https://link.springer.com/content/pdf/10.1007/s00454-012-9413-9.pdf#page=15).
