# Three cycle lengths through a cut vertex and a reduction to 2-connectivity

[中文原文](eg64-cut-vertex-leaf-spectra.zh.md) · [Catalogue](../library.en.md#n063) · [Lean scope](../lean.en.md) · [Computations](../../computations)

> Written and computational evidence. No complete Lean proof is claimed.

Write $\mathcal P=\{4,8,16,\ldots\}$. A counterexample is a finite simple graph of minimum degree at least three with no simple cycle of length in $\mathcal P$.

**Theorem.** Suppose a minimum-order counterexample has a cut vertex $v$. If some leaf block $B$ admits at most three different lengths of simple cycles through $v$, then three copies of $B-v$ give a 2-connected counterexample of order at most $3|V(B)|-1$. Consequently, if counterexamples exist but none is 2-connected, each of the two leaf blocks of every minimum-order counterexample has at least four cycle lengths through the cut vertex.

## Two individual path lengths after deleting the root

A minimum-order counterexample with a cut vertex consists of two 2-connected blocks of order $b$ meeting at the unique cut vertex $v$. It has order $2b-1$. Fix a block $B$. Its root $v$ has exactly two neighbors $s,t$ in it, and the remaining vertices have degree at least three in the block. This decomposition needs only minimality in the number of vertices. Under secondary minimization of the edge count, Theorem 2.3 of Ducoffe–Dumitru also gives degree three for both $s,t$ in the original graph. [Proof for minimum order](eg64-two-pole-leaf-blocks.zh.md) · [Ducoffe–Dumitru, Theorem 2.3](https://arxiv.org/html/2609.28594v1#S2)

Let $H=B-v$ and let $L$ be the set of edge lengths of its simple $s,t$ paths. The cycle lengths through the root form $R=L+2$, so $(L+2)\cap\mathcal P=\varnothing$. The graph $H$ is connected, its two ports have degree at least two and all other vertices have degree at least three. Suppressing the degree-two root in $B$ gives the 2-connected simple graph $H+st$. Indeed, after deletion of a nonport one can replace the two steps via $v$ by $st$. After deletion of a port, $v$ has degree at most one, so removing it preserves connectivity among the remaining vertices. The rooted path theorem of Gao, Huo, Liu and Ma gives two members of $L$ differing by one or two. [Rooted path theorem, Theorem 3.1 with $k=2$](https://arxiv.org/pdf/1904.08126#page=5)

There is a $P\in L\cap\mathcal P$. First delete $st$ if present, then identify $s,t$. The ports have no common neighbor, as that would yield a 4-cycle through $v$ in $B$. Thus every other vertex still has degree at least three and the merged vertex has degree at least two. If its degree is two, take two copies of the quotient meeting only at this vertex. The result has minimum degree at least three and order at most $2(b-2)-1<2b-1$. If the merged vertex already has degree at least three, one copy suffices. By minimality there is a power cycle. It lies in one quotient and must enter the merged vertex by one original port and leave by the other, since otherwise $H$ would already have a cycle of the same length. Splitting the vertex gives the desired path.

Also $Q-1\in L$ for some power of two $Q\ge2$. If $st\in E(H)$ take $Q=2$. Otherwise adding $st$ raises both port degrees by one, so the graph on $b-1$ vertices has minimum degree at least three. Its power cycle must use the new edge, leaving a path of length $Q-1$.

## Closing up two or three copies

For $r=2,3$ arrange $r$ copies of $H$ in a ring. Identify $t$ of copy $i$ with $s$ of the next copy, or keep them distinct and add a joining edge. If $j$ joins use edges, cycles crossing the copies have lengths in $rL+j$, where $rL$ is the $r$-fold sumset. When $r=2,j=0$ and both copies have a port edge, merge the parallel edges. This only invalidates length two obtained by taking both direct port edges. All tests for lengths at least four are unchanged.

These graphs are 2-connected and have minimum degree at least three. An edge join increases both degrees by one. Identification combines two vertices of degree at least two, giving degree at least three even if the same port edge is merged. If a nonport $z$ is deleted inside a copy, each remaining component there contains a port since $B-z$ is connected. The other copies supply a detour between the ports. Deleting a port or an identified join removes at most one port from each affected copy. Its remaining vertices can reach the other port, with connectivity supplied by the surviving chain of copies. A cycle in a single copy is an old cycle. Any other simple cycle must traverse a terminal path in each successive copy and all the joining edges.

Every two-copy construction has at most $2b-2$ vertices. Minimality gives

$$
(2L+j)\cap\mathcal P\ne\varnothing\qquad(j=0,1,2).
$$

We can also use the two different sides of the original graph with their roots removed and replace the doubled spectrum by the sum of the two spectra. If any three-copy ring avoids power cycles, we have a 2-connected counterexample of order at most $3b-3$. Alternatively, take three copies of $H$, join each $s$ to a new vertex $U$ by an edge and each $t$ to another new vertex $V$. This graph has $3b-1$ vertices, is 2-connected and has degree three at both new vertices. The crossing lengths are precisely $2L+4$, since each crossing cycle uses two independent $U,V$ branches. Thus if none of the three-copy constructions gives a 2-connected counterexample, then

$$
(3L+j)\cap\mathcal P\ne\varnothing\quad(j=0,1,2,3),
\qquad (2L+4)\cap\mathcal P\ne\varnothing .
$$

**Two lengths can be handled directly.** Since $2L+1$ contains an even number, $L$ contains both parities. When $|L|\le2$, write $L=\{P,o\}$ with $P\in\mathcal P$ and $o$ odd. There must be a power of two in $2L+2$. The only candidate is $2o+2$ since $2P+2=2(P+1)$ has an odd factor greater than one. Hence $o+1=Q$ is a power of two. The only even number in $2L+1$ is $P+o+1=P+Q$, which can be a power of two only if $P=Q$. Thus $L=\{P-1,P\}$ and $R=\{P+1,P+2\}$. Identifying all joins of three copies gives crossing lengths in $[3P-3,3P]\subset(2P,4P)$ and therefore a 2-connected counterexample.

## Checking three lengths over unbounded integers

Suppose $|L|=3$. Using the two individual paths above, write $L=\{x,y,z\}$ with $x\in\mathcal P$ and $y+1$ a power of two at least two. These two lengths have opposite parities. Use the following necessary conditions.

1. The three numbers are distinct positive integers with two differing by one or two.
2. For $a\in L$, $a+2\notin\mathcal P$.
3. $(2L+j)\cap\mathcal P\ne\varnothing$ for $j=0,1,2,4$, and $(3L+j)\cap\mathcal P\ne\varnothing$ for $j=0,1,2,3$.

The only set satisfying these conditions is $\{1,3,4\}$. Here is a reproducible finite-state proof. For fixed $r,j$ the third condition is a finite disjunction of tests of the form

$$
ix+ky+(r-i-k)z+j\in\mathcal P,\qquad i,k\ge0,\quad i+k\le r.
$$

Read the bits of $x,y,z$ simultaneously from least to most significant, with eight possibilities per column. For an integer linear expression $f=\sum a_i x_i+c$ initialize the carry at $c$. On reading $(e_1,e_2,e_3)$, add $\sum a_i e_i$ to the old carry and perform Euclidean division by two. The remainder is the current bit of $f$ and the quotient is the new carry. This also handles equality to zero with negative coefficients or constants. An equality test fails permanently on the first one bit. A power test records whether a one has already appeared, failing permanently if a one appears too early or a second one occurs. At the end of input use the carry for all remaining high bits. Equality needs carry zero, and a power requires exactly one one bit meeting the minimum position threshold. The position counter can be capped at two.

The carry range is finite since an update adds a bounded quantity and then divides by two. Combine the test states and search breadth first from the empty input. Discard a state if every test of some required disjunction has failed permanently. Acceptance checks all the conditions above, including distinctness and positivity, and requires that the numbers do not all belong to $\{1,3,4\}$. The program exhausts $263$ reachable unpruned states with no acceptance. Every nonnegative integer triple has a finite encoding, so there is no bound on word size or values. Direct substitution verifies $\{1,3,4\}$, for instance $2L$ contains $4,5,6,7,8$ and $3L$ contains $5,6,7,8$. [Unbounded binary check](../../computations/verify_leaf_block_spectrum.py)

Finally the original block excludes this set. The condition $1\in L$ means $st$ is an original edge, so a simple $s,t$ path of length three gives a 4-cycle with it in $H$. Hence some three-copy construction gives the required 2-connected counterexample. ∎

## Restrictions on terminal paths of actual leaf blocks

In any minimum-order counterexample with a cut vertex, all four neighbors of $v$ are cubic. This too follows from order minimality alone. If a neighbor $s$ has degree at least four, deleting $vs$ leaves $v,s$ of degree at least three and preserves connectivity and the absence of power cycles. The only remaining root edge $vt$ in that block is now a bridge of a counterexample of the same order. But minimum-order counterexamples are either 2-connected or two 2-connected blocks meeting at one vertex, both bridgeless. Thus $s,t$ each have degree two in $H$.

**Chain of blocks.** If $H$ has a cut vertex, its blocks form a chain from $s$ to $t$. Indeed, since $H+st$ is 2-connected, every leaf block of the block-cut tree must contain $s$ or $t$ as a noncut vertex so that adding $st$ can connect that branch. The tree is therefore a path. Neither end block is a bridge, as the corresponding port would have degree one in $H$. Let $k\ge2$ be the number of nonbridge blocks. Then

$$
|L|\ge 2k+1.
$$

For a nonbridge block $J$ take its entry and exit vertices $x,y$ as terminals. Both have degree at least two and every other vertex retains all its original edges in $J$, hence has degree at least three. Another nonbridge block contributes at least two vertices outside $J$, so $|V(J)|+1<b$. Write $M$ for the terminal path spectrum of $J$. If $xy$ is an edge, $1\in M$ and Theorem 3.1 of Gao et al. gives two paths of distinct lengths each at least two, so $|M|\ge3$. If $xy$ is absent, identifying the terminals gives a vertex of degree at least three since they have at most one common neighbor. Only this possible common neighbor can drop to degree two. When necessary glue two copies there. The resulting graph has order below $2b-1$, so $M$ contains an element of $\mathcal P$. Adding $xy$ similarly forces an element of $\mathcal P-1$. Finally add a parallel two-step path $xzy$ outside $J$, leaving only $z$ of degree two. Identify two copies at $z$ to get order $2(|V(J)|+1)-1<2b-1$, so $M$ also meets $\mathcal P-2$. The three residues modulo four are $0,3,2$, again giving $|M|\ge3$. [Gao et al., rooted path theorem and length convention for admissibility](https://arxiv.org/pdf/1904.08126#page=5)

Terminal paths in different nonbridge blocks are independent choices and each bridge contributes one step. For finite nonempty integer sets, $|A+D|\ge|A|+|D|-1$, by increasing the summand in $A$ first and then that in $D$. Repeated addition yields $|L|\ge1+\sum_J(|M_J|-1)\ge2k+1$. In particular any actual four-element terminal spectrum requires $H$ itself to be 2-connected.

**The root on a triangle.** If $st\in E(H)$ and $|L|\le4$ we can still construct a 2-connected counterexample. Let $x$ be the unique neighbor of $s$ other than $t$ in $H$, and $y$ the corresponding neighbor of $t$. If $x=y$ we get the 4-cycle $v,s,x,t$, and if $xy$ is an edge we get $s,x,y,t$. Thus $x,y$ are distinct and nonadjacent. Put $J=H-\{s,t\}$ with $x,y$ path spectrum $M$. Then $J+xy$ is 2-connected, obtained by successively suppressing the two degree-two vertices on $x-s-t-y$ in the 2-connected graph $H=H+st$. In $J$ both $x,y$ have degree at least two and all other vertices degree at least three, with

$$
L=\{1\}\cup(M+2),\qquad (M+4)\cap\mathcal P=\varnothing .
$$

Identify or join the terminals of $J$ as above to obtain $P,Q-1\in M$ for $P,Q\in\mathcal P$. Since $L$ contains a $K\in\mathcal P$, we have $K-2\in M$. The three residues modulo four differ, and $|M|\le3$, so $M=\{P,Q-1,K-2\}$. As $P+4$ cannot be a power of two, $P\ge8$. Close two copies of $J$ with just one edge join. Their order is below $2b-1$, so $2M+1$ contains a power of two. Modulo four the only possibility is $P+(Q-1)+1$, forcing $P=Q$.

When $K\ge8$, the only multiples of four in $3M$ are $3P,P+2K-4,2P+K-4$. The last two exceed four and equal four modulo eight, so none of the three is a power of two. Closing three copies of $J$ by identification yields a 2-connected counterexample. When $K=4$, $M=\{2,P-1,P\}$ and the multiples of four in $3M+1$ are just $3P,P+4$, again neither a power. Use a three-copy ring with one edge join. The 2-connectivity proof above applies since $J+xy$ is 2-connected and both terminals have degree at least two. Thus if counterexamples exist but no 2-connected one exists, a four-element $L$ must come from a block whose root is on no triangle.

**Longest terminal path.** Every actual leaf block satisfies $h=\max L\ge10$. Glue two copies of $B$ at $v$. The graph has minimum degree at least three and no 4- or 8-cycle. An existing circumference theorem gives a cycle of length at least seventeen, all in one copy of $B$. Cycles through $v$ have length at most $h+2$. For a cycle $C$ in $H$, use Menger's theorem in the 2-connected graph $H+st$ to connect $s,t$ by disjoint paths to distinct points of $C$, allowing trivial paths for starting points already on $C$. Neither path can use $st$. Stop at the first contacts with $C$. Taking the two arcs of $C$ in turn gives terminal paths, so $|C|\le2h$. This excludes $h\le8$. [A cycle of length at least seventeen and the finite check](foundry-circumference.zh.md)

Suppose $h=9$. The long cycle must lie in $H$ and have length seventeen or eighteen. The two terminal paths have total length $|C|$ plus twice the total connector length, at most eighteen. Thus the connectors are trivial and $s,t$ split $C$ into paths of lengths eight and nine or nine and nine. Their interiors lie in different components of $H-\{s,t\}$. Otherwise take a cross path meeting the two arcs only at its ends. The two crossing choices give terminal paths of total length $|C|$ plus twice the cross path length, at least nineteen, contradicting the upper bound nine on each.

Take the component $J$ containing the interior of a nine-step path. The two ports each have degree two, so each has exactly one neighbor in this component, say $x,y$ respectively. The nine-step path gives a simple seven-step $x,y$ path in $J$. If $xy$ is an edge this gives an 8-cycle. Otherwise in $J$ the terminals each have degree at least two and all other vertices degree at least three. Identifying $x,y$ produces degree at least three there, with at most one common neighbor dropping from degree three to two. If necessary identify two copies at that neighbor. The order stays below $2b-1$. Minimality forces a power-length $x,y$ path in $J$. Its length is at most seven since adding $sx,yt$ gives a terminal path in $H$, so its length is four. Restoring $s,t$ and closing in two steps via $v$ gives an 8-cycle, a contradiction. Thus for example $\{3,4,7,8\}$ and $\{3,4,7,9\}$ cannot be terminal spectra of actual leaf blocks.

## Boundedly many terminal lengths give bounded treewidth

For each positive integer $m$ there is a $w(m)$ such that any finite simple graph $H$ with distinct vertices $s,t$ for which $H+st$ is 2-connected and the simple $s,t$ paths have at most $m$ distinct lengths satisfies $\operatorname{tw}(H)\le w(m)$.

Take $k=2m+4$ copies of $K_4-e$ with their degree-two vertices as left and right ports. Join each right port to the next left port by an edge in cyclic order to obtain a planar cubic graph $D_k$. In any subdivision each complete $K_4-e$ piece admits at least two terminal lengths. Write $u,v$ for the degree-three branch vertices and $c>0$ for the length of the central $uv$ branch. The two terminal paths using just $u$ or just $v$ have total length exactly $2c$ less than the sum for the paths using both in the orders $u,v$ and $v,u$. Thus the four paths cannot all have the same length.

A $D_k$ minor in $H$ yields a subdivision of $D_k$. Indeed in each cubic branch set take a minimal tree joining the three specified edge ends. The median gives three internally disjoint paths to them, allowing coincident ends and trivial paths. In $H+st$ take two disjoint connectors from $s,t$ to this subdivision, stopping at distinct first contacts $x,y$. Neither connector uses the possible virtual edge $st$.

One can travel from $x$ to $y$ along the ring subdivision through at least $(k-2)/2$ complete diamonds. If the points lie in different parts, view the ring as alternating diamonds and joining paths with shared ports assigned to the diamonds. Discount at most two diamonds containing $x,y$, choose the direction with more complete diamonds and connect within each end part to the relevant port. If both points belong to one diamond, its 2-connectivity gives disjoint paths from $x,y$ to distinct ports, then route around the other $k-1$ diamonds. If both are internal to one joining path, go out to its opposite ends and around the remainder.

Fix a short and a long choice in each complete diamond traversed. Starting with all choices short, change them to long one at a time. The total length increases strictly at each change. With the original connectors these give more than $m$ terminal lengths, a contradiction. Thus $H$ excludes the fixed planar minor $D_k$. The planar minor exclusion theorem of Robertson–Seymour gives a uniform treewidth bound. [Robertson–Seymour, Graph Minors V](https://www.sciencedirect.com/science/article/pii/0095895686900304)

One can control this bound directly with a grid on $O(m)$ vertices. Let $q$ be the least positive even integer at least $\sqrt{2m+4}$. Use $q^2$ diamonds, still enough for the preceding argument. Arrange them in $q$ rows of $q$ in serpentine order. Put the centerline of row $i$ at $h_i=3i+1$, $0\le i<q$. Diamond $j$ occupies horizontal coordinates $4j+1$ to $4j+3$, with its ports at the endpoints on the centerline. Its two outer paths step up or down once, go two steps horizontally at height $h_i+1$ or $h_i-1$ and return to the other port. Join their midpoints by a vertical path of length two at $4j+2$. Connect consecutive diamonds along the centerline. At row changes use vertical lines $x=4q$ and $x=0$ alternately to join the corresponding right or left ports of consecutive rows. Since $q$ is even the two ends are on the left. Close along the exterior line $x=-1$ with horizontal paths at both ends. The branches meet only at the specified ends. This subdivision lies in a grid of $3q$ rows and $4q+2$ columns. Thus $w(m)=f(4q+2)$ works for any treewidth threshold $f(g)$ guaranteeing a square grid minor of side $g$. Known grid theorems give computable polynomial upper bounds. [Chuzhoy–Tan, quantitative excluded grid theorem](https://arxiv.org/abs/1901.07944)

In the cut vertex problem, if a leaf block has at most $m$ cycle lengths through the root, duplicate it and identify the roots. The resulting counterexample has the same order and treewidth at most $w(m)+1$. To restore $B$ from a tree decomposition of $H$, add $v$ to every bag. Join the two decompositions by an edge between bags containing the root. This reduction works for every fixed $m$. The graph obtained may still have a cut vertex.

## Joining different leaf blocks between two trees

Take a finite tree $T$ with at least three leaves and every nonleaf cubic. At each leaf $i$ choose a rooted block $B_i$ of the preceding form, possibly different at different leaves. Write $H_i$ for the piece after deleting the root, $s_i,t_i$ for its ports and $L_i$ for its terminal spectrum. Take two disjoint copies of $T$ and identify $s_i$ with leaf $i$ in the first tree and $t_i$ with the corresponding leaf in the second. The simple graph obtained has minimum degree at least three and maximum degree at most the maximum of $3$ and the maximum degrees of all $B_i$. A tree edge at a port replaces its original root edge.

This graph is 2-connected. Deleting a nonleaf of a tree leaves branches each containing an original leaf, so each branch can reach the other intact tree through its piece. Deleting a port removes just a leaf of the corresponding tree, the trees remain joined through other pieces and the affected piece still connects to its other port. If a nonport of a piece is deleted, each remaining component there contains a port, and other pieces still join the trees.

Apart from cycles internal to individual $H_i$, the cycle lengths are precisely

$$
\bigcup_{i\ne j}\left(L_i+L_j+2d_T(i,j)\right).
$$

Indeed, a simple cycle leaving a piece uses a terminal path in each piece visited. Let $I$ be its leaf set. In each tree the edges used form a subgraph with odd-degree vertex set exactly $I$. There is at most one such edge set in a tree, since a nonempty symmetric difference would be a nonempty even edge set in a forest. Thus the two trees use corresponding edges, with maximum degree at most two on the cycle, giving the same pairing of leaves in $I$. Each pair already closes separately in the two trees with its two terminal paths. A simple cycle can contain only one pair. Conversely take the same leaf-to-leaf path in both trees and any corresponding pair of terminal paths.

For example take the four-leaf tree with adjacent cubic vertices each incident with two leaves. At the two leaves sharing each neighbor place one block of each type, with root spectra $R_B,R_C$. The graph is a 2-connected counterexample exactly when both of the following sets avoid $\mathcal P$.

$$
R_B+R_C,\qquad
(R_B\cup R_C)+(R_B\cup R_C)+2.
$$

Two leaves with a common neighbor are at distance two, and leaves on different sides are at distance three, with $R_i=L_i+2$. This criterion therefore allows the two-pole construction using a single type to have a power cycle already. For arbitrary leaf blocks with four or more root lengths these methods still require tests of the actual terminal spectra. Unconditional reductions from general counterexamples to 2-connected ones and then to 3-connected ones remain open.
