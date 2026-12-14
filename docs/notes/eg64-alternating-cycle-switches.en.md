# Layer obstructions for low-deficit cycles and matching switches on 6- and 10-cycles

[中文原文](eg64-alternating-cycle-switches.zh.md) · [Catalogue](../library.en.md#n034) · [Lean scope](../lean.en.md)

> Written result. No complete Lean proof is claimed.

For a perfect matching $M$ of a cubic bipartite graph put $\delta_M(C)=|C|-2|C\cap M|$. When $\delta_M(C)=0$, edges of the simple cycle $C$ alternate in and out of $M$. Switching the two edge sets on $C$ gives another perfect matching.

## Three color matchings can simultaneously miss all power cycles at low deficit

For any finite connected simple cubic bipartite graph $G$ with a proper three-edge-coloring and any positive multiple $k$ of six, there is a finite connected cover of $G$ in which each of the three color matchings has both properties below.

* Every alternating cycle length is a multiple of $2k$.
* Every cycle of deficit two has length congruent to $2$ modulo $4$.

Thus no cycle of deficit at most two for any color matching has power-of-two length. This obstruction can occur even when considering all three disjoint perfect matchings together or allowing alternating switches up to any fixed length in advance. Simply choose $2k$ above the allowed length. [Conditions for linearly many bounded low-deficit witnesses for each matching](eg64-matching-defect-cycle-packing.zh.md)

**Proof.** Label base edges from left to right by color with $0,e_1,e_2\in(\mathbb Z/k)^2$. Use vertices $(v,x)$ in the cover and lift an edge $uv$ from left $u$ to right $v$ to $(u,x)(v,x+t)$ for its label $t$. Choose any connected component of this finite cover. Each vertex still sees all three colors, and connectedness of the base ensures a surjective covering.

Fix the matching of label $t$. Identify its matched pairs, recording the left vertex's coordinate. Traversing another color from left to right and returning by the matching edge increases the coordinate by $s-t$. A linear functional $(\mathbb Z/k)^2\to\mathbb Z/k$ takes both possible increments to one. For $t=0,e_1,e_2$ take respectively $x_1+x_2,-x_1,-x_2$. Each such directed step advances by one layer.

In the appropriate orientation an alternating cycle gives a closed directed route. The number of steps is a multiple of $k$ and each step uses two actual edges. On a cycle of deficit two precisely one vertex on each side has its matching edge unused. These two vertices split the cycle into paths directed from the left end toward the right end, alternating internally. If the two paths use $r,s$ nonmatching edges respectively, they start and end in the same matched pairs, giving $r\equiv s\pmod k$. Their combined length is $(2r-1)+(2s-1)$, congruent to $2$ modulo $4$. This does not exclude other power cycles in the base or its cover.

## When 6- and 10-cycles can be made alternating

Let $G$ be a finite connected simple cubic bipartite graph and $C$ a $2r$-cycle. Some perfect matching makes $C$ alternating exactly when $G-V(C)$ has a perfect matching. In that case one fixed exterior matching works with either alternating choice on $C$.

**Proposition.** If $C$ cannot be made alternating, there is a connected set $H$ disjoint from $C$ with color classes differing in size by one. All edges leaving $H$ from its larger class end on $C$. If there are $x$ of them, then

$$3\le x\le r,\qquad |\partial H|=2x-3\le |C|-3.$$

If $G$ has no 4-cycle and $|C|=6$, or no 4- or 8-cycle and $|C|=10$, then $H$ has cycle-space dimension at least two. Thus in the first case every 6-cycle can be made alternating if there is no three-edge cut with cycles on both sides. In the second, the same holds for every 10-cycle if no cut of size at most seven has cycles on both sides.

**Proof.** The two classes remain equal after deleting $C$. Take an inclusion-minimal Hall obstruction $S$ on one side and let $T$ be its neighborhood in the remainder. Removing any vertex of $S$ eliminates the violation, so $|T|=|S|-1$, including the singleton case. The graph $H=G[S\cup T]$ is connected, since otherwise some component gives a smaller obstruction. All edges leaving $H$ from $S$ go to $C$. Each cycle vertex of the corresponding color has room for at most one edge beyond its two cycle edges, so $x\le r$. The difference of the cubic degree sums is $x-y=3$, where $y$ counts edges leaving the other class, giving the cut size.

For a 6-cycle any two same-colored cycle vertices have a two-edge arc between them. They cannot share a neighbor in $S$ since that would give a 4-cycle. For a 10-cycle the shorter arc has length two or four. Length two gives the same obstruction, while for length four the complementary six-edge arc closes an 8-cycle. Thus each vertex of $S$ has degree at least two inside $H$ in either case. Hence $|E(H)|\ge2|S|$ and $|V(H)|=2|S|-1$, giving cycle-space dimension at least two by connectivity. The other side contains $C$. If both shores are required to be connected, absorb into $H$ all components of $G-H$ except the one containing $C$. Each has an edge to $H$, giving connected shores without increasing the cut. ∎

## Deleting an even set in general cubic graphs

Let $G$ be a finite simple 3-edge-connected cubic graph, $X$ a nonempty vertex set of even order and $b=|\partial_G X|$. If $G-X$ has no perfect matching, Tutte's theorem gives $S\subseteq V(G)\setminus X$ with at least $q\ge s+2$ odd components in $G-(X\cup S)$, where $s=|S|$. Here $|V(G)\setminus X|$ is even. Index the odd components by $O$ and the even components by $J$. Let $e(S,X)$ count edges between the sets and $e(S)$ edges internal to $S$. Then

$$
\sum_O (|\partial O|-3)+\sum_J|\partial J|+2e(S)+2e(S,X)+3(q-s-2)=b-6. \tag{1}
$$

Indeed, there are no edges between components and their total boundary is $3s+b-2e(S)-2e(S,X)$. Each nonempty component is a proper set in $G$. Each odd one costs at least three boundary edges, and each even one at least four since its boundary is even. All terms in (1) are nonnegative. For an even cycle $C$ take $X=V(C)$. With $h$ chords we have $b=|C|-2h$, so each chord decreases the right side by two.

**Matching extension at small cuts.** If $b\le5$, then $G-X$ has a perfect matching. If $b=6$ and $G-X$ has no perfect matching, then $q=s+2$, the set $S$ is independent and sends no edges to $X$, there are no even components, and each odd component has boundary three. If every three-edge cut in $G$ has a singleton shore, these odd components are all singletons since their complements contain at least two vertices of $X$. Cyclic 4-edge-connectivity in the sense of no cut of size at most three with both shores cyclic gives the same condition here. In a cubic graph an induced forest on $U$ with $a$ components has $|\partial U|=|U|+2a$, so a forest with boundary three is a singleton. Now $G-X$ is bipartite with sides $S$ and the $s+2$ singletons. Every vertex on the first side retains degree three in $G-X$.

**Minimum cubic counterexamples.** Suppose $G$ has minimum order among cubic counterexamples, is 3-edge-connected and every three-edge cut has a singleton shore. Then every nonempty even $X$ with $b\le6$ and $|V(G)\setminus X|\ge6$ leaves a perfect matching after deletion. In particular **any** perfect matching in $G[X]$ extends to the whole graph. Only $b=6$ remains. A bipartite obstruction as above has order $2s+2\ge6$ and hence $s\ge2$. Its sides have sizes $p=s,q=s+2$, with left degrees three and right degrees at most three and no power cycle. The cited reduction gives a cubic counterexample on at most $2s$ vertices, a contradiction. [The $p+2$ independent-set neighborhood reduction](independent-expansion.zh.md)

In particular every 6-cycle in such a minimum cubic counterexample can be made alternating, and the same exterior matching works for both choices. A chord gives $b\le4$. Otherwise $b=6$. In the latter case an obstruction with $s=0$ leaves just two exterior isolates, each attached to three cycle vertices. Two attachments of the same parity give a 4-cycle. For $s=1$ the exterior is a three-leaf star with each leaf joined to two cycle vertices. Same-parity attachments again give a 4-cycle, so each leaf sees exactly one even position. Join any two even positions by a four-step exterior path via distinct leaves and the star center, and close along the four-step cycle arc to obtain an 8-cycle. No separate finite lower bound on the counterexample order is needed.

This also gives two simultaneous choices. For any six-edge cut with at least six vertices on each shore, take a perfect matching on each shore. Their union avoids all six cut edges. Four-edge cuts need only (1), with no shore size condition. For any three-edge simple path with at least six vertices outside it, its four vertices have at most six outgoing edges. The first and last path edges form an internal perfect matching and therefore extend simultaneously.
