# §§6.1–6.8 · Prescribed ears, lengths and bipartite reduction

[中文](reductions.zh.md) · [Contents](../index.en.md) · [Lean scope](../lean.en.md) · [← §5](constructions.en.md) · [§§6.9–6.13 →](separators.en.md)

> The main results of §§6.1–6.7 are written. Lean proves the bipartite reduction with three low degrees, strict independent set expansion and survival of an odd cycle after deleting an edge in §6.8.

## Graph classes and proof guide

| Hypotheses or object | Conclusion | Argument and details |
| --- | --- | --- |
| $\delta(G)\ge3$, treewidth at most 3 or pathwidth at most 4 | A 4-, 8- or 16-cycle | Record paired endpoints and partial path lengths at bags. Enumerate reachable states under introduction, forgetting and joining. [Treewidth](../notes/treewidth-three.zh.md) · [Pathwidth](../notes/pathwidth-four.zh.md) |
| $\delta(G)\ge3$, diameter at most 4 | A 4-, 8- or 16-cycle | Build neighborhoods layer by layer under the distance constraint, discard states with target cycles and account for the triangle case. [Proof and checks](../notes/diameter-cycles.en.md) |
| $\delta(G)\ge3$, bipartite, Euler genus at most 6, or at most 8 if cubic | A power cycle | Count hexagonal faces by Euler's formula and combine a finite tiling check with order lower bounds. [Surfaces](../notes/surface-girth.zh.md) |
| A finite connected simple cubic bipartite Pfaffian graph | A 4- or 8-cycle avoiding any prescribed vertex | Induct on tight 3-edge cuts. At a 2-edge cut close with an edge. An odd subdivision with perfectly matchable complement preserves the Pfaffian property. Use a published brace theorem on irreducible blocks and an explicit 8-cycle for the Heawood graph. [Proof and references](../notes/pfaffian-cubic-bipartite.zh.md) |
| Cubic, with a spanning factor of 9-cycles and simple quotient after contraction | A power cycle | Test four returns together at the final nonagon. All eight cases left by single and double returns have a 32-cycle. [Nonagons](../notes/nonagon-factor-fans.zh.md) · [Check](../../computations/verify_nonagon_fan.py) |
| 2-connected, $3\le\delta(G)\le\Delta(G)\le b$ with $b$ fixed | In a counterexample, for each fixed $\epsilon>0$ there are $\Omega_{b,\epsilon}(n^{11/12})$ disjoint connected sets $U$ of size at most $N(b,\epsilon)$, each with at most $\epsilon\vert U\vert^{11/12}$ edges leaving it in the original graph | Keep original degree labels through deletions. Separate low-deficit sets from branches with just one vertex of attachment. [Small cuts and reduction](../notes/bounded-shores.en.md) |
| Connected, $\delta(G)\ge3$, vertex- or edge-transitive | A counterexample satisfies $\vert B(x,r)\vert\le Cr^{11}$ for all $x$ and integers $r\ge1$, hence has diameter at least $c n^{1/11}$, for absolute $c,C$ | Lift a small cut to a set in a transitive group, count translate intersections to bound ball volume, and apply the volume propagation theorem of Tessera–Tointon. For edge-transitive graphs with unequal degrees on the two sides first project two-step paths on one side to control maximum degree. [Proof and normal orbits](../notes/transitive-growth-obstruction.zh.md) |
| Fixed maximum degree $\Delta$, $\delta(G)\ge3$ | Either a power cycle or three internally disjoint paths with the same ends and at most $b_\Delta$ edges in total, for a constant depending only on $\Delta$ | In the absence of a small theta, construct expanding regions for routing and adjust lengths with short paths. Even girth above $b_\Delta$ suffices. [Fixed threshold](../notes/fixed-short-theta.zh.md) |
| Sufficiently large $n$, $\delta(G)\ge3$, arbitrary maximum degree | Even girth above $C\log_2\log_2 n$ for an absolute $C$ forces a power cycle | Split high-degree vertices and compare spectral growth of nonbacktracking walks with collisions after projection. [Proof](../notes/high-even-girth.zh.md) · [Spectral lemma](../notes/high-girth-core.zh.md) |
| $\delta(G)\ge3$, with a vertex-transitive group of automorphisms whose derived subgroup is nilpotent | A power cycle, of length at most 32 if the derived subgroup is abelian | Pass to the orbits of a normal subgroup and lift specified paths or cycles in the cover. [Nilpotent case](../notes/nilpotent-by-abelian-transitive.zh.md) · [Abelian case](../notes/metabelian-transitive.zh.md) |
| A minimum-order cubic counterexample $G$ with adjacency matrix $A$ | For each induced forest on $F$ and every vertex $v$, $\operatorname{rank}_{\mathbb F_2} A[V\setminus\{v\},F]=\vert F\vert$ | A dependence gives a nonempty support of even internal degrees in a forest, hence an independent set. Pair two-step paths through outside vertices, compress to edges and close degree deficits to get a smaller counterexample. [Reduction](../notes/forest-adjacency-rank.zh.md) |

A [heptagon factor](../notes/heptagon-factor-turns.zh.md) in a cubic graph allows any simple quotient, even a loopless quotient in which triangles and pentagons avoid parallel edges. For pieces of lengths five to $M$, [mixed polygons](../notes/mixed-polygon-periodic.zh.md) require a simple quotient of girth at least $24M$. There is a logarithmic threshold in the [equal-length case](../notes/polygon-factor-girth.zh.md). The last row above minimizes order within the cubic class.

<a id="sec-6-1"></a>

## 6.1. Power-length external ears on triangles and pentagons

Here a minimum counterexample has least order among **all** counterexamples of minimum degree at least three. Contraction can change regularity. Ducoffe and Dumitru proved in Lemma 2.1 that every edge outside triangles belongs to a $(2^k+1)$-cycle. They allow $k=1$ for triangle edges. Contracting a whole triangle or pentagon gives a witness with two possible closing lengths. [Paper, p. 2](https://arxiv.org/pdf/2609.28594#page=2) · [Ears from identification](../notes/dyadic-ears.en.md)

**Proposition 6.1.** Given $m$ vertex-disjoint triangles or pentagons in a minimum counterexample, retain or replace each to obtain $m$ vertex-disjoint triangles or pentagons $Q_1,\ldots,Q_m$. For **each prescribed** member $Q$ there are distinct vertices $u,v$ on $Q$ and a simple $u,v$ path $P$ internally avoiding $Q$ of length $p=2^k$, $k\ge2$. If $q=|Q|$ and the shorter arc between the ends has length $a$, there are two simple cycles sharing this $P$, of lengths $p+a$ and $p+q-a$. For a triangle the lengths are $p+1,p+2$, and for a pentagon they are $p+1,p+4$ or $p+2,p+3$.

**Proof.** A counterexample has no 4-cycle. A vertex off a triangle sees at most one corner, since two would give a 4-cycle via the third. Every corner has an outside neighbor, so contracting the triangle and simplifying leaves minimum degree at least three. A pentagon is chordless, since a chord with a three-edge arc gives a 4-cycle. An outside vertex sees at most two corners, adjacent when there are two, since otherwise a two-edge arc gives a 4-cycle. Thus there are at least $\lceil5/2\rceil=3$ distinct outside neighbors and each loses at most one degree in contraction. The only obstruction is an originally cubic outside vertex $z$ adjacent to consecutive corners $u,v$. Replace the pentagon by the triangle $zuv$ in this case.

This replacement preserves the size of the packing. The vertex $z$ cannot lie on another selected cycle as this would require two edges there and two to the pentagon. Nor can two different replacements use the same $z$, again by cubicity. Each $Q$ can now be contracted **individually**. The smaller graph has minimum degree at least three and by minimality has a simple cycle of length $p=2^k$. It must pass through the contracted vertex. Restore its incident edges. If they attach at a single original vertex we already have a $p$-cycle, so they attach at distinct $u,v$. The other vertices lie outside $Q$, giving $P$. Close by each arc of $Q$. Paths for different members may intersect and the exponents may differ. ∎

**Shortening by one or two steps.** Suppose a section of $P$ could be replaced by a simple path with the same ends, its interior avoiding all of $P\cup Q$, saving exactly $a$ or $q-a$ steps. The corresponding arc would close a $p$-cycle. Both savings are therefore forbidden. More generally, $a$ separated sections each admitting a one-step saving by mutually internally disjoint replacements avoiding $P\cup Q$ would do the same. Since $a\le2$, a triangle ear admits no such one-step saving, and a pentagon ear admits at most one independent saving of one step. This concerns the specified ear.

**General counterexamples.** Put $L=\lceil200000\log_2\log_2(15n)\rceil$. A written counting argument gives the following alternative in a sufficiently large counterexample. There are linearly many disjoint triangles or pentagons, or $\Omega(n/L)$ disjoint even cycles of length at most $2L$. If a small set meets both types of cycle, use it to close internally disjoint paths of lengths $2,4,8$. The remaining 2-core retains enough cubic vertices after breaking short odd cycles to apply the fiber count of Theorem 4. Use the union of vertex sets from two maximal packings to obtain the alternative. In a sufficiently large **minimum** counterexample the first case now gives linearly many disjoint cycles with the ears of Proposition 6.1. The ears need not simultaneously avoid the other pieces. [Counts, constants, heptagons and nonagons](../notes/short-cycle-vertex-transversal.zh.md)

**Packings of arbitrary lengths.** In any simple graph of minimum degree at least three without 4- or 8-cycles, given disjoint cycles $C_1,\ldots,C_m$ one can find disjoint cycles $Q_1,\ldots,Q_m$ with $|Q_i|\le|C_i|$ for each $i$, each preserving minimum degree three after **individual** contraction and simplification. In a global minimum counterexample the short-even-cycle case therefore also gives $\Omega(n/L)$ cycles with power-length ears. Shortening may change parity.

Keep the packing size fixed. If a current cycle $C$ has a chord, replace it within its vertex set by a shorter cycle. Otherwise each vertex on it has an outside neighbor. There are at least three such neighbors. This is known for triangles and pentagons. For $|C|\ge6$ with at most two outside neighbors take two disjoint two-edge arcs. Their ends cannot share a neighbor outside $C$ by the 4-cycle exclusion. Extending each arc at its ends now gives a four-edge path between the same two outside neighbors. The interiors are disjoint, giving an 8-cycle.

Thus contraction can fail only at an outside vertex $z$ whose new degree falls below three. With $t$ neighbors on $C$ the new degree is $d(z)-t+1$, so $t\ge2$ and $z$ has at most one neighbor outside $C$. **It cannot lie on another packed cycle**, which would require two such neighbors. Take two neighbors of $z$ on $C$ and form a cycle using their shorter arc and the two edges to $z$. For $|C|\ge5$ its length is at most $\lfloor|C|/2\rfloor+2<|C|$. Triangles are already contractible and there are no 4-cycles. The replacement uses only $C$ and $z$, retaining disjointness. Total length strictly decreases, so eventually all members are individually contractible. In a minimum counterexample the identification argument of Proposition 6.1 supplies the ear and the same forbidden savings for each $Q_i$. ∎

<a id="sec-6-2"></a>

## 6.2. Visiting many adjustable pieces on one simple cycle

**Proposition 6.2.** Let $G$ be a simple 3-connected cubic graph with $m\ge2$ disjoint vertex sets $S_i$. Each has exactly three edges leaving it, and both it and its complement contain a cycle. A single simple cycle visits at least $t=\lceil m^{4/5}\rceil$ of these pieces and admits independent changes of its internal routes with entry and exit fixed. Consequently at least $t+1$ simple cycle lengths form an arithmetic progression of difference one or two. For triangle pieces there are at least $t+1$ **consecutive integers**, and for bipartite $G$ at least $t+1$ **consecutive even integers**.

Give one vertex of each $S_i$ weight one and all others zero. Choose any two adjacent edges. There is no 2-edge cut by 3-connectivity. Theorem 1.1(a) of Liu–Yu–Zhang gives a simple cycle of weight at least $m^{4/5}$. It meets at least two selected pieces. At each visited piece it uses a positive even number of edges in a cut of size three, hence exactly two, and makes one continuous traversal inside. [Paper, p. 2](https://arxiv.org/pdf/1708.08865#page=2)

Each $G[S_i]$ is 2-connected. If disconnected, each component would require at least three external edges. If deleting $z$ separates two or more components, each needs at least two distinct neighbors in $V(G)\setminus S_i$ besides its connection to $z$. Otherwise at most two vertices separate it from the outside. This would require at least four cut edges. The three inside cut ends are also distinct. If $z$ used at least two of them, at most one other external edge would leave $S_i\setminus\{z\}$, again giving a cut of at most two vertices. The cycles on both sides ensure that vertices remain on both sides of these separations.

Fix the ports $x,y$ used by the cycle in a piece, with third port $z$. For a piece with at least four vertices, all vertices except $x,y,z$ have internal degree three and $G[S_i]+xy$ is 2-connected. Theorem 3 of Chiba–Ota–Yamashita with $k=2$ gives two simple $x,y$ paths with length difference one or two. A three-vertex piece is a triangle with lengths one and two. The alternatives may share internal vertices because each cycle uses just one of them. Different pieces are disjoint and the external sections avoid them, so the choices are independent and each result is simple. [Paper, p. 3](https://arxiv.org/pdf/2008.09783#page=3)

Suppose $s\ge t$ pieces are visited. Let $A$ be the total with all shorter routes, with $b,c$ pieces of differences one and two respectively. The lengths include

$$
\{A+i+2j:0\le i\le b,\ 0\le j\le c\},\qquad b+c=s.
$$

If $b>0$ this fills $[A,A+b+2c]$. If $b=0$ it fills the integers of the parity of $A$ from $A$ to $A+2c$. In a bipartite graph $A$ is even and every difference is two. For triangles each difference is one. ∎

<a id="sec-6-3"></a>

## 6.3. Keeping the same two ports

**Corollary 6.3.** Suppose a global minimum counterexample is cubic and 3-connected. Take a triangle $T$ and $m\ge1$ other triangles disjoint from $T$ and each other. There is a **single pair** $u,v$ in $T$ such that the set $\mathcal P$ of simple path lengths between them internally avoiding $T$ satisfies all three properties.

1. $\mathcal P$ contains some $p=2^k$ with $k\ge2$.
2. $\mathcal P$ contains at least $\lceil m^{4/5}\rceil+1$ consecutive integers.
3. For all $j\ge2$ neither $2^j-1$ nor $2^j-2$ belongs to $\mathcal P$.

For the first property contract **only $T$** as in Proposition 6.1. On a $p$-cycle of the resulting graph $H$ fix the two edges $e,f$ through the contracted vertex. Their original corners are $u,v$. For the second property mark one vertex of each remaining triangle in the same $H$. It is simple and cubic and each nontrivial cut expands to one of the same size in the original graph. Thus it is still 3-edge-connected. It is also 2-vertex-connected since a cubic cut vertex would have some component attached by just one edge. Apply Liu–Yu–Zhang prescribing the adjacent edges $e,f$. The weighted cycle uses both and visits at least $\lceil m^{4/5}\rceil$ other triangles. Opening the contracted vertex again gives an ear between the original $u,v$. In each other visited triangle choose one or two steps independently, increasing the ear length one at a time. Finally any ear between these ports closes with either one or two steps in $T$, proving the third property. ∎

The power-length ear and a whole interval of lengths now have **the same ends and the same excluded vertices**. The starting point of that interval is uncontrolled. As a set of integers $[2^h,2^{h+1}-3]\cap\mathbb Z$ can satisfy properties 1 and 3 and be arbitrarily long, so the count in property 2 alone is insufficient. For other pieces a difference of two requires parity control. A pentagon in a cubic graph may have five cut edges, allowing two visits by one cycle, so the argument for three cut edges does not transfer directly.

Two published results help test connections. Theorem 3 of Feder–Motwani places at least $k^{1/(c\log d)}$ of $k$ prescribed edges of a 3-connected base of maximum degree $d$ on one cycle. For actual two-port pieces one still needs simplicity after expansion. Theorem 4.4 of Lyngsie–Merker permits a 2-connected piece with exactly four bivalent vertices and all others cubic. Two prescribed ports that are nonadjacent and not opposite on a 4-cycle admit paths differing in length by one or two. Both tools preserve prescribed ports, leaving the total length after closure to be controlled. [Prescribed edges, Theorem 3, p. 6](https://eccc.weizmann.ac.il/report/2006/156/download/#page=6) · [Four bivalent vertices, Theorem 4.4, p. 13](https://arxiv.org/pdf/1904.05076#page=13)

<a id="sec-6-4"></a>

## 6.4. Simultaneous contractions of short cycles

**Proposition 6.4.** In a simple graph of minimum degree at least three with no 4- or 8-cycle, suppose $m$ disjoint simple cycles have length at most $L$ each. There are at least $m/(\binom L2+3)$ disjoint chordless cycles still of length at most $L$ such that **contracting any subfamily simultaneously and simplifying preserves minimum degree at least three**. No maximum-degree bound is imposed.

Apply the shortening procedure of §6.1 to obtain $m$ chordless cycles contractible individually. Form a conflict graph on the cycles with edges for pairs to avoid selecting together.

- Choose three distinct outside neighbors of each $Q$. If another cycle $R$ contains at least two of them, insert $QR$. There is at most one such $R$ for each $Q$, giving at most $m$ edges.
- For every $z$ outside all cycles, if all its neighbors are in $Q\cup R$ and it has at least two on each, insert $QR$. For fixed $Q$ each such $z$ occupies a pair in $Q$. Different $z$ cannot use the same pair by the 4-cycle exclusion. Its partner $R$ is unique, so this contributes at most $\binom L2$ neighbors per cycle.

The average degree is at most $\binom L2+2$. In a random ordering retain vertices preceding all their neighbors. They form an independent set of expected size $\sum 1/(d+1)\ge m/(\binom L2+3)$. Fix one attaining the bound.

Contract any subfamily of that independent set. Each contracted cycle retains three distinct images of its designated neighbors. A vertex on an uncontracted cycle keeps two cycle neighbors and one outside image. For any other $z$, degree at most two after contraction means its neighbors occupy at most two images. If at most one image merged several neighbors, contracting just that cycle would reduce its degree to at most two, contradicting individual contractibility. Otherwise both images merged several neighbors, the second type of conflict. This checks every vertex after simplification. ∎

In a global minimum counterexample **each nonempty subfamily** gives a quotient with a power cycle. In expansion the contracted cycles have disjoint interiors and are visited in quotient order. For distinct entry and exit one may choose either arc independently. For coincident entry and exit use just that vertex. The choices are on a common simple cycle. Minimality does not ensure that it visits more than a few of the contracted pieces.

<a id="sec-6-5"></a>

## 6.5. Keeping near-power witnesses at the same scale

**Prescribing a triangle corner.** Suppose the three corners $v_1,v_2,v_3$ of $T$ are cubic and have outside neighbors $x_1,x_2,x_3$. In a global minimum counterexample **any prescribed corner** has a power-length simple path to another corner internally avoiding $T$. Thus at least two pairs have such ears.

Prescribe $v_2$. The $x_i$ are distinct. Delete $T$ and add $a,b$ and five edges $x_1a,x_2a,ab,x_2b,x_3b$. The outside neighbors have degree at least three again and both new vertices are cubic. The graph is smaller by one vertex, so it has a simple cycle of length $p=2^k$, $k\ge2$. The local five-edge graph has just one cycle, a triangle. A cycle crossing between it and the outside uses one local path between distinct $x_i$. Two separate local traversals would need four distinct boundary vertices, with only three available. Local $x_1,x_3$ paths have length three or four, and paths from $x_2$ to either other boundary vertex have length two or three. Lengths three and four can be restored through the original triangle and its incident edges without meeting internal vertices of the external connection. The new power cycle must therefore use a two-step local path with one end at $x_2$. Removing those steps and restoring the two original external edges gives a length-$p$ ear from $v_2$. Any of the three corners may be prescribed, possibly with different exponents.

**One power for a fixed base cycle.** In a minimum counterexample choose disjoint triangles with all corners cubic. Contract them all. The base is simple, since a repeated attachment to one triangle or two edges between two of the selected triangles would produce a 4-cycle. Fix a simple base cycle of length $\ell$ using $h\ge1$ selected triangles. Exactly the interval $[A,B]=[\ell+h,\ell+2h]$ lifts along that cycle. Since the original graph has no power cycle, there is a unique adjacent pair of powers $P,2P$ with $P<A\le B<2P$. Here $A\ge4$ and $\ell\ge A/2>P/2$.

Contract only some triangles, including $j$ of the $h$ visited ones. The available interval along this base cycle becomes $[A-j,B-2j]$, always in $(P/2,2P)$. Thus **the only possible power for this base cycle is independent of the contracted subfamily**. The precise condition is

$$
A-P\le j\le\left\lfloor(B-P)/2\right\rfloor .
$$

When contracting just one prescribed triangle, the power cycle given by minimality must pass through that vertex. At each other visited triangle it crosses once, using two of three cut edges, so it projects to a base cycle as above. Now $j=1$ forces $A=P+1$. For **every selected triangle on this base cycle**, fix the same two corners specified by the cycle. Its external ear spectrum contains all integers from $P$ to $P+h-1$. Simply open the cycle there and take one or two steps at each of the other $h-1$ triangles. Thus the interval starts exactly at the earlier power $P$ and has the same ends throughout. [Length formula for three-port replacement, Garcia, Lemma 3.2](https://arxiv.org/pdf/2609.04686#page=4)

This complements Corollary 6.3. Here $h$ counts triangles actually visited by **the cycle furnishing the power**. No proof gives $h\ge\lceil m^{4/5}\rceil$ for it. Even a long interval extends upwards from $P$, whereas closing to $P$ via the present triangle requires $P-1$ or $P-2$ between the same ends.

<a id="sec-6-6"></a>

## 6.6. Two power targets from one external ear

**Proposition 6.6.** Let $P=2^k$, $k\ge2$, and take a $(P+1)$-cycle $C$ in a graph with no power cycle. Suppose $C$ visits $h$ disjoint triangles with all corners cubic, and put $u=P+1-2h$. Let an external ear of $C$ have length $b$ and let the shorter arc between its ends have length $a$. If

$$
b<a,\qquad a+b\le P/2,
$$

then $u\ge4b+7$. More precisely, with $Q$ the least power of two at least $a+b$,

$$
u\ \ge\ P-2Q+4b+7.
$$

This applies to the $(P+1)$-cycle from a single triangle contraction in §6.5 and to any other such cycle. Ducoffe–Dumitru supply one on every nontriangle edge of a global minimum counterexample. [Lemma 2.1](https://arxiv.org/html/2609.28594v1#S2)

**Proof.** At each selected triangle $C$ uses two external edges and just one internal step. Two internal steps could be shortened to one to give a $P$-cycle. Thus $u$ counts the vertices of $C$ uncovered by the $h$ triangle edges.

Close the ear with each arc. The two simple cycles start with lengths $a+b$ and $P+1-a+b$. Each selected triangle can be assigned to one of them to give an independent increase of one. If the ear avoids the third corner, assign the triangle to the cycle keeping its triangle edge.

Suppose the ear uses the third corner $t$. This vertex has just one neighbor outside $C$, so the ear must touch an end $s\in C$ next to $t$. Denote the other cycle corner by $s'$. If the other ear end were $s'$, then $a=1$, contrary to $b<a$. In the closing cycle **omitting** the circumferential edge $ss'$, the vertex $s'$ is unused and $st$ is used. Replace $st$ by $s-s'-t$ to add one. This assignment also retains an adjustment. Disjointness of the triangles allows any combination on the same cycle.

Assign $r$ adjustments to the short-arc side and $h-r$ to the long-arc side. The starting lengths are at most $Q$ and $P$ respectively, and each can rise one step at a time. As $a+b\ge3$, $Q\ge4$, so both targets are forbidden. Hence

$$
a+b+r\le Q-1,\qquad P+1-a+b+h-r\le P-1.
$$

Adding gives $h+2b+3\le Q$. Substitute $u=P+1-2h$ for the precise bound. In particular, if $u\le9$, an ear strictly shorter than its arc must satisfy $a+b>P/2$. Only the lengths $P$ and $Q$ were excluded. In any graph a violation of the precise bound in this configuration therefore produces a $P$- or $Q$-cycle in the union of $C$, the ear and the selected triangles. ∎

**Local equality.** Fix $b\ge1$, take $P=4^j$ sufficiently large and write $a=(P-1)/3=2d+1$. Use a length-$b$ ear on a $(P+1)$-cycle cutting off arcs of length $a$ and $2a+2$. In the interiors of the two arcs choose matchings of size $d-b$ and $2d-b-1$. Retain every chosen edge and add a private common neighbor to its ends. Besides triangles, the cycle lengths of this core fill exactly the three intervals

$$
[a+b,P/2-1],\qquad [2a+2+b,P-1],\qquad [P+1,P+1+h].
$$

Indeed, restoring the new two-step routes to their original edges leaves a cycle formed by any two of the ear and the two arcs. Each selected edge traversed gives an independent extra step. The first interval starts above $P/4$, the second above $P/2$ and the third ends below $2P$. Here $h=P/2-3-2b$, giving $u=4b+7$.

For any finite threshold $M$ complete this to a finite simple graph of minimum degree three with no power cycle of length at most $M$. At each bivalent core vertex use a bridge to a private graph of minimum degree at least three and girth above $M$. All selected triangle corners now have degree exactly three. Every new cycle lies within one attached graph. [Elementary large-girth construction](../notes/near-power-odd-cycle-bridges.zh.md) Improving the coefficient or constant therefore requires additional conditions outside the core.

**Two-step adjustments on an even cycle.** One can also test two powers simultaneously without triangles. Take a simple cycle $D$ of length $P+2$. Suppose there are $s$ disjoint simple cycles meeting $D$ in arcs of lengths $t_i\ge1$, with alternative arcs of lengths $t_i+2$ internally outside $D$. A hexagon sharing just two steps with $D$ gives one such adjustment. Every vertex of a global minimum counterexample lies on a $(P+2)$-cycle for some power $P$ that may depend on the vertex. [Closed neighborhood contraction](../notes/dyadic-ears.en.md)

For an external ear of $D$ use $a,b$ as before. Assume $b<a$, $a\equiv b\pmod2$ and $a+b\le P/2$. Let $Q$ be the least power of two at least $a+b$. Count in $\lambda$ the local cycles whose arc on $D$ contains an ear end in its interior or whose alternative arc meets the ear internally in both. By disjointness $\lambda\le2+(b-1)=b+1$. Each remaining adjustment lies wholly on one of the two new cycles and can lengthen it independently by two.

The two closing cycles have even lengths starting at most at $Q,P$ respectively, using $a-b\ge2$ for the latter. If neither reaches a power of two, their maximum lengths are at most $Q-2,P-2$. Their initial lengths sum to $P+2+2b$, giving

$$
2s+2b+6-2\lambda\ \le\ Q,\qquad 2s+4\ \le\ Q.
$$

Thus if $s\ge P/4-1$, every strictly shorter ear of matching parity satisfies $a+b>P/2$. If the internal vertices of the alternative arcs are cubic one can use $\lambda\le\lfloor(b+3)/2\rfloor$. Let $c$ count local cycles with an ear end inside the original arc. Among the others, let $l,m$ count those whose alternative arcs have one, or at least two, internal vertices met by the ear. In the single-contact case cubicity forces one ear edge to follow the alternative arc to an end, since otherwise another internal vertex would be met. This end is an ear end outside all other local cycles. Thus $c+l\le2$ and $l+2m\le b-1$, yielding $\lambda=c+l+m\le\lfloor(b+3)/2\rfloor$. Many local cycles must give two-step adjustments along **the same** $D$. The general packing of short even cycles does not supply this intersection pattern.

Even many hexagons on one $D$ need not give a suitable ear. Take $P=4^j\ge16$, partition the $(P+2)$-cycle into $(P+2)/3$ consecutive triples and give each two-edge arc a private four-edge alternative. Every external ear is one of these paths, and $4>2$. All cycle lengths are 6 and $P+2+2i$ for $0\le i\le(P+2)/3$, avoiding powers. Add a private ear between the middle vertices of two triples of any power length $R$ greater than the old core order. Cycles using it have lengths strictly between $R$ and $2R$. Thus $D$ has a power-length ear but still no ear strictly shorter than its corresponding arc. The private bridge completion preserves any prescribed finite exclusion range.

**Ear existence and length.** In a 2-connected nonbipartite global minimum counterexample choose an induced odd cycle $D'$ maximizing the order of a component off the cycle. Then $G-V(D')$ is connected and each vertex of $D'$ has a neighbor in it. Every prescribed pair on $D'$ therefore has an external ear. Use the noninterlacing bridges property of Bondy–Vince Lemma 2 and the fact that a proper cyclic bipartite subgraph of a minimum counterexample has at least three low-degree boundary vertices to exclude the other bridges. Maximization cannot prescribe $|D'|=P+1$ and gives no bound on the ear length $b$. [Derivation](../notes/near-power-odd-cycle-bridges.zh.md) · [Bondy–Vince, pp. 13–14](https://people.clas.ufl.edu/avince/files/Cycles.pdf#page=3)

<a id="sec-6-7"></a>

## 6.7. Three vertices outside all-cubic triangles

**Proposition 6.7.** From a global minimum-order counterexample $G$ remove all vertices of every triangle whose corners all have degree three. The remaining graph $U$ contains an induced three-vertex path. Even deleting at most one further edge cannot make $U$ a disjoint union of cliques. When $G$ is cubic the three vertices of this path lie on no triangle in the original graph.

**Proof.** The selected triangles are disjoint. Two sharing an edge give a 4-cycle and two sharing only a corner give it degree at least four. Suppose $U$ could be partitioned into cliques with at most one edge between cliques. Each clique has size $j\le3$ by absence of a 4-cycle. Contract each selected triangle and each remaining clique to a vertex, deleting internal edges, to obtain $H$.

Each selected triangle has three external edges. Two distinct corners cannot attach to one outside vertex, by the 4-cycle through the third corner. If they attach to different vertices of another block, these are adjacent and again give a 4-cycle. Between residual cliques there is at most one edge in total. Hence $H$ is simple and each triangle image has degree three. A residual clique of size $j$ has at least $j(4-j)\ge3$ external edges to different blocks. Thus $\delta(H)\ge3$. Some block is nonsingleton, or the graph would have at most one edge. By minimality $H$ has a simple cycle of length $p=2^i\ge4$.

Let it use $h$ triangle images and $s$ residual clique images. Counting incidences on the cycle shows that $s-h$ is the number of edges between residual clique images minus the number between triangle images. The first term is at most one, so $s-h\le1$. Since $s+h=p$ is even, $s\le h$. Inside a residual clique use zero steps if the entry and exit coincide and one otherwise. Write $d\le s$ for this total. Each selected triangle has distinct entry and exit and permits one or two steps. Use two steps on exactly $s-d$ triangles to obtain a simple cycle of length

$$
p+d+h+(s-d)=2p,
$$

a contradiction. Finally a graph without an induced three-vertex path is a union of cliques. Otherwise the first three vertices of a shortest path between nonadjacent vertices of a component induce such a path. ∎

Proposition 6.7 is necessary in a minimum counterexample. The quotient may have degrees above three, so minimality is among all graphs of minimum degree at least three. Proposition 6.6 still requires an ear of suitable position and length on a given cycle. The three vertices above have not been located on one such ear.

<a id="sec-6-8"></a>

## 6.8. Three low-degree vertices in a bipartite subgraph

**Theorem 6.8.** Let $H$ be a finite simple bipartite graph containing a cycle. Suppose at most three vertices have degree below three in $H$. Then $H$ has a power cycle or there exists a finite simple graph **strictly smaller than $H$** of minimum degree at least three with no power cycle. Thus in a minimum-order counterexample to the general conjecture every bipartite subgraph containing a cycle has at least four vertices of internal degree below three. The subgraph may be spanning and there is no upper degree bound on either side.

The Lean entry point [`bipartite_powerCycle_or_smaller_graph`](../../lean/Erdos64/BipartiteCore.lean) uses mathlib's `SimpleGraph.IsBipartite` and `SimpleGraph.IsAcyclic`. The same file proves the four-vertex lower bound, persistence of an odd cycle after any edge deletion, strict neighborhood expansion for independent sets, and equality of the two color classes and odd original order in the bipartite vertex-deletion case. [`four_cubic_neighbors_of_vertex_deletion`](../../lean/Erdos64/VertexDeletion.lean) gives at least four neighbors of original degree three in each class, strengthening the second consequence below as in §6.9.

**Proof.** Suppose $H$ has no power cycle, in particular no 4-cycle. Repeatedly delete isolated vertices and leaves. The cyclic part survives and the number of low-degree vertices never increases. Take a remaining component containing a cycle, still called $H$. Its minimum degree is at least two. Write $A,B$ for the sides, of sizes $a,b$ with $a\le b$. In case of equality choose $B$ with at most one bivalent vertex. Let $r_B$ count the bivalent vertices there and let $m=|E(H)|$. An even cycle and the absence of 4-cycles give at least three vertices per side.

Give each edge a Boolean variable $x_e$, with coefficients in $\mathbb F_2$ and value one denoting selection. Leave one $z\in A$ unconstrained. For $v\in A\setminus\{z\}$ use the factor

$$
1+\sum_{e\ni v}x_e+\sum_{e<f,\ e,f\ni v}x_ex_f.
$$

At selected degrees $0,1,2$ it takes values $1,0,0$ respectively. Thus an active vertex where the factor is one has degree at least three. The order on edges counts each unordered pair once.

At $w\in B$ of degree at least three keep any three candidate edges $e_1,e_2,e_3$ and take the factor

$$
(1+x_1+x_2+x_3)\prod_{\substack{e\ni w\\ e\notin\{e_1,e_2,e_3\}}}(1+x_e).
$$

It allows zero or two of the candidates and no other edge, and has degree $d_H(w)-2$. For $d_H(w)=2$ use $1+x_1+x_2$, again allowing zero or two edges and having degree one. Their full product $F$ is one at the origin, and

$$
\deg F\le 2(a-1)+m-2b+r_B<m.
$$

Indeed $2(a-b)-2+r_B\le-1$ if $a<b$, and $r_B\le1$ if $a=b$. Each monomial of degree below $m$ misses a variable, so its sum over the Boolean cube is zero in $\mathbb F_2$. Thus the sum of $F$ is zero as well. Besides the origin there is a nonzero selection making all factors one. This proves the parity count directly. For related local degree polynomials see [Alon, Friedland and Kalai, §§2–3](https://web.math.princeton.edu/~nalon/PDFS/Publications/Regular%20subgraphs%20of%20almost%20regular%20graphs.pdf).

Each $B$ vertex of selected degree two projects to an edge between its two selected $A$ neighbors. After removing isolated vertices the resulting graph $J$ is nonempty and simple, since parallel edges would give a 4-cycle in $H$. Active vertices of $A$ retain their selected degrees, so only $z$ can have degree below three. Each edge of a simple cycle in $J$ lifts through its own distinct $B$ vertex, doubling the cycle length in $H$. Thus $J$ has no power cycle.

If the minimum degree is at least three take $J$ itself. If there is a leaf, delete it. Its neighbor had degree at least three, leaving at most one bivalent vertex. The graph remains nonempty since some ordinary active vertex had degree at least three. If one bivalent vertex remains, glue two copies just at that vertex. Every simple cycle lies in one copy and the minimum degree is at least three. The order is at most $a$ without duplication and at most $2a-1<a+b$ with it. This gives a counterexample strictly smaller than the original $H$. ∎

**Three direct consequences.**

1. Deleting any edge of a minimum counterexample leaves an odd cycle. More generally, if an edge deletion lowers at most three vertices below degree three and leaves a cycle, an odd cycle survives. In particular deleting all edges of a triangle cannot make the graph bipartite. Its order satisfies $n\ge6$ since without a 4-cycle any two vertices have at most one common neighbor, giving $3n\le\binom n2$. Deleting three edges leaves at least $3n/2-3\ge n$ edges. If one instead deletes the vertices of a triangle with all corners cubic, each outside vertex loses at most one edge. Minimum degree at least two and at most three bivalent vertices again ensure an odd cycle.
2. If $x$ meets all odd cycles, then in every two-coloring of $G-x$ it has at least four neighbors on each side, hence $d_G(x)\ge8$. Otherwise delete its edges to the side with fewer neighbors, at most three, making the graph bipartite. If the retained degree at $x$ is at least three there are at most three low-degree vertices. If at most two, at most two edges were deleted, so including $x$ still gives at most three. There remain at least $3n/2-3\ge n$ edges, hence a cycle, contrary to the theorem.
3. For each edge cut of size at most three with at least two vertices on each shore, each shore contains an odd cycle. A forest shore would have at least its order plus two boundary edges by degree counting. Thus each shore is cyclic and at most three vertices lose enough degree to fall below three. The theorem gives an odd cycle on each side, yielding two vertex-disjoint odd cycles.

**Independent neighborhoods.** The same proof gives the strict inequality $|N(I)|>|I|$ for every nonempty independent set in a general minimum counterexample. Otherwise put $A=N(I)$, $B=I$ in the polynomial argument. Every vertex of $B$ retains degree at least three. No minimum degree on $A$ is needed because the ordinary factors automatically exclude selected degrees one and two. We still have $\deg F\le m+2(a-b)-2<m$, giving a counterexample smaller than $a+b$. In particular, if $G-x$ is bipartite then the sides $U,W$ in any two-coloring have equal sizes. Indeed $|U|<|N(U)|\le|W|+1$ and the reverse inequality holds on exchanging sides. Such a one-vertex transversal therefore forces odd order.
