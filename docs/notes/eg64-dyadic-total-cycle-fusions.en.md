# Closed chains among short cycles at a fixed power-of-two total length

[中文原文](eg64-dyadic-total-cycle-fusions.zh.md) · [Catalogue](../library.en.md#n115) · [Lean scope](../lean.en.md) · [Computations](../../computations)

> Written and computational evidence. No complete Lean proof is claimed.

**Theorem.** Fix an integer $B\ge3$ and $0<\epsilon<1$. There are $c>0$ and $n_0$ with the following property. Every finite simple graph $G$ on $n\ge n_0$ vertices with minimum degree at least three and no simple cycle of power-of-two length has a power of two $T\ge cn$ and a family $\mathcal F$ of vertex-disjoint simple cycles of total length exactly $T$. There is a set $Z$ of size at most $\epsilon T$ such that each cycle of $\mathcal F$ lies entirely in $Z$ or misses $Z$, and $G-Z$ has no configuration of the following kind.

- Choose $k$ distinct surviving cycles $C_1,\ldots,C_k$ of $\mathcal F$, each of length at most $B$, with $2\le k\le B$.
- Join $C_i$ to $C_{i+1}$, cyclically modulo $k$, by simple paths of lengths between one and $B$. The paths use edges outside the cycles and have interiors disjoint from all surviving cycles. Distinct paths have disjoint interiors and disjoint edge sets.
- On at least two of the chosen cycles, the two joining paths have distinct endpoints. On the other cycles they may have the same endpoint.

In a cubic graph, contract each surviving short cycle in $G-Z$ and keep only original edges between distinct contracted vertices. The resulting loopless multigraph has no cycle of length two through $B$, counting a pair of parallel edges as a digon. Indeed each cycle vertex has at most one edge off the cycle, so a quotient cycle of original edges uses distinct endpoints at every part. The theorem also allows paths of bounded length between the parts through vertices unused by the cycles.

## Choosing the total length to allow compensation at the required cycle lengths

By the [power-of-two total length theorem for disjoint cycles](vertex-disjoint-dyadic-total.zh.md), there are absolute constants $C_0,c_0>0$ such that in every sufficiently large counterexample, every power of two in $[C_0\log n,c_0n]$ is the total length of a family of vertex-disjoint cycles. Decrease $c_0$ to at most one. Let $p_d$ be the maximum number of vertex-disjoint $d$-cycles in $G$ and put $\delta=\epsilon/(4B^2)$. Fix a power of two $R>2/\delta$ and let $T_0$ be the largest power of two at most $c_0 n$. Consider

$$T_j=T_0/R^j,\qquad 0\le j\le B.$$

For sufficiently large $n$ these are integer powers of two in the stated interval. The open intervals $(\delta T_j,2T_j)$ are pairwise disjoint, so each $3\le d\le B$ gives at most one interval containing $p_d$. Choose $T=T_j$ such that for every such $d$ either $p_d\le\delta T$ or $p_d\ge2T$. We have $T\ge c_0n/(2R^B)$.

Among families of vertex-disjoint cycles covering exactly $T$ vertices choose $\mathcal F$ with the fewest components. Put in $Z_0$ all vertices of cycles of lengths $d\le B$ for which $p_d\le\delta T$. They occupy at most $B^2\delta T\le\epsilon T/4$ vertices. Every remaining cycle of length $d\le B$ has $p_d\ge2T$.

## Merging cycles at several sites and restoring the exact total length

Consider the configurations of the theorem in $G-Z_0$. For one configuration let $d$ be the maximum length of its cycles and $t$ the total length of its joining paths. On each cycle with distinct endpoints keep a longer arc between them. When they coincide keep only that vertex. Together with all joining paths these form a simple cycle, since each original cycle is visited once and the interiors of the joining paths are disjoint from one another and from all the original cycles. Replacing the chosen $k$ cycles by this cycle decreases the number of components by $k-1$. Denote the decrease in total length by $s$, possibly zero or negative.

We lose at most $d/2$ cycle edges at each cycle with distinct endpoints and at most $d$ at each with coincident endpoints. At least two cycles are of the first kind and we gain $t\ge k$ new edges, so

$$-B^2\le -t\le s\le (k-1)d-t<(k-1)d,\qquad |s|\le B^2.$$

Call the full vertex sets of the $k$ cycles together with all the joining paths the support of the configuration. Suppose at least $B+B^2$ configurations have pairwise disjoint supports and the same parameters $(k,d,s)$. Put $g=\gcd(d,|s|)$ with $\gcd(d,0)=d$. Do the replacement simultaneously at $q=d/g\le B$ of them. The component count drops by $q(k-1)$ and total length drops by $qs=d(s/g)$.

- If $s>0$, add $s/g$ new $d$-cycles. Indeed $p_d\ge2T$. Of a packing of $p_d$ such cycles at most $T$ meet the original $\mathcal F$ and at most another $B^3$ meet the interiors of the joining paths at these $q$ sites. For $T>B^3+B^2$ enough remain. Since $s<(k-1)d$, the number added is strictly less than $q(k-1)$.
- If $s=0$, a single replacement already preserves the total.
- If $s<0$, take one original $d$-cycle from each of $|s|/g\le B^2$ unused configurations of the same type and remove them from $\mathcal F$. They belonged to $\mathcal F$ and avoid the new joining paths by disjointness of supports. Removal restores the total length and decreases the component count further.

All three cases contradict minimality of $\mathcal F$. Thus for fixed parameters fewer than $B+B^2$ supports can be pairwise disjoint.

Take a maximal family with disjoint supports. There are at most $B^2(2B^2+1)$ parameter triples and each support has at most $2B^2$ vertices. Adjoin all these supports to $Z_0$ to form $Z$. The number added is bounded in terms of $B$ alone, hence less than $\epsilon T/2$ for large $n$. Each addition consists of whole original cycles and interior path vertices outside all original cycles, so the remaining cycles are intact. Any forbidden configuration in $G-Z$ would also have support in $G-Z_0$ disjoint from this entire maximal family, a contradiction. ∎

## Allowing the excluded scale to grow slowly

For any sequence of counterexamples of orders tending to infinity there exist $B_n\to\infty$, $T_n=n^{1-o(1)}$ and families and sets as above, with $|Z_n|=o(T_n)$ and no such closed chain of size, cycle lengths and joining path lengths all at most $B_n$. For each fixed $B$ first set $\epsilon=1/B$, then raise the order threshold until $c(B,1/B)n\ge n^{1-1/B}$. Increase the thresholds successively and take a diagonal sequence.

In the first theorem $T$ is the exact total length before deletion. The surviving total is at least $(1-\epsilon)T$. Many vertices of the minimizing family may lie on cycles longer than $B$.

## A four-vertex window on each cycle of arbitrary length

**Theorem.** There are absolute constants $C,c,K>0$. In any sufficiently large $n$-vertex counterexample, for **each** power of two $T$ in $[C\log n,cn]$, choose any family $\mathcal F$ of vertex-disjoint cycles of total length $T$ with the fewest components. Select at most four consecutive vertices on each cycle and then any matching of edges between the windows of distinct cycles. Contract each original cycle to a vertex and retain only the matching. The cycle space of the resulting loopless multigraph $H$ satisfies

$$|E(H)|-|V(H)|+\operatorname{comp}(H)\le K.$$

The conclusion holds for every attainable integer total in this interval, in particular for all multiples of the fixed power of two $Q$ in the cited total length theorem. Both the windows and the matching may be chosen arbitrarily after fixing $\mathcal F$. There is no bound on the original cycle lengths and no vertex deletion. In cubic graphs all edges between windows of different cycles already form a matching.

By the [packing of vertex-disjoint short thetas](fixed-theta-general.zh.md), there are absolute $M$ and $\rho>0$ such that in each counterexample some even $d\le M$ satisfies $p_d\ge\rho n$. Each short theta contains a simple even cycle, so group by length. Since there is no 4-cycle, $d\ge6$. Decrease $c$ to at most $\rho/3$ in the total length interval above. Thus $p_d\ge3T$.

Suppose $H$ contains $d$ vertex-disjoint cycles, allowing digons of parallel edges. For one of these cycles of length $k$, on each original cycle it visits, the two matching edges have distinct endpoints at distance at most three. Remove a shortest arc between these endpoints, retain the other arc and join the retained arcs to a simple cycle with the $k$ matching edges. If the deleted lengths are $x_i\in\{1,2,3\}$, this merge removes $k-1$ components and saves length

$$s=\sum_{i=1}^k x_i-k,\qquad 0\le s\le2k<(k-1)d.$$

List the $d$ savings in any order. Two of the $d+1$ prefix sums including zero agree modulo $d$, so some nonempty collection of merges has total saving $s_*$ divisible by $d$. The merges use different original cycles and do not interfere. At most $T$ of a packing of $p_d$ disjoint $d$-cycles in the graph meet $\mathcal F$, and all vertices used by the merges belong to $\mathcal F$. Add $s_*/d\le T/d$ of the remaining $d$-cycles. The total returns to $T$ and strictly fewer cycles were added than components removed, contradicting minimality. Thus $H$ has at most $d-1$ vertex-disjoint cycles.

Here is an elementary bound passing from cycle packing to cycle space dimension. Let $u>0$ be the current dimension. Repeatedly deleting vertices of degree zero or one preserves $u$. If the resulting 2-core has a component that is a cycle, deleting that cycle reduces the dimension by one. Otherwise in a component with a vertex of degree at least three suppress all degree-two chains, obtaining a multigraph of minimum degree at least three and maximum degree at most four, allowing loops and parallel edges. Over the whole 2-core the sum of degrees in excess of two is at most $2u$, so the suppressed graph has at most $2u$ vertices. Take a cycle of length one or two if there is a loop or parallel pair. Otherwise a breadth-first search from a vertex with no collision through radius $h=\lceil\log_2(2u)\rceil+1$ would give more than $2u$ vertices. The first collision gives a simple cycle of at most $2h+1$ edges.

Lift it to a simple cycle $D$ in the 2-core, with at most $2h+1$ vertices of degree at least three. Deleting the vertices of $D$ lowers the dimension by at most $1+\sum_{v\in D}(\deg(v)-2)$, since at most $|D|+\sum_{v\in D}(\deg(v)-2)$ edges are removed and the component count can fall by at most one when an entire component disappears. Thus the loss is at most $1+2(2h+1)$. Starting with dimension $u_0$ and repeating, we find pairwise vertex-disjoint cycles numbering at least

$$\frac{u_0}{7+4(\lceil\log_2(2u_0)\rceil+1)}.$$

This tends to infinity with $u_0$. Since the packing number is less than $d\le M$, there is an absolute bound $K$. ∎

A window may also be any set of vertices on a cycle at pairwise cyclic distance at most three. Fixing one vertex in a nonempty set puts all the others in its three-step cyclic neighborhood, so each set has at most seven vertices. The merging argument used only $x_i\le3$ and still excludes $d$ disjoint quotient cycles. The quotient has maximum degree at most seven. In the 2-core count the contribution of a vertex of degree at least three to the loss of dimension increases from at most two to at most five, giving a new absolute constant $K'$. **Every component of length at most seven may be taken in full.**

If among families minimizing the component count at total length $T$ we further maximize the sum of squared component lengths, the pairwise distance bound can be raised to four, so all components of length at most nine may be included in full. Each set has at most nine vertices. A merge along a quotient cycle of length $k$ saves $0\le s\le3k\le(k-1)d$. If at least one merge chosen by prefix sums saves strictly less than $(k-1)d$, the total component count still drops. Equality is possible only for $d=6,k=2$ with both shorter arcs of length four. Let the original cycle lengths be $a,b$, both at least eight. The merge using the longer arcs gives length $a+b-6$. After adding a 6-cycle, the sum of squares increases by

$$ (a+b-6)^2+6^2-a^2-b^2=2(a-6)(b-6)>0.$$

If all the selected merges have equality, their components are disjoint and the increases add after restoring total length, contradicting the second extremal choice. Thus the quotient for this family still has no $d$ disjoint cycles and its dimension is absolutely bounded.

Consequently, in a cubic counterexample let $a$ count the components of length at most seven in the minimizing family. At least $a-2K'$ edges leave the union of their vertex sets. Indeed each short cycle has at least three edges leaving it, excluding chords. A triangle has three, and a chord of a 5-cycle would create a 4-cycle. On a 6- or 7-cycle only chords of short span two are possible. Each marks a triangle on three consecutive vertices. Two such triangles cannot share an edge, since this gives a 4-cycle, or meet in exactly one vertex, by cubicity. Thus a 7-cycle has at most two chords. On a 6-cycle two chords would give two disjoint triples covering it, and the chords with the two cycle edges between triples would form a 4-cycle. So a 6-cycle has at least four outgoing edges and a 7-cycle at least three. In summing these bounds we count edges joining different short cycles twice. There are at most $a+K'$ of them by the cycle space bound with all short-cycle vertices selected. Subtraction proves the claim.

Under the further maximization of the sum of squares, the same boundary bound $a-O(1)$ holds for all components of length at most nine. It remains to show a 9-cycle has at least three outgoing edges. Chords of spans two and three produce 8- and 4-cycles respectively, so all chords have span four. Number the vertices $0,1,\ldots,8$ in cyclic order. Four chords would form a matching by cubicity. Renumber so that zero is the only vertex missed. All possible span-four edges form a 9-cycle, and on deleting zero its unique perfect matching is $48,37,26,15$. The last two with cycle edges $12,56$ give a 4-cycle, a contradiction. Thus there are at most three chords and at least three outgoing edges.

The same argument restricts pairwise connections between cycles of arbitrary length. Suppose two edges with distinct endpoints join a pair of original cycles, with short arc distances $x,y$ on the two cycles and $x+y\le7$. The saving is $x+y-2<6\le d$. At most $d-1$ such pairs can be disjoint in original cycles, by the prefix sum compensation argument. A maximal such collection therefore gives at most $2d-2$ original cycles meeting every such pair. This requires neither a prior choice of windows on all cycles nor a maximum degree bound.

With a bound $\Delta$ on maximum degree, **the total number of original cycles participating in any such pair** is bounded in terms of $\Delta$ alone. Make a simple graph $J$ with vertices the original cycles and edges the qualifying unordered pairs. For each edge fix two short arcs and two joining edges, forming a simple cycle of at most nine edges. Even for edges of $J$ sharing an original cycle these local supports of at most nine vertices may be disjoint. Each support meets at most $L_\Delta$ other supports. Those meeting it lie within its nine-step neighborhood, which has bounded size and meets boundedly many original cycles, and there is only one support per unordered pair.

Take a spanning forest of $J$ and greedily retain at least $|E(\text{forest})|/(L_\Delta+1)$ edges with vertex-disjoint supports. If we retain $d$ edges, choose a nonempty subset by the prefix sum argument. These merges may involve a common original cycle but can be performed successively. Before each merge the joined components correspond to the components of the forest edges already used. The next edge joins different components. Its two short arcs are disjoint from all earlier supports and hence still available intact on the component cycles. Removing them and adding its two joining edges merges the two components into one. External $d$-cycles still restore the total length at a smaller component count, a contradiction. Thus the forest has fewer than $d(L_\Delta+1)$ edges. Each nontrivial component has at most twice as many vertices as edges in its spanning tree, proving the assertion.

## A lower bound on cycle length at bounded maximum degree

**Proposition.** For every fixed $\Delta\ge3$ there are $N_\Delta,c_\Delta>0$ such that every $n$-vertex counterexample of maximum degree at most $\Delta$ contains at least $c_\Delta n$ vertex-disjoint simple cycles with lengths in $[17,N_\Delta]$. Thus after lowering the linear upper endpoint of the total length interval, the cycle space theorem without deletion holds for arbitrary windows of pairwise cyclic distances at most nine. In particular all components of length at most nineteen can be taken in full. It suffices to minimize the component count, without maximizing the sum of squares.

First verify a finite lemma with no degree bound. Every 2-connected simple graph without 4- or 8-cycles and with circumference at most fifteen has at least three distinct vertices of degree two. Use the [exhaustive proof by growing ears from a longest cycle](foundry-circumference.zh.md). Start with a cycle of length $l$. At each step pick an unmarked degree-two vertex $v$ and add an ear with interior disjoint from the known graph, or mark $v$ as a degree exception. Allow at most two marks. For each such vertex that is not an exception in the actual host, 2-connectivity provides the required ear. Every old path length $a$ between its endpoints and the new ear length $b$ must satisfy $a+b\le l$ and $a+b\notin\{4,8\}$. Exclude duplicate single edges. Recursively enumerate the other endpoint and ear length. No branch survives to the point where every unmarked vertex has degree at least three. [Verifier](../../computations/foundry-circumference.mjs)

```
node foundry-circumference.mjs 15 2
```

| Circumference | 3 | 5 | 6 | 7 | 9 | 10 | 11 | 12 | 13 | 14 | 15 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Recursive calls | 3 | 3 | 67 | 208 | 97 | 905 | 2724 | 10376 | 31872 | 238994 | 994489 |

Put $L=15$. For a graph $J$ of maximum degree at most $\Delta$ with no 4- or 8-cycle and circumference at most $L$, write $\Phi(J)=\sum_v(3-\deg_J(v))_+$. We first show $|J|\le A_\Delta\Phi(J)$. In a 2-connected block $D$ of at least three vertices, every two vertices lie on a common cycle, so its intrinsic diameter is at most $\lfloor L/2\rfloor$. Breadth-first search gives $|D|\le A_\Delta$, where we can take $A_\Delta=1+\Delta\sum_{i=0}^{\lfloor L/2\rfloor-1}(\Delta-1)^i$. If $u_D$ counts its degree-two vertices, the lemma gives $u_D\ge3$, so $|D|\le A_\Delta(u_D-2)$.

Delete all bridges and fix a component $P$ still containing edges. Its $a$ blocks are of the preceding kind, and the cutvertices occur in the blocks at most $2(a-1)$ times in total by counting edges of the block-cut tree. Summing gives $|P|/A_\Delta\le u_P-2$, where $u_P$ counts vertices of degree two in $P$. If $t_P$ original bridges touch $P$, then $u_P\le\Phi(J;P)+t_P$. An isolated vertex $v$ after bridge deletion also satisfies $1/A_\Delta\le(3-\deg_J(v))_++\deg_J(v)-2$. Contract the components after deletion to form the bridge forest. The sum of degrees minus two per forest vertex is nonpositive. Summing gives the desired deficit bound. Also, each connected $J$ with at least two vertices has at least two vertices of degree below three. This is immediate for two vertices. The 2-connected case has at least three. With a cutvertex, a cyclic leaf block has at least two degree-two vertices apart from the cutvertex. If all leaf blocks are bridges, take leaves on two sides.

Apply the [bounded-degree local theorem allowing deletion of a fixed proportion of the vertices](linear-bounded-theta-packing.zh.md), using original degrees as vertex labels and boundary constant $1/(2A_\Delta)$. After any deletion of at most $\gamma_\Delta n$ vertices the remainder has a nonempty connected induced subgraph $J$ of bounded order. Either the total deficit from its degree labels is at most $|J|^{11/12}/(2A_\Delta)$, or $|J|\ge2$ and all but at most one vertex attain their original degrees. In the first case $\Phi(J)$ is at most the total label deficit, contradicting $|J|\le A_\Delta\Phi(J)$ if the circumference is at most $L$. In the second there cannot be two vertices of degree below three. Thus $J$ has a cycle longer than $L$. Since there is no 16-cycle it has length at least seventeen. A maximal vertex-disjoint packing of such bounded cycles covers more than $\gamma_\Delta n$ vertices by maximality, giving a linear packing.

Grouping by length now gives some $17\le d\le N_\Delta$ with $p_d\ge\rho_\Delta n$. Parity of $d$ is immaterial. Fix any attainable $T\le\rho_\Delta n/3$ in the interval. If the window vertices are pairwise within distance nine, a merge of $k\ge2$ cycles saves $s\le8k<(k-1)d$. Each window has at most nineteen vertices, so both the prefix sum compensation and 2-core dimension estimate apply as before. ∎

For a cubic host, the union of the vertex sets of **any** $a$ components of length at most $L$ of such a minimizing family has at least $a-O(1)$ edges to its exterior. Each cycle induces a 2-connected graph on its vertex set with circumference at most $L$. The finite lemma gives at least three vertices of internal degree two, each with one edge leaving the cycle. At most $a+O(1)$ edges join different cycles of the group since all ports may be included in the quotient just considered. Each is counted twice, yielding the claim.

In general these results do not yet guarantee that edges between windows or external paths merge all components into a single simple cycle of power-of-two length.
