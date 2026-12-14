# Packing short thetas without a degree bound

[中文原文](cactus-theta-packing.zh.md) · [Catalogue](../library.en.md#n011) · [Lean scope](../lean.en.md)

> Partial Lean coverage. Only the identified statements are formalized.

Let $G$ be a finite simple graph on $n$ vertices of minimum degree at least three with no simple power cycle. **Deleting fewer than $cn$ vertices cannot meet every theta**, for an absolute constant $c>0$. A theta consists of three distinct simple paths with common ends and pairwise disjoint interiors. Consequently $G$ has $\Omega(n/\log(2n))$ vertex-disjoint thetas, each with $O(\log(2n))$ edges in total. No maximum degree bound is required.

[Lean](../../lean/Erdos64/ShortTheta.lean#L191) proves the selection of even cycles from a given disjoint theta packing. The linear transversal bound, planar-minor application and two exterior edges below use written arguments.

## Port paths of exactly equal length

Let $D$ be a sufficiently large absolute constant such that every graph of average degree at least $D$ contains a power cycle, by [Liu–Montgomery, Theorem 1.1](https://rhmontgomery.warwick.ac.uk/papers/22oddcycleproblem.pdf).

We repeatedly use the following count. Take paths of a common length $2,4$ or $8$ with ends in $Y$ and pairwise disjoint interiors entirely outside $Y$. For length two always choose distinct ends. For length four or eight coincident ends already give a power cycle. An endpoint pair occurs at most once, since two paths would give a simple cycle of length $4,8$ or $16$. Thus projecting the paths onto $Y$ gives a simple graph. It has no power cycle either, since the common length is a power of two and the interiors are private. For each fixed length there are therefore at most $D|Y|/2$ paths. Different applications may use different path families.

Let $X$ meet every theta, and write $r=|X|$, $F=G-X$. Every block of $F$ is a bridge or a simple cycle, treating isolated vertices separately. Indeed, if a 2-connected block properly contains a cycle, it has either a chord or an exterior component attached at two different cycle vertices. Either gives a theta. Thus $F$ is a disjoint union of cacti. A vertex of degree at most two in $F$ has a neighbor in $X$, and one of degree at most one has at least two.

## Counting end blocks and branches

For each component with edges consider the bipartite incidence tree of blocks and cut vertices. Cut-vertex nodes have tree degree at least two. We show that leaf blocks and single-block components together number $O(r)$, with all implicit constants depending only on the absolute constant $D$.

* Isolated vertices and end bridges supply vertices of actual degree at most one in $F$. Choose two distinct $X$ neighbors at each to get two-edge paths with private interiors, so their count is $O(r)$. Either end works in a single-bridge component.
* A component consisting of one cycle block has three consecutive noncut vertices. An end cycle of length at least five also has three consecutive noncut vertices along the arc avoiding its unique cut vertex. Extend at both ends to neighbors in $X$ to obtain four-edge paths with private interiors, so there are $O(r)$ such blocks. The contrary hypothesis excludes 4-cycles.
* For an end triangle let $z$ be the unique cut vertex and $u,v$ the others. Let $Z$ collect all such $z$. Select just one block per $z$ and extend $u-z-v$ at both ends to neighbors in $X$, giving four-edge paths with private interiors. Hence $|Z|=O(r)$. Now put $Y=X\cup Z$. In **all** end triangles use both $u$ and $v$ separately in two-edge paths $z-u-x$, $z-v-y$ with private interiors. Thus there are $O(r)$ such triangles even when many leaf blocks share a cut vertex.

In a forest with $O(r)$ leaves, the nodes of degree at least three and their degree sum are both $O(r)$, by $\sum(d-2)=-2$ in a tree. Over all incidence trees the nodes of degree different from two number $O(r)$ and have $O(r)$ total incidences. Single-block components have already been counted.

Add to these exceptional nodes all **cycle blocks of length at least five with exactly two cut vertices**. Those adjacent to cut-vertex nodes of degree at least three are bounded by the incidence count of those nodes. In each remaining such block both cut vertices belong to just two blocks. On a cycle of length $q\ge5$, two of its $q-2$ noncut vertices are two steps apart. Otherwise they form an independent set in the graph joining positions two steps apart. That graph is a union of cycles with independence number at most $q/2<q-2$. Extend at each end to an $X$ neighbor to obtain a four-edge path. Different blocks can share an internal path vertex only at a cut vertex. Every block meets at most two other candidates, so greedy selection retains at least one third with disjoint interiors. Thus this group of blocks also numbers $O(r)$ and each has only two incidences.

## The remaining chains of bridges and triangles

Remove all exceptional nodes from the incidence forest, namely nodes of degree different from two and the additional long-cycle nodes. Their number and degree sum are $O(r)$, leaving $O(r)$ unbranched chains. The blocks in order on each chain are bridges $B$ and triangles $T$, each with two distinct connecting cut vertices. The third vertex of each triangle has an $X$ neighbor. So does the cut vertex between consecutive bridges, since it had degree two in the original incidence tree and belongs only to those bridges.

Among every six consecutive blocks there are two such vertices joined by a simple path of length **two or six**.

* In $BBBB$ take the first and third intervening cut vertices, two edges apart.
* In $TT$ go two steps between the third vertices through the common cut vertex.
* In $TBB$ or $BBT$ take the third vertex of the triangle and the cut vertex between the bridges, two steps apart.
* In $TBTBT$ join the third vertices of the first and last triangles. Use one edge in each end triangle, the two bridges and two edges between the cut vertices of the middle triangle, totaling six.

These cases exhaust six blocks. An all-bridge string gives the first case. With a triangle and none of the first three cases, bridges beside a triangle cannot repeat and triangles cannot be adjacent. The string alternates, so six entries contain $TBTBT$.

Group each chain in sevens, using the first six of each group as above and leaving the seventh unused. At most six blocks remain at the tail. A witness needs neither the outer cut vertex of the first block nor that of the last. In $TBTBT$ the detour occurs only in the middle triangle. Thus the internal vertices used by different groups and chains are disjoint. Extend both ends to $X$ to get paths of length four or eight. Projecting each length separately shows there are $O(r)$ groups of seven. Including the chain tails, the total number of blocks is $O(r)$.

It remains to count vertices inside potentially large cycle blocks. The total number of block–cut incidences is $O(r)$. In each incidence tree the cut-vertex nodes have degree at least two, so they are at most as numerous as the block nodes and there are at most twice as many tree edges as blocks. In a cycle block with $s>0$ cut vertices, the noncut vertices form at most $s$ runs. Cut a single-block component open arbitrarily into one run. Every disjoint triple of consecutive vertices in a run again supplies a four-edge path with private interior. There are $O(r)$ groups and at most two leftover vertices per run. Hence there are $O(r)$ noncut vertices on cycle blocks. Bridges have at most twice their number of noncut vertices, and isolated vertices have been counted. This gives $|V(F)|=O(r)$ and proves $r\ge cn$.

## From a transversal bound to a disjoint packing

Use the diamond $K_4-e$ as a fixed planar graph. Containing a theta is equivalent to having a diamond minor. One direction follows by contracting along the three paths. Conversely, in each connected branch set of a minor model join its at most three attachment points by a minimal tree, obtaining a subdivision of the diamond. This is the usual conversion from a minor model of a subcubic target to a topological minor. If $k$ is the maximum size of a vertex-disjoint theta packing, the Erdős–Pósa theorem for planar minors gives a theta transversal of size $O((k+1)\log(2k+2))$. The lower bound $cn$ implies $k=\Omega(n/\log(2n))$. The $k$ thetas use at most $n$ vertices together, so at least half use at most $2n/k$ each. A theta has exactly one more edge than vertex, giving the required packing. See [Cames van Batenburg, Huynh, Joret and Raymond](https://www.advancesincombinatorics.com/article/10807-a-tight-erdos-posa-function-for-planar-minors).

## A cycle with an exact two-step adjustment inside each short theta

For each packed theta choose a shortest even cycle $C$ in the host subgraph induced by its vertices, and let $m=|C|$. Two of the three paths have the same parity, so the choice exists and $6\le m=O(\log(2n))$. The cycle has at most one chord. Indeed the ends of a chord must be in the same parity class on the even cycle, since otherwise an arc and the chord give a shorter even cycle. If two chords share an end, the arc between their other ends avoiding the shared end, together with the chords, gives a shorter even cycle. Both parts of the complementary arc through the shared end have length at least two. For disjoint noninterlacing chords replace two disjoint even arcs of length at least two by the chords to obtain a shorter even cycle. With alternating ends all four consecutive arc lengths have the same parity. Each pair of opposite arcs together with the chords makes an even cycle. Their two lengths sum to $m+4$, so one is shorter than $m$.

Apart from at most two chord ends, each cycle vertex has a neighbor off the cycle. We can always find two cycle vertices with **distinct** exterior neighbors whose two intervening arcs have lengths exactly $m/2-1$ and $m/2+1$. Number the vertices by $\mathbb Z/m$ and put $d=m/2-1$. If $m>6$, choose $i$ with $i,i+d,i+2d$ all avoiding the chord ends, since those ends exclude at most six starts. If neither consecutive pair of this triple admitted distinct exterior neighbors, the three exterior neighbor sets would all equal the same singleton. But $i+2d=i-2\pmod m$ and vertices two steps apart sharing an exterior neighbor give a 4-cycle. For $m=6$ we have $d=2$. Among the four or more nonchord ends some two are two steps apart, since the distance-two graph is two triangles. The same 4-cycle argument forbids a shared exterior neighbor for those two.

Each such short cycle thus has two ends with genuine exterior edges and a choice of a short or long local passage differing by exactly two steps. The selected cycles are vertex-disjoint. The outer ends of the two exterior edges are distinct **for each individual cycle**, but may coincide across cycles. Joining many such choices into a single simple cycle still needs an additional global connection argument.
