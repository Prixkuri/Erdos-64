# 4-cycles and 8-cycles in two matched cycles on a surface

[中文原文](eg64-facial-cycle-permutation.zh.md) · [Catalogue](../library.en.md#n131) · [Lean scope](../lean.en.md)

> Written result. No complete Lean proof is claimed.

Let the simple graph $G$ consist of two vertex-disjoint $n$-cycles $A,B$ and a perfect matching $M$ between them, where $n\ge3$. Fix a cellular embedding of $G$ in a closed surface of Euler genus $\gamma$. Write $N_j$ for the number of distinct simple cycles of length $j$. The counts apply to both orientable and nonorientable surfaces.

**Theorem.** If $A$ and $B$ each bound a face, then $N_4\ge n-2\gamma$. If exactly one bounds a face and $n\ge5$, then

$$4N_4+N_8\ge n-8\gamma+8.$$

In particular, in the second case $n>8\gamma-8$ guarantees a 4-cycle or an 8-cycle.

There is also a corollary for separating cycles. Suppose $G$ is embedded in a closed surface of Euler genus $\gamma$, possibly with nondisc faces. If either rim separates the surface, then for $n\ge5$ and $n>8\gamma-8$ the graph contains a 4-cycle or an 8-cycle. Indeed, the other rim lies on one side of the separating cycle, and all matching edges must attach from that side. Cap each boundary circle of a regular neighborhood of the graph with a disc. This gives a cellular embedding in which the separating cycle bounds a face. The resulting Euler genus is at most $\gamma$, since each complementary component of the neighborhood has Euler characteristic at most its number of boundary circles. If both rims bound faces after capping, the first part of the theorem applies since $n\ge5$ and $n>8\gamma-8$ imply $n>2\gamma$.

**Matching traversals by faces.** Let $u$ be the number of faces avoiding the matching. Cut the surface along $A,B$. Each rim lifts on the boundary to two circles of length $n$ or one of length $2n$. Mark the lift of each vertex to which its matching edge attaches. An unmarked boundary circle corresponds to a face avoiding the matching. Such a circle can only be one side of a two-sided rim. Thus $u$ counts the rims bounding faces.

Successive marks divide each marked boundary circle into intervals. Every interval occurs on exactly one facial boundary as the rim segment between consecutive matching traversals. A boundary circle with one mark counts as a single interval. Each original rim has $n$ marks and hence $n$ intervals.

The graph has $2n$ vertices and $3n$ edges, so Euler's formula gives $f=n+2-\gamma$ faces. Each traversal of a matching edge switches rims. Thus each face uses the matching an even number of times, with multiplicity. Let $F_2$ count the faces using it exactly twice. There are $2n$ matching traversals in all, so

$$2n\ge 2F_2+4(f-u-F_2),\qquad F_2\ge n+4-2\gamma-2u.$$

Each face counted by $F_2$ uses one interval from each rim. If both have length one, this is a quadrilateral face. A facial boundary of a simple cubic graph never immediately backtracks, so a boundary of length four is a simple cycle. Any two edges at a cubic vertex share only one facial corner. Hence distinct quadrilateral faces yield distinct 4-cycles. If $u=2$, all intervals have length one, proving the first part.

**One facial rim.** Suppose $u=1$ and $B$ bounds a face. All its intervals have length one, and the $n$ intervals of $A$ have total length $2n$. Put $h=n-F_2$, so $0\le h\le 2\gamma-2$. Exactly $h$ intervals of $A$ do not occur on faces counted by $F_2$. Among those faces let $Q$ be the number of quadrilaterals and $P$ the number of pentagons.

There are at most $Q+h$ unit intervals on $A$. Since the mean interval length is two, the number of intervals of length at least three is at most the number of unit intervals. Removing from $F_2$ the quadrilaterals and the faces with an $A$-interval of length at least three gives

$$P\ge F_2-Q-(Q+h)=n-2h-2Q.$$

Each face counted by $P$ takes two steps on $A$, one on $B$ and uses two distinct matching edges. These pentagons occupy $2P$ sides of matching edges, so at least $2P-n$ matching edges have such pentagons on both sides. Glue the two faces along any such edge. The outer boundary takes four consecutive steps on $A$, two consecutive steps on $B$ and the two outer matching edges. The steps are consecutive because the two faces take the intervals preceding and following the common mark on the boundary lift. As $n\ge5$, neither segment repeats a vertex and the segments lie on separate rims. Thus the outer boundary is a simple 8-cycle. The middle vertex of its two steps on $B$ recovers the common matching edge, so these 8-cycles are distinct. Hence $N_8\ge2P-n\ge n-4h-4Q$. Substitute $Q\le N_4$ and $h\le2\gamma-2$ for the second part.

**Counting 4-cycles for arbitrary attachments.** Suppose the two rims together have $t$ intervals of length greater than one between marks. At most $t$ faces counted by $F_2$ use such an interval, giving

$$N_4\ge n+4-2\gamma-2u-t.$$

For a two-sided rim with matching endpoints on both sides, color each vertex according to the side carrying its matching edge. The contribution to $t$ is the number of color changes around the rim. Each maximal monochromatic run is exactly the string of vertices skipped by an interval on the opposite side. If all matching ends are on one side, the contribution is zero.
