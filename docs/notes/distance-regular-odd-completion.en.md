# The remaining odd-girth cases for distance-regular graphs

[中文原文](distance-regular-odd-completion.zh.md) · [Catalogue](../library.en.md#n026) · [Lean scope](../lean.en.md) · [Computations](../../computations)

> Written and computational evidence. No complete Lean proof is claimed.

**Theorem.** Every finite connected distance-regular graph of valency at least three has a simple power cycle. The [shortest-cycle intersection lemma](distance-regular-girth-cycles.en.md) handles even girth, and odd girth $g\ge5$ when the next power of two above $g$ differs from $g+1$. We give the remaining cases.

## Triangles

For $g=3$, the intersection number $a_1$ counts triangles through each edge. For $a_1\ge2$, the two triangles around a common edge give a 4-cycle. If $a_1=1$, each edge belongs to exactly one triangle, pairing incident edges at each vertex. The valency $k$ is even and at least four. In the bipartite incidence graph of vertices and triangles the degrees are $k/2\ge2$ and 3. Take a shortest cycle of length $2t$. Two distinct triangles have at most one common vertex, so $t\ge3$.

List the triangles in order on this cycle. Each contains two listed cycle vertices and a third vertex. The third cannot be another cycle vertex, since the shortest incidence cycle would have a chord. Two triangles cannot share their third vertex. The shorter incidence arc between them has length at most $t$ and would close with the two steps through that vertex into a simple cycle of length at most $t+2<2t$. Thus in each triangle independently take a single edge or two edges via its private third vertex. This realizes every length from $t$ to $2t$. The argument applies to any nonempty finite graph in which each edge is in exactly one triangle and each vertex is in at least two.

## Three mutually compatible exterior arcs at valency at least four

Let $g=2h+1\ge7$. Assume only minimum degree at least four and coverage of every simple $h$-edge path by a shortest cycle. If one path lies on two such cycles, their intersection is exactly that path, yielding a $(g+1)$-cycle by their complementary arcs. [Intersection proof](distance-regular-girth-cycles.en.md) It remains to consider unique coverage of every $h$-edge path. In this case there is a **cycle of length $2g+2$**.

Fix a shortest cycle $C$. In cyclic order divide it into an $(h-1)$-edge path $P_1$ from $u$ to $x$, a two-edge path $P_2$ from $x$ to $y$, an $(h-1)$-edge path $P_3$ from $y$ to $v$ and the remaining edge $vu$. The four endpoints are distinct.

For any $(h-1)$-edge path $P$ on $C$, list the available exits at either end, excluding the edge of $P$ there. Shortest cycles containing $P$ give a **perfect matching** of these lists. Prescribing an edge at just one end gives an $h$-edge path whose completion exists and is unique. The cycle $C$ itself uses one matched pair. If one chooses an edge off $C$ at one end, the matched edge at the other is also off $C$. The resulting shortest cycle intersects $C$ exactly in $P$, since two shortest cycles sharing an edge intersect in a path and here diverge at both ends of $P$.

First choose a shortest cycle $C_2$ meeting $C$ exactly in $P_2$. Use the matching when $h=3$. For $h\ge4$ take an exterior edge at each end of $P_2$, extend the resulting four-edge path to $h$ steps without backtracking and complete it. The two outside ends must differ and the extension cannot repeat a vertex, by girth. At $x$ take an edge outside $C$ unused by $C_2$, possible since $d(x)\ge4$. Use the matching to complete $C_1$ meeting $C$ exactly in $P_1$. Likewise choose an exterior edge at $y$ unused by $C_2$ to complete $C_3$ meeting $C$ exactly in $P_3$.

Two shortest cycles of odd girth passing through a vertex with no common incident edge there have no further common vertex. Otherwise their shorter arcs to such a vertex each have length at most $h$. They differ, giving a cycle of length at most $2h<g$. Thus $C_1,C_2$ share only $x$, and $C_2,C_3$ share only $y$.

Suppose $C_1,C_3$ share a vertex $r$. Their intersections with $C$ show $r\notin C$. The shorter arcs from $u,v$ to $r$ on the two cycles both avoid $uv$ and have length at most $h$. Their union contains a simple $u,v$ path, which closes with $uv$. Thus both arcs have **length exactly $h$**. Number $C_1$ from $u$ in the direction of $P_1$. Then $x$ is at position $h-1$, and $r$ can only be at position $h$ or $h+1$. There is a path from $x$ to $r$ of length at most two off $C$ except at $x$. Counting from $v$ backwards along $P_3$ gives the same conclusion from $y$. Their union contains an $x,y$ path of length at most four outside $C$ internally. Closing with $P_2$ gives a cycle of length at most six, contrary to $g\ge7$.

Replace each $P_i$ by its complementary arc in $C_i$. The intersections proved above ensure simplicity. The length is

$$ (h+2)+(2h-1)+(h+2)+1=4h+4=2(g+1). $$

Distance regularity gives coverage of each $h$-edge path by a shortest cycle. Thus for the remaining odd girths $g=2^j-1\ge7$ at valency at least four, the two cases give $2^j$ or $2^{j+1}$.

## Cubic distance-regular graphs

Table 1 and Lemma 1 of Biggs, Boshier and Shawe-Taylor list all thirteen cubic distance-regular graphs. Eight are bipartite. The other five are $K_4$, the Petersen graph, the dodecahedral graph, the Coxeter graph and $S(17)$, of girths $3,5,5,7,9$. For instance the three rows with $\beta>0$ start with $\alpha$ columns $(c_i,a_i,b_i)=(1,0,2)$ followed by $(1,1,1)$, giving girth $2(\alpha+1)+1$. Substitution of $\alpha=1,2,3$ gives $5,7,9$. [Classification, Table 1](https://doi.org/10.1112/jlms/s2-33.3.385)

Only the Coxeter graph needs an extra check. Its diameter is four and $c_4=2$. For any vertices at distance four there are two geodesics of length four with different penultimate vertices. An internal meeting would give distinct suffixes each of length at most three, yielding a cycle of length at most six in a graph of girth seven. Thus their interiors are disjoint and they form an 8-cycle. This covers all valencies and girths for distance-regular graphs. General graphs of minimum degree three need not satisfy the path coverage assumption.

## Direct construction at minimum degree three with full half-girth coverage for $g\ge15$

No distance regularity or degree-four vertex is needed. Let $h\ge7$, $g=2h+1$, and suppose each simple $h$-edge path lies on a $g$-cycle. On a central $g$-cycle take successive arcs $P_1=ux$ and $P_2=xv$ each of length $h-3$, with $ux,xv$ denoting paths. Of the seven remaining edges from $v$ to $u$, reserve one edge at each end and call the middle five-edge arc $P_3$. Choose one exterior edge $xw$ and two distinct nonbacktracking continuations at $w$. Extend each of $P_1,P_2$ by $xw$ and its respective continuation at the $x$ end and by one exterior edge at the other end. Each prescribed path has length $(h-3)+2+1=h$ and is simple since it is nonbacktracking and shorter than the girth. Complete to $g$-cycles $C_1,C_2$ meeting the central cycle exactly in $P_1,P_2$. They meet each other exactly in $xw$, diverging at $x,w$ and intersecting in a path because they share an edge. Extend $P_3$ at both ends by one exterior edge to length $7\le h$, extend without backtracking to length $h$ and complete to a cycle $C_3$ meeting the central cycle exactly in $P_3$.

Each $C_i$ for $i=1,2$ is separated from $C_3$ by one reserved edge on the central cycle. If they met at $r$, the preceding argument across an edge would force both distances along these cycles from $r$ to the respective ends of that edge to equal $h$. Write $t_i=h-3,t_3=5$. From the other ends of the two segments we can reach $r$ off the central cycle except for the starting points in at most $h+1-t_i$ and $h+1-t_3$ steps. The central arc avoiding the two segments and their intervening edge has length $2h-t_i-t_3$. This produces a simple cycle of length at most $4h+2-2(t_i+t_3)=2h-2$, a contradiction. Thus $C_3$ misses both other cycles.

Traverse the three complementary arcs and two reserved edges, switching directly between the first two arcs at $w$ to omit the reversal $w,x,w$. The intersections above ensure simplicity. Since the three paths $P_i$ have total length $g-2$, the cycle has length $2+3g-(g-2)-2=2g+2$. For $g=2^j-1\ge15$ this gives a power cycle under minimum degree three and full half-girth coverage, allowing the numbers of shortest cycles covering different paths to vary.

## Five exterior paths suffice at girth seven

More generally take a connected graph of minimum degree at least three in which every three-edge path lies on a shortest 7-cycle. If there is no 8-cycle, each such path is on exactly one 7-cycle. At any two-edge path we get the perfect matching of exits above. Hence vertices at distance two have equal degrees. The equality propagates along even walks, and in a connected graph with an odd cycle every two vertices have an even walk between them. The graph is regular. Valency at least four is covered by the three exterior arcs. It remains to handle cubic graphs without assuming distance regularity.

Label a central 7-cycle $c_i$ modulo seven, with unique exterior neighbors $u_i$. For distinct indices these neighbors can neither coincide nor be adjacent, since the shorter central arc would close a cycle of length at most six. In the exit matching of $c_i,c_{i+1},c_{i+2}$ the central cycle uses one pair, leaving exactly the two exterior edges paired. Hence there is a three-edge path between $u_i,u_{i+2}$. Neither internal vertex is among any $c_j,u_j$. The three incident edges at each central vertex are fixed and distinct outer neighbors are nonadjacent.

Starting with this fourteen-vertex skeleton add the paths from $u_i$ to $u_{i+2}$ in turn. Number new vertices by first appearance. Either internal vertex can be any previous exterior internal vertex or the next new vertex, with the two choices distinct. When inserting an edge that is still absent, reject if it exceeds the degree cap of three or if its endpoints already have a simple path of length 2, 3, 4, 5, 7 or 15. A girth-seven host without 8- or 16-cycles must supply a full surviving branch. After inserting $0,1,2,3,4,5$ paths the labeled state counts are **1, 1, 1, 2, 1, 0**. Thus the cubic case also gives an 8- or 16-cycle. [Complete enumeration](../../computations/verify_heptagon_paths.py)
