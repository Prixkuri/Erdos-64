# At least three edges cross any clique partition of the original singletons after three-port contraction

[中文原文](eg64-cliques-of-singletons-in-three-port-contractions.zh.md) · [Catalogue](../library.en.md#n052) · [Lean scope](../lean.en.md)

> Written result. No complete Lean proof is claimed.

Let $G$ be a counterexample to Erdős–Gyárfás of minimum order among all finite simple graphs of minimum degree at least three, $n=|V(G)|$. Repeatedly contract triangles consisting entirely of degree-three vertices to obtain the [canonical partition](eg64-recursive-triangle-contraction.zh.md) and its simple quotient. Let $J$ be the graph induced there by the original singletons, including the vertices originally of degree greater than three. Its edges are precisely the original edges between two such singletons.

**Theorem.** For every partition of $V(J)$ into cliques, at least three edges of $J$ join different cliques. Equivalently deleting at most two edges cannot turn $J$ into a union of vertex-disjoint cliques. In particular $J$ has at least four edges. If it has exactly four, they form a $K_{1,4}$ and all four leaves have degree three in $G$.

## Cycle lengths after compressing the pieces

Following the [catalogue of turns through three-port pieces](eg64-three-port-small-shore-doubling.zh.md), replace each original triangle by a vertex, each seven-vertex piece by a triangle and each fifteen-vertex piece by a seven-vertex piece with the special turn aligned. Call the resulting graph $G'$, keeping each original singleton as one vertex. The canonical quotient is simple, as is each replacement, with at most one external edge between any two pieces. Thus $G'$ is simple of minimum degree at least three. Each original nonsingleton piece has three distinct ports. For each turn its actual costs (port-to-port path length plus one) form an integer interval $[a_v,b_v]$. Write the corresponding interval after replacement as $[a'_v,b'_v]$. The catalogue gives $a_v\le2a'_v$ and $b_v=2b'_v+1$ in every case. Original singletons always cost $1$.

A simple cycle in $G'$ crossing between pieces visits each piece at most once since each nonsingleton replacement has only three external edges. Let the cycle have length $P'$, using $u$ original singletons and $t$ other pieces with actual costs $w_v$ in the latter. Put $\Delta=\sum_v(b'_v-w_v)$. Independently choosing actual terminal paths in the original pieces on the same quotient cycle gives the full interval $[A,B]$ of original cycle lengths, with
$$
      A\le 2P'-u,\qquad B=2P'+t-u+2\Delta,
      \qquad \Delta\equiv u-t-P'\pmod2 .
$$

The last congruence uses oddness of all $b'_v\in\{1,3,7\}$. Counting consecutive vertices along the cycle, $u-t$ is the number of cycle edges between original singletons minus the number between other pieces.

Let $u_0,t_0$ be the total numbers of original singletons and nonsingleton pieces in the canonical quotient and $m=|E(J)|$. Each nonsingleton piece originally has twice the replacement's order plus one. Counting edges between the two types gives at least $3u_0-2m$ from the singleton side and at most $3t_0$ from the nonsingleton side. Hence
$$
              2|V(G')|=n+u_0-t_0,\qquad 3(u_0-t_0)\le2m .
$$

## Lower bound on edges between cliques

Suppose at most one edge crosses the partition. Contract each clique in $G'$ and discard its internal edges. A clique has at most three vertices since the original graph has no four-cycle. A two-vertex clique has at least four outgoing edges. A three-vertex clique does too since the canonical quotient has no triangle made entirely of cubic vertices. Contraction creates no parallel edges. Indeed at most one edge remains between different cliques. If two clique vertices $v,w$ met the same vertex of one replacement outside the cliques, this replacement would have to be an original triangle compressed to a vertex. Every port of the other replacements has just one external edge. The corresponding ports of the triangle are distinct, so their edge together with $vw$ and the two external edges gives an original four-cycle.

The resulting graph is simple of minimum degree at least three. Its order is less than $n$ if a nonsingleton piece was replaced or a nonsingleton clique contracted. If neither occurred, then $G=J$ with all edges between cliques, and a finite simple graph of minimum degree at least three cannot have at most one edge. Thus the smaller graph has a simple cycle of power-of-two length $P\ge4$. Connect its ends within each clique using at most one clique edge. This gives a simple cycle in $G'$ of length $P'=P+k$, where $k$ counts the internal clique edges actually used. It cannot lie wholly within a replacement outside the cliques since the catalogue replacements contain no power-of-two cycle internally.

The $k$ internal edges used come from distinct cliques, so $u\ge2k$. The number $l$ of crossing edges used satisfies $l\le1$, hence $u-t\le k+l$. Thus $A\le2P$. For $k\ge1$, $k+l\le2k$ gives $B\ge2P$. For $k=0$ we have $u-t\le1$. If $u-t=1$ then evenness of $P$ forces $\Delta$ odd, again giving $B\ge2P$. This gives a $2P$-cycle in the original graph, a contradiction. The same lift works for any power-of-two cycle obtained by first deleting some original singleton edges and then contracting cliques, provided the restored cycle has $u\ge2k$ and $u-t\le k+1$.

Suppose exactly two edges cross the partition. If one has both ends in singleton cliques, merge those two cliques to reduce to the excluded one-edge case. Thus take a crossing edge $f$ with an end in a nonsingleton clique. Delete $f$ before contracting all cliques. The preceding argument gives simplicity. Each nonsingleton clique originally had at least four outgoing edges and can lose at most one from deleting $f$, so it still has degree at least three. Only the other end of $f$ could now have degree two.

Let $p,q$ count cliques of sizes two and three respectively. Then $m=p+3q+2$ and $p+q\ge1$, so
$$
                   u_0-t_0\le 2m/3\le 2p+4q .
$$

The resulting graph has $|V(G')|-p-2q$ vertices. If there is a degree-two vertex take two copies identified only at it. This gives a simple graph of minimum degree at least three and order $2|V(G')|-2p-4q-1<n$. Otherwise one copy suffices. A power-of-two cycle in the smaller graph is contained entirely in one copy in the identification case. Only one crossing edge is available on restoration. Thus the previous argument gives a $2P$-cycle in the original graph, proving the crossing-edge lower bound.

If $m\le3$ and an edge exists, using one edge as a clique leaves at most two crossing edges. If $m=4$ and two edges are disjoint, making each a clique again leaves just two crossing edges. Thus the four edges meet pairwise. If two meet at $x$ and a third avoids $x$, the third must join their other ends, forming a triangle. No fourth edge can meet all three. Therefore the four edges form a star.

If a leaf $c$ has degree at least four in $G$, delete its star edge $xc$ in $G'$. Both ends still have degree at least three. Make one of the three remaining star edges $xa$ a two-vertex clique, delete another star edge and contract $xa$. The contracted clique has degree at least three and at most one uncontracted leaf drops to degree two. At most one crossing edge remains. Originally $m=4$, so $u_0-t_0\le2$. If a degree-two vertex exists, two copies identified just there have $2|V(G')|-3<n$ vertices. Otherwise take one copy. Again a power-of-two cycle of the smaller graph lifts as above, a contradiction. Thus all four leaves have degree exactly three.

## Turns for the six pairs of leaves of a four-leaf star

Suppose $J$ consists of a four-edge star centered at $x$ and possibly isolated vertices. Choose leaves $y,z$ and call the other leaves $c,d$. The canonical quotient has two kinds of paths joining the chosen pair outside the star.

1. There is an exterior $y,z$ path $R$ whose internal pieces are all original triangles or copies of $H'_7$ using the special turn. With $a,b$ pieces of these two kinds respectively, $P=1+a+2b$ is a power of two, possibly $P=2$. Closing through the star center gives the full interval $[2P+1,3P+b]$ of original lengths.
2. There is an exterior $y,z$ path $S$ alternating original singletons with nonsingletons. Traversing all vertices of each compressed piece on this path in $G'$ and closing through the star center can give a power-of-two cycle of length $Q\ge4$. The maximum original length on this quotient cycle is $2Q-2$.

For the first claim delete $xc$ in $G'$ and contract $xy,xz$ together, retaining any parallel edges. The three contracted vertices have no other edges between them, so there are no loops. The contraction vertex has degree at least $4+3+3-1-4=5$ and every other vertex except $c$ still has degree at least three. If there are parallel edges use a pair as a cycle with $P=2$. Otherwise take two copies identified just at $c$, with $2|V(G')|-5<n$ vertices. Thus one copy contains a power-of-two cycle of length $P\ge4$. Restoring the unique path in the contracted tree gives a simple cycle in $G'$ of length $P+k$, $k=0,1,2$. Even a two-cycle restores to a simple cycle since $G'$ is simple and its two external edges are distinct. Replacements internally have no power-of-two cycle, so the restored cycle must cross between pieces.

For $k=0,1$ we have $u\ge2k$ and $u-t\le k+1$ since $xd$ is the only uncontracted star edge. Both cases lift to $2P$, hence $k=2$. The restored cycle uses both $yx,xz$ and cannot use $xd$. Thus $u-t\le2$, giving $B\ge2P$. The original interval misses $2P$ only if $A>2P$. Summing over nonsingletons gives
$$
       A=2(P+2)-u-\sum_v(2a'_v-a_v)-2\sum_v(w_v-a'_v).
$$

The vertices $y,x,z$ force $u\ge3$. Both sums are nonnegative, so $u=3$ and both vanish. The only catalogue turns with $2a'_v=a_v$ are those in original triangles and the special turn of $H'_7$. Their compressed minimum costs are one and two respectively. Thus $P+2=3+a+2b$. Adding the original turn intervals $[2,3]$ and $[4,7]$ with these multiplicities and the cost three on the star gives the claimed interval.

For the second claim again delete $xc$ and contract only $xd$. A common neighbor of its ends in $G'$ would come from an original singleton, contradicting the star structure, or from a compressed original triangle, giving an original four-cycle. Thus contraction is simple and its vertex has degree at least three. Identify two copies at $c$ only. There are $2|V(G')|-3<n$ vertices, so by minimality one copy has a power-of-two cycle of length $Q\ge4$. If restoration uses $xd$, at most one other star edge can occur and the $k=1$ estimate lifts to $2Q$. If it avoids $xd$ and misses either $xy$ or $xz$, the $k=0$ estimate also lifts. Thus restoration avoids $xd$ and uses both $xy,xz$. Now $A\le2Q$ and $u-t\le2$. Since $B<2Q$ we have $u-t>2\Delta$ and $u-t\equiv\Delta\pmod2$, forcing $u-t=2,\ \Delta=0$. The two star edges account for the entire difference, so no two nonsingletons are consecutive. Also $w_v=b'_v$ equals the order of each replacement. This proves the second claim.

## Two exterior paths for the same pair of leaves

Fix $y,z$ and take $R,S$ as above. Write $[D,2Q-2]$ for the full original length interval of the quotient cycle through $S$ and the star center.

If $R$ contains at least two pieces, the only possible common portions of $R,S$ are the terminal leaves and the first edge from each end. Indeed each middle piece of $R$ already has two edges to nonsingletons and at most one to an original singleton, so $S$ cannot go through it. The first piece of $R$ already sends one edge to the next nonsingleton. If $S$ also visits it, $S$ must use the other two edges, one going to $y$. Likewise at the last piece. Remove common initial and final edges and the corresponding leaves from both paths. What remains is internally vertex-disjoint and distinct since $R$ contains an edge joining two nonsingletons and $S$ does not. Together the paths give a simple quotient cycle avoiding the star center.

Suppose $j$ triangles and $h$ copies of $H'_7$ at the ends are shared, where $j+h\le2$. The full original length interval along the new quotient cycle is
$$
     [\,2P+D-3-3j-5h,\quad 3P+b+2Q-6-4j-8h\,].
$$

Indeed add the intervals of the two old cycles through the center. Drop both copies of its cost and keep one copy each for $y,z$, reducing both endpoints by four. Each shared terminal piece also removes the remaining cost of the corresponding leaf and replaces two turns by the new turn in the piece. Every triangle turn has spectrum $[2,3]$, giving further reductions of three and four. In a shared $H'_7$ the turn in $R$ is special while the old turn in $S$ and the new exterior turn are the two ordinary turns, giving reductions of five and eight. Each piece is visited once on the new cycle, so every length in the interval is attainable.

This restricts the powers of the two witnesses. If $S$ contains $l$ nonsingleton pieces, the former cycle through the center has exactly $l+2$ original singletons. Each compressed order is $b'_v\ge1$ and the minimum original turn cost satisfies $a_v\le b'_v+1$, so
$$
 Q=l+2+\sum_v b'_v\ge 2l+2,\qquad D\le Q+l\le (3Q-2)/2 .
$$

For $P\ge8$ the path $R$ contains at least two pieces. If $Q\ge4P$, the lower endpoint of the exterior interval is at most $2P+3Q/2-4\le2Q$ and the upper at least $2Q+3P-22\ge2Q$, impossible in the original graph. If $P\ge32$ and $Q=P$, the lower endpoint is below $4P$ and the upper at least $5P-22\ge4P$, again impossible. Thus for $P\ge32$ every traversal witness of this kind for the same leaves satisfies $Q\le P/2$ or $Q=2P$.

For $P\ge8$ the two boundary ratios impose further restrictions on the pieces. If $Q=P/2$, the lower endpoint is below $4P$, so the upper must be strictly below $4P$, giving $b\le5+4j+8h\le21$. If $Q=2P$, the upper endpoint is at least $7P-22\ge4P$, so the lower must exceed $4P$, giving $D-Q\ge4+3j+5h$.

## Two exterior paths sharing a leaf

Choose distinct leaves $y,z,w$. If two paths of the first kind from $y$ to $z,w$ share no nonsingleton piece, concatenate them and close through $z,x,w$ to get a simple quotient cycle. Let the powers be $P_1,P_2$ and the numbers of special seven-vertex pieces be $b_1,b_2$. Each exterior path's original length is the length of the cycle closed through the center minus two. Thus the new cycle has full interval
$$
       [\,2(P_1+P_2),\ 3(P_1+P_2)+b_1+b_2-2\,].
$$

If $P_1=P_2$ the lower endpoint is $4P_1$. If $P_2=2P_1$ the interval contains $8P_1$ since $P_1\ge2$. Thus equal or consecutive powers force a shared nonsingleton piece.

In particular a path for $P=2$ uses only one original triangle. If two pairs of leaves sharing a leaf both have such paths, their triangles must agree. Each triangle piece has just three ports. Hence the pairs with a $P=2$ path on the four leaves form disjoint edges or a triangle, at most three pairs. For at least three of the six pairs every exterior path of the first kind therefore satisfies $P\ge4$.
