# Two obstructions to extracting a single power-of-two cycle from perfect matchings

[中文原文](eg64-bipartite-matching-dyadic-obstructions.zh.md) · [Catalogue](../library.en.md#n040) · [Lean scope](../lean.en.md)

> Conditional result, necessary condition or limitation. No complete Lean proof is claimed.

In finite simple cubic bipartite graphs, consider searching for a power-of-two cycle using one three-edge-coloring, or extracting one cycle from a matching symmetric difference of prescribed total size. The first construction extends to higher regularity.

## All three color matchings can miss every power-of-two cycle

**Proposition.** For any girth lower bound $g$ there is a connected vertex-transitive graph with a three-edge-coloring and with simple cycles of power-of-two length, such that every such cycle $C$ satisfies, for all three color matchings $M_i$,
$$
|C|-2|C\cap M_i|\ge4.
$$

For every perfect matching $M'$, the size $|M'\mathbin\triangle M_i|$ is a multiple of $12$. The three matchings in the assertion belong to one coloring.

In $\mathbb Z_6^2$ take $e_0=0,e_1=(1,0),e_2=(0,1)$. Use vertices $A_x,B_x$ on the two sides and color $A_xB_{x+e_i}$ by $i$. This graph is connected. Translations and the automorphism interchanging $A_x\leftrightarrow B_{-x}$ act transitively on its vertices. For a closed walk let $d_i$ be the number of steps of color $i$ from $A$ to $B$ minus the reverse count. Coordinate displacement gives $d_1,d_2\equiv0\pmod6$, and $d_0+d_1+d_2=0$ then gives $d_0\equiv0\pmod6$. The total count of each color has the parity of $d_i$, hence is even.

If a simple cycle alternates with $M_i$, in one orientation every step from $A$ to $B$ has color $i$ and every return step has another color, or the roles are reversed. Thus $|d_i|=|C|/2$, so $12\mid |C|$. The symmetric difference of $M_i$ and another perfect matching decomposes into disjoint such cycles and its size is divisible by $12$. For a power-of-two cycle, $|C|\ge4$ and the deficit $|C|-2|C\cap M_i|$ is a nonnegative multiple of four. Zero would give an alternating power-of-two cycle, just excluded.

Starting at $A_{(2,2)}$ in the base graph and following the colors $0101021012102021$ gives a sixteen-cycle. Its successive $A$ coordinates are
$$
(2,2),(1,2),(0,2),(0,1),(1,1),(2,0),(3,0),(3,1);
$$
and its $B$ coordinates are
$$
(2,2),(1,2),(0,2),(1,1),(2,1),(3,0),(3,1),(3,2).
$$

The coordinates are distinct within each side. The colors occur six, six and four times, so two of the matchings attain deficit four.

To increase the girth, take the binary homology cover of the current graph $H$. Vertices are $(v,z)$ with $z\in\mathbb F_2^{E(H)}$. Crossing base edge $e$ adds its unit vector to $z$. Take a connected component. Traversing a base simple cycle once changes the coordinate by a nonzero vector and twice returns to the start, giving a simple cycle of double length. Conversely a simple cycle upstairs projects to a cyclically nonbacktracking closed walk. If its length is less than $2g(H)$, a repeated base vertex would split it into two nonempty closed segments each containing a simple cycle. The projection would therefore be simple, impossible since its coordinate change would be nonzero. The girth at least doubles in each round. Base automorphisms lift by permuting edge coordinates. Adding a constant vector sends a chosen preimage to any chosen preimage of its image and then preserves the selected component. Each round preserves vertex transitivity and the three-edge-coloring. The restrictions modulo six for each color of a closed walk are inherited by projection. Repeated lifting of the original sixteen-cycle always gives an actual simple cycle of power-of-two length. See the [binary-cover girth argument](matching-contraction-cycles.zh.md).

Thus even a large collection of cycles of deficit at most two relative to a given matching may be disjoint as a family from the set of all power-of-two cycles. This example controls the three matchings of one coloring simultaneously. See [packing cycles of bounded deficit](eg64-matching-defect-cycle-packing.zh.md).

The first assertion also holds for each fixed regularity $r\ge3$. Replace the coordinate group by $\mathbb Z_6^{r-1}$ and take zero and the $r-1$ standard basis vectors as displacements for the $r$ colors. Displacement conservation gives divisibility by six of the signed step count for every nonzero color, then also for color zero since the sum is zero. The first two coordinates and color zero still supply the sixteen-cycle, and the cover argument is unchanged. The deficit of every power-of-two cycle relative to every color class of this entire $r$-edge-coloring is at least four.

## When the matching symmetric difference has power-of-two size

**Proposition.** There is also a sequence of 3-connected graphs $L_k$. Let $P_k$ be the largest power of two at most the dimension of the binary cycle space of $L_k$. For every perfect matching $M$ of $L_k$ there is a perfect matching $M'$ with $|M\mathbin\triangle M'|=P_k$. Yet every even edge set of size a positive multiple of $P_k$ has at least $\tfrac{25}{96}(49/47)^k$ nontrivial components. The required number of components at this scale tends to infinity.

Take the 50-vertex 3-connected cubic bipartite non-Hamiltonian Georges–Kelmans graph $J$. Fix $v\in V(J)$ and use $J-v$ as a three-port piece. The three ports have the same color, so a path between ports uses an odd number of vertices. Using all 49 would give a Hamilton cycle in $J$ by closing through $v$, so it uses at most 47 vertices. See [the Georges–Kelmans graph and an independent verification](https://arxiv.org/abs/2101.00943).

Put $H_0=J$ and in each round replace all vertices by $J-v$ to obtain $H_k$. Cubicity and bipartiteness persist by giving the ports the original base vertex's color. So does 3-connectivity. If two deleted vertices lie in different pieces, each piece loses at most one vertex and stays connected, and at most two edges between pieces disappear. If both lie in one piece, the other pieces are joined by the connected base with that vertex removed. Each surviving component of the damaged piece has a surviving port, since otherwise deleting those two vertices would disconnect $J$. A simple cycle crossing between pieces projects to a simple base cycle since each piece has only three external edges. Thus $H_k$ has $n_k=50\cdot49^k$ vertices and circumference at most $48\cdot47^k$. Cycles in $J$ have even length less than 50, and a cycle inside one piece has length at most 48.

Finally replace each vertex of $H_k$ by $K_{2,3}=K_{3,3}-v'$ with the three-vertex part as ports, obtaining $L_k$. The same argument gives 3-connectivity, $5n_k$ vertices and circumference at most $240\cdot47^k$. In each piece $M$ must match the two nonports to two distinct ports, leaving one port matched externally. The nonports and the two internally matched ports induce a $K_{2,2}$, an $M$-alternating four-cycle. Such four-cycles in different pieces are vertex-disjoint. Flip any subset simultaneously.

The cycle space dimension is $5n_k/2+1$, so $5n_k/4<P_k\le4n_k$ and $4\mid P_k$. Flipping in $P_k/4$ pieces gives size exactly $P_k$. In a cubic graph each nontrivial component of an even edge set is a simple cycle, so for total size at least $P_k$ the number of components exceeds
$$
\frac{5n_k/4}{240\cdot47^k}
=\frac{25}{96}\left(\frac{49}{47}\right)^k .
$$

This extends the cycle-space obstruction based on the Petersen graph to bipartite graphs and allows any perfect matching to be prescribed in advance. See [the rank-scale construction for general cubic graphs](eg64-rank-scale-cycle-space-obstruction.zh.md).

## Circuits and cocircuits in graphic matroids

A November 2026 manuscript by Wei, Wu and Zhang bounds the number of distinct circuit lengths in binary matroids. Applied to the cycle matroid of a 3-edge-connected cubic graph, their Theorems 1.6 and 1.7 give at least one length through a specified edge and at least two lengths overall, respectively. The manuscript also cites a stronger rooted path result of Gao et al. for graphs, giving two cycles through a prescribed edge whose lengths differ by one or two. None of these statements locates a power of two. See [Theorems 1.1, 1.6 and 1.7](https://arxiv.org/html/2611.23730v2#S1).

On the cocircuit side there is an exact interval of integers. Let $H$ be a simple 2-connected cubic graph, $e=uv$ and $d=g(H-e)$. Theorem 3.3 of that manuscript yields an induced tree containing $u$ and missing $v$, with connected complement and at least $h=d+\lfloor(d-1)/2\rfloor-2$ vertices. Remove a leaf other than $u$ at each step. Beyond its unique tree neighbor the leaf has neighbors in the current complement, which thus stays connected. For each $1\le s\le h$ this gives such a tree shore of order $s$. Its boundary is a minimal nonempty edge cut (a bond) containing $e$, of size $3s-2(s-1)=s+2$. Hence every integer from $3$ to $d+\lfloor(d-1)/2\rfloor$ is the size of a bond through $e$. See [Wei–Wu–Zhang, Theorem 3.3](https://arxiv.org/html/2611.23730v2#S3).

Take a graph above of girth greater than a prescribed power of two $P\ge4$. It is 2-connected since a connected finite vertex-transitive graph has a non-cut vertex and hence every vertex is a non-cut vertex. Each edge belongs to a bond of size exactly $P$, while the graph has no simple cycle of length $P$. Thus even in bipartite cubic vertex-transitive graphs, hitting the target on cocircuits need not give the same length on ordinary circuits.
