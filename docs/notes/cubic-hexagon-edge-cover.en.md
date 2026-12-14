# Cubic graphs with every edge on a hexagon

[中文原文](cubic-hexagon-edge-cover.zh.md) · [Catalogue](../library.en.md#n017) · [Lean scope](../lean.en.md) · [Computations](../../computations)

> Partial Lean coverage. Only the identified statements are formalized.

**Theorem.** Let $G=(V,E)$ be a nonempty finite undirected simple graph satisfying

$$
\bigl(\forall v\in V,\ \deg_G(v)=3\bigr)
\quad\text{and}\quad
\bigl(\forall e\in E,\ \exists\text{ a simple 6-cycle }C,\ e\in E(C)\bigr).
$$

Then $G$ contains a simple cycle of length exactly $2^k$ for some integer $k\ge2$. Triangles, pentagons and edges lying on just one hexagon are allowed.

[Lean](../../lean/Erdos64/MixedGluing.lean#L91) checks route choices on some short balanced cycles. A [separate triangle search](../../lean/Erdos64/TriangleHexagons.lean#L76) requires double coverage of nearby edges. The classification for single coverage and the global argument below still rely on written and computational checks.

Work in any connected component. We are done if a 4-, 8- or 16-cycle occurs. Assume none occurs. We recognize pieces in $G$ itself, prove they are glued in pairs along the edges of a simple base graph, then choose paths inside them. We use four types.

| Symbol | Piece | Interface edges |
|---|---|---|
| $H$ | A hexagon | Three alternating edges |
| $T$ | Three internally vertex-disjoint paths of length three between two branch vertices | The middle edge of each path |
| $P$ | A triangular prism with triangles $abc,ABC$ and side edges $aA,bB,cC$. Replace $AB,cC$ by three-edge paths | Middle edges of the two subdivided paths |
| $D$ | The same prism with all three bottom triangle edges replaced by three-edge paths | Middle edges of the three subdivided paths |

The ends of each interface edge are called ports. Distinct interfaces within a piece are vertex-disjoint.

## 1. Identifying the pieces containing triangles

By the finite rooted-triangle classification, each triangle uniquely determines an induced $P$ or $D$. This piece is the union of all hexagons using an edge of the triangle and contains no other triangle. A hexagon using vertices inside and outside the piece meets it in exactly one interface edge and its ends. We call the pieces determined by triangles prism pieces. See the [rooted-triangle classification and boundary lemma](rooted-triangle-hexagon-cores.zh.md).

The required classification is small. Its contraction idea can be expressed by short paths in the original graph. Between the three pairs of exterior neighbors of the triangle, the hexagons require exterior paths of two or three steps. The minimal label sets covering the three triangle edges and the three outgoing edges number ten. Add the required exterior paths successively, allowing internal vertices to coincide. Up to isomorphism preserving the rooted triangle, the witness unions have just three types of orders 7, 10 and 12. Every crossing hexagon in the seven-vertex type can be lengthened by two by rerouting, giving an 8-cycle. The one remaining crossing configuration in the twelve-vertex type has no legal hexagon completion at a neighboring port. Triangles and pentagons remain allowed throughout. See the [classification verifier](../../computations/verify_rooted_triangle_cores.py).

We also use a **five-edge detour for a specified edge**. For every interface edge $xy$ of $P,D$, the other side of the hexagon on the corresponding prism face gives a five-edge $x,y$ path whose four internal vertices are all nonports of the piece. In $D$ each side face involves just the port pair of its own bottom edge. In $P$ choose the side face containing the specified subdivided edge, which omits the other subdivided edge. This follows directly from the prisms in the table.

Two distinct prism pieces $C_1,C_2$ intersect in edges that are interfaces of both and their ends. First consider their rooted triangles. The exterior neighbors of the ports of $C_1$ are pairwise distinct, so no triangle crosses its boundary. If the second root triangle were inside $C_1$, the two roots and by uniqueness their pieces would coincide. Thus the second root lies entirely outside $C_1$. Every common edge lies in a hexagon of $C_2$ through an edge of its root. That hexagon crosses $C_1$, so the common edge is an interface of $C_1$. By symmetry it is also an interface of $C_2$. At a common vertex each piece uses at least two incidences, hence by cubicity they share an edge there. Thus at a vertex in both prism pieces they share precisely the same interface edge. A third prism piece cannot contain it, since the three noninterface edges from this vertex would have to be pairwise different with only two directions remaining.

## 2. Classifying hexagons outside the prism pieces

Delete all nonport vertices of every prism piece from $G$ and all its edges except interfaces, keeping all interface edges. Call the result $R$. The intersection property makes this consistent. The graph $R$ is triangle-free and subcubic. Vertices outside all prism pieces still have degree three. Ports of exactly one prism piece have degree two in $R$. At a port of two pieces only the interface edge remains, forming a single-edge component.

Except in these components, every edge of $R$ lies on a hexagon in $R$. For an edge in no prism piece, take any hexagon containing it in $G$. At each prism piece it can use only an interface, so the whole hexagon survives in $R$. For an interface of just one prism piece, take the third edge at one end leading outside that piece. A hexagon containing this third edge uses precisely the specified interface inside the piece and again survives in $R$.

Take all copies of $T$ in $R$ and call the hexagons contained in none of them ordinary. The analysis of hexagon intersections and branch vertices of $T$ needs only maximum degree at most three and absence of triangles, 4- and 8-cycles. Thus the [local lemmas in the triangle-free case](single-cover-hexagon-decomposition.zh.md) apply to $R$. When two distinct hexagons share at least two edges their union is exactly $T$. Intersecting ordinary hexagons share just one edge. A branch vertex of $T$ lies only on its three hexagons and in no other $T$.

**No vertex lies on three ordinary hexagons.** Otherwise their union is a thirteen-vertex patch $S$. The center is adjacent to three vertices joined pairwise by internally disjoint paths of length four, forming a simple outer 12-cycle. Indeed the three hexagons must use all three turns at the center.

- Suppose $S$ contains a prism port $x$. Since $S$ has minimum degree two, $x$ has degree exactly two in $R$ and its interface edge $xy$ belongs to $S$. Both $x,y$ have degree two in $S$, so $xy$ belongs to the outer 12-cycle. Replace this edge by the five-edge detour of Section 1 to get a simple 16-cycle. The four internal vertices of the detour were deleted from $R$ and cannot coincide with vertices of the outer cycle, even if other interfaces of the same prism meet $S$.
- If $S$ has no ports, the three midpoints of the four-edge paths are cubic in $R$ and each third edge lies on a hexagon of $R$. The [thirteen-vertex lemma](three-ordinary-hexagons.zh.md) needs only the subcubic host and these local conditions at the midpoints, giving a cycle of length 3, 4, 8 or 16 in $R$, a contradiction. Exterior hexagons at the midpoints may use retained interface edges.

## 3. Checking the other side of every interface

First consider an internal vertex $a$ of a $T$ arm $xaby$ when both $a,b$ are cubic in $R$. Their third edges are covered by hexagons. A hexagon through the third edge of $a$ cannot turn toward the branch vertex $x$, nor turn toward $y$ after reaching $b$. Thus every such hexagon follows the same three-edge path through $ab$. If there is just one and it is ordinary, it supplies $H$ on the other side. If it lies in another $T'$, the new branch vertices must be the exterior neighbors of $a,b$ and the middle edge of that arm of $T'$ is again $ab$. The branch vertices determine $T'$ uniquely, leaving no third piece. This is the local classification when both arm interiors are cubic. See the [turn-by-turn proof](single-cover-hexagon-decomposition.zh.md).

If $a$ has degree two in $R$, it is a port of exactly one prism. Its two edges in $T$ are $xa,ab$. One is a prism interface, and $x$ is cubic in $R$, hence not a port. Thus the interface must be $ab$, and $b$ also has degree two in $R$. Since a hexagon through $a$ must go through $x$, the vertices $a,b$ belong only to this $T$ in $R$. Restoring the prism joins the two pieces along $ab$. The same conclusion follows starting with $b$ bivalent.

Now consider a vertex outside all $T$. At degree three in $R$, coverage of its three incident edges requires at least two ordinary hexagons, and Section 2 excludes three. Thus there are exactly two sharing a unique incident edge. At degree two in $R$ every hexagon uses the same edge pair there, so there is just one ordinary hexagon. It meets the prism of this vertex along the interface. Vertices of degree one in $R$ have already been paired by two prisms.

Every branch vertex of a $T$ and every nonport of a prism now belongs to just one piece. Every other vertex belongs to exactly two pieces sharing just one incident edge. These common edges form a matching. The three interfaces of each ordinary hexagon therefore alternate, and the interfaces of $T$ are the middle edges of its arms. The pieces cover every original edge. Take pieces as base vertices and shared interfaces as base edges to obtain a loopless multigraph $B$ where $P$ has degree two and all other types degree three. Gluing back by the original endpoint correspondences recovers exactly $G$.

## 4. Parallel edges and simple cycles in the base

If two base vertices are joined along two different interfaces, we can take a cycle directly in the union of the two pieces.

- $H,H$ or $H,T$. Use one step in $H$ between the interfaces and one or two in the other piece. With $T$ choose the branch vertex so at most one interface needs an extra step. Otherwise at most two need one. The resulting cycle has length at most four and lies in triangle-free $R$. Noninterface edges on the two sides differ, excluding traversal of one edge twice.
- $T,T$. The two ends of each shared interface each give a two-edge path between branch vertices on the two sides. Equal pairings at the interfaces give a 4-cycle. Opposite pairings combine the four paths into an 8-cycle.
- With a $P$, first choose in the other piece a short path of length at most four avoiding the two interface edges in use. For $H,T,D,P$ respectively we can take 1, 2, 2, 4 steps. With its endpoints fixed, $P$ realizes every length in $[4,9]$ between the interfaces, including the complement to eight. It has only two interfaces, so there is no further contact. See the [ten-vertex path table](odd-prism-hexagon-theta-gluing.zh.md).
- With $D$ and no $P$, for each pairing of $D$ with $H,T,D$ all four endpoint identifications on the two shared interfaces give an 8-cycle. Even with a third parallel interface, the route of the first $D$ can avoid it entirely. This is a direct finite computation from the two pieces' port path tables. See the [twelve-vertex closure table](prism-twelve-ports.zh.md).

Thus assume $B$ simple. The [four-type gluing theorem](odd-prism-hexagon-theta-gluing.zh.md) gives a power cycle. Here is its cycle-selection argument.

1. If a base cycle visits $P$, take a shortest cycle through such a $P$. It has no chord. A run of $q$ consecutive $P$ pieces realizes the whole interval $[4q,8q+1]$ for any prescribed end contacts. Switch the other pieces one by one from short to long paths, increasing by at most six each time. An integer interval of width at least five fills these gaps. The attainable interval of the whole cycle reaches a power of two. For a cycle entirely of $P$ pieces, treating the last separately still gives $[4q,8q]$.
2. If a cycle visits $D$ but none visits $P$, take a shortest base cycle through a $D$. It too has no chord. If a chord ends at $D$, both subcycles contain $D$, and otherwise take the side containing $D$. Use $D$ and an adjacent piece as a consecutive pair. Regardless of the prescribed outer contacts and the middle interface orientation, the pair realizes at least all of $[8,13]$. The remaining segment is nonempty. Its short and long choices give lengths $L,U$ with switches increasing by at most six and $U-2L\ge1$. Thus all of $[8+L,13+U]$ occurs. Its upper end is at least $2(8+L)-2$. For any integer $a\ge2$ the least power of two at least $a$ is at most $2a-2$, as needed. See the [two-piece path table and endpoint enumeration](prism-twelve-ports.zh.md).
3. If every base cycle uses only $H,T$, apply the mixed gluing proof directly when bridgeless. Otherwise take a leaf component of the bridge tree after deleting bridges. It is connected and bridgeless, contains a cycle and has just one bivalent vertex, with all remaining vertices cubic, all of type $H,T$. A cycle has a cubic vertex, from whose unused edge a path can return to a different cycle vertex with its interior off the cycle. Thus the component has three internally disjoint paths with common ends. According to the parity of flips of the two local colorings at interfaces, two of these paths form a balanced base cycle. Take a shortest balanced cycle within that leaf component. Its chords in the original base still belong to the component, so the piecewise expansion proof applies. See the [proof with balanced cycles and arbitrary twists](mixed-hexagon-theta-gluing.zh.md).

The expansions form **simple** cycles because nonconsecutive pieces on a chordless base cycle have no common vertices and each shared interface is traversed by at most one side. In the pure $H,T$ case with chords a short route at a chord end is fixed separately to avoid collisions. This completes the theorem.

**Consequence for the original problem.** A cubic counterexample must have an edge lying on no simple hexagon. These hypotheses alone give no constant bound on the shortest power cycle. Even requiring bipartiteness and at least two hexagons through every edge, there are families whose shortest power cycle grows unboundedly with the base girth. See the [exact-length construction](hexagons-over-a-base.zh.md).

The global conclusion depends on mathematical arguments and finite checks. Only some local enumerations have Lean declarations. The original conjecture allows any nonempty finite simple graph of minimum degree at least three and assumes no hexagon coverage.
