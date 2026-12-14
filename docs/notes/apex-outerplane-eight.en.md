# A 4- or 8-cycle when one vertex deletion gives an outerplanar graph

[中文原文](apex-outerplane-eight.zh.md) · [Catalogue](../library.en.md#n004) · [Lean scope](../lean.en.md)

> Written result. No complete Lean proof is claimed.

**Theorem.** Let $G$ be a nonempty finite simple graph of minimum degree at least three. If $G-z$ is outerplanar for some vertex $z$, then $G$ contains a simple cycle of length four or eight. The bound eight is sharp.

## Reduction to a marked 2-connected block

In $O=G-z$ mark every neighbor of $z$. The minimum degree of $O$ is at least two, and every degree-two vertex is marked. A simple path of length two or six between marked vertices closes with two edges to $z$ to give the required cycle. Suppose for contradiction that $G$ contains neither a square nor an 8-cycle.

Choose a component of $O$. Take it as $B$ if 2-connected, otherwise take an end block $B$ of its block-cut tree. A bridge end block would have a noncut endpoint of degree one in the component. Thus $B$ is 2-connected with at least three vertices. Except for at most one cut vertex each vertex has the same degree in $B$ as in $O$. Hence at most one degree-two vertex of $B$ is unmarked. Call it $c$ if it exists.

Fix an outerplane embedding of $B$. Its outer boundary is a simple spanning cycle and interior chords divide the polygon into bounded faces. The weak dual $T$ with nodes the bounded faces and edges the shared chords is a tree. Choose an outer edge $e_0$, incident with $c$ if present, and root at its bounded face. The common endpoint of two consecutive outer edges of a face has degree two in $B$. In particular $c$ belongs to just the root among bounded faces.

If $T$ has one face then $B$ is a cycle. Take the two neighbors of $c$ if it exists, otherwise those of any vertex. They are marked and form the ends of a two-step path through that vertex, a contradiction.

## A deepest face with triangular ears

Every nonroot face with no children is triangular. Its boundary consists of the chord shared with its parent and a path of $r\ge2$ outer edges. Its $r-1$ interior vertices are marked and have degree two. If $r\ge4$, the first three interior vertices give a two-edge path with marked ends. If $r=3$, the face is a square. Thus $r=2$. Call the triangle an ear and its marked degree-two vertex the tip.

Take a face $F$ with children as far from the root as possible. Every child is an ear. Write $e$ for the chord shared with the parent or $e=e_0$ at the root. Removing $e$ leaves the path $x_0,x_1,\ldots,x_k$ around $F$, where $k\ge2$ and $e=x_kx_0$. Label its $k$ edges by a binary word $w$, zero for outer edges and one for chords with child ears. For a chord $x_ix_{i+1}$ write $t_i$ for the ear tip, starting at $i=0$. The word contains at least one digit $1$. Every tip is marked. The common vertex $x_i$ of consecutive zeros is also marked, being an internal degree-two vertex. Even if $F$ is the root, the only possible exception is one of $x_0,x_k$. The ear tips are distinct and off the boundary of $F$.

First consider the path with the child ears alone. Renumber the first edge of each substring as zero. The right column gives forbidden simple paths with marked endpoints.

| Substring | Path |
|---|---|
| $11$ | $t_0,x_1,t_1$ |
| $001$ | $x_1,x_2,t_2$ |
| $100$ | $t_0,x_1,x_2$ |
| $0000$ | $x_1,x_2,x_3$ |
| $10101$ | $t_0,x_0,x_1,x_2,x_3,x_4,t_4$ |

Append zeros or ones and discard words with these substrings. Every word of length at least six has a six-letter prefix.

| $k$ | All avoiding words |
|---|---|
| $1$ | $0,\ 1$ |
| $2$ | $00,\ 01,\ 10$ |
| $3$ | $000,\ 010,\ 101$ |
| $4$ | $0101,\ 1010$ |
| $5$ | $01010$ |
| $6$ | None |

Restore $e=x_kx_0$. At $k=2$ both words with a one give a square by joining the triangular face to an ear along their shared chord. At $k=3$ the face itself is a square. At $k=4$ reverse if needed to get $w=0101$. Then

$$
t_1,x_2,x_1,x_0,x_4,x_3,t_3
$$

is a six-edge path with marked ends. At $k=5$ the face is a hexagon and $01010$ gives two ear chords. Replacing each by the two-edge path through its ear tip makes an 8-cycle. All cases contradict the assumption.

## Attaining the bound

Attach triangular ears outside a hexagon on three alternating edges, then add a vertex $z$ joined to the three ear tips. The resulting ten-vertex graph is cubic and deleting $z$ gives the stated outerplane drawing. Away from $z$, every cycle except an ear goes around the hexagon with possible detours through tips, so has length at least six. A square through $z$ needs two tips with a common neighbor, impossible because the three alternating edges have disjoint ends. Thus there is no square. Replacing any two ear chords on the hexagon by their two-edge paths gives an 8-cycle. In the other direction, $K_4$ lies in the same class and has a square but no 8-cycle.
