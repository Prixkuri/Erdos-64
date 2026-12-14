# Four-cycles remaining after triangle contractions in cubic graphs

[中文原文](eg64-cubic-quotient-squares.zh.md) · [Catalogue](../library.en.md#n058) · [Lean scope](../lean.en.md)

> Written result. No complete Lean proof is claimed.

Let $G$ be a finite simple cubic graph with no cycles of lengths $4,8,16,32$. Longer powers of two need not be excluded. Apply the [canonical contraction of cubic triangles](eg64-recursive-triangle-contraction.zh.md) to obtain a simple cubic triangle-free graph $Q$. Its vertices represent four kinds of pieces in the original graph, singletons $V$, triangles $T$, seven-vertex pieces $H$ and fifteen-vertex pieces $F$.

**Theorem.** The union of all four-cycles of $Q$ has two types of mutually vertex-disjoint connected components, isolated four-cycles and copies of $K_{2,3}$. In the latter type exactly one of the degree-three vertices represents a triangle, with the other four vertices all representing singletons. It corresponds to a seven-vertex piece in $G$ with the same full interval of path lengths for each of the three port pairs. Contract all these copies of $K_{2,3}$ simultaneously. The resulting graph is still simple cubic and triangle-free, and all its four-cycles are pairwise vertex-disjoint. Both the contracted graph and its partition of $G$ are uniquely determined by $G$.

## Two expansion types for a four-cycle

A turn at a base vertex contributes the internal path length in its original piece plus one. A singleton $V$ contributes $1$, a triangle $T$ contributes $[2,3]$, ordinary and special turns of $H$ contribute $[3,7]$ and $[4,7]$ respectively, and the two types in $F$ give $[4,15]$ and $[6,15]$. Intervals on a base cycle add independently and every integer in the sum gives a simple cycle in the original graph.

Just two multisets of pieces on a base four-cycle can avoid the forbidden lengths, in any order.

$$\mathrm I=V,V,V,T,\qquad \mathrm {II}=V,T,T,H\quad (H\text{ uses the special turn}).$$

To check this, if $F$ occurs, the upper endpoint is at least $18$. If the lower endpoint is at most $16$, length $16$ occurs. In general write $n_F,n_H,n_T$ for the piece counts. The upper endpoint is $4+14n_F+6n_H+2n_T$ and the lower is at most $4+5n_F+3n_H+n_T$. For $n_F\ge2$ the upper is at least $32$ and the lower at most $24$. For exactly one $F$, a lower endpoint above $16$ requires at least two $H$ among the other three, and $3n_H+n_T\ge8$ forces all three to be $H$, so the upper endpoint exceeds $32$ too.

With no $F$, consider $n_H$. For $n_H\ge2$ the upper endpoint is at least $16$ and the lower at most $16$. For $n_H=1$ the upper endpoint is $10+2n_T$ and the lower $6+n_T$ for an ordinary turn or $7+n_T$ for the special turn. Only $n_T=2$ with a special turn skips both $8,16$. For $n_H=0$ the interval is $[4+n_T,4+2n_T]$, leaving only $n_T=1$. This proves the classification.

## Intersecting four-cycles

In a cubic graph cycles meeting at a vertex must share an edge. Two four-cycles sharing just one edge and otherwise having distinct vertices have a six-cycle as their perimeter. Neither end of the common edge can be $H$ since the two cycles use different turns there and $H$ has just one special turn. For two type I cycles their union contains one or two triangles $T$ and the perimeter interval contains $8$. For one of each type the common ends must be $V,T$. The perimeter has three $V$, two $T$ and one $H$. The latter still uses its special turn from the four-cycle. The upper endpoint is $16$ and the lower $11$. For two type II cycles the common ends are $V,T$ or $T,T$, giving perimeters $V,T,T,T,H,H$ or $V,V,T,T,H,H$ respectively. Both intervals contain $16$. Thus sharing just one edge is impossible.

Two four-cycles sharing two nonadjacent edges have a triangle in their union on the same four vertices. Sharing two adjacent edges gives $K_{2,3}$. Call its two-vertex side the hubs and its three-vertex side the leaves. Each hub uses three different turns on the three four-cycles, so cannot be $H$. The classification already excludes $F$. For hubs $V,V$ every pair of leaves must be one $V$ and one $T$. For hubs $T,T$ every pair must be one $V$ and one special $H$. Both are impossible on three leaves. For hubs $V,T$ every pair of leaves is either $V,V$ or $T,H$, forcing all three leaves to be $V$. This $K_{2,3}$ meets no further four-cycle. A new four-cycle through a leaf must pass through a hub since two edges at the leaf lead to hubs. A new four-cycle through a hub uses two leaves. If its fourth vertex differs from the other hub, it shares exactly one edge with the four-cycle through the original hub, one of those leaves and the third leaf, already excluded.

## A second contraction

After one hub expands to a triangle the three leaves remain distinct ports. Between any two we can go via the singleton hub in two steps or via the triangle in three or four. Alternatively go from one port via the singleton hub to the third port and then via the triangle to the destination, in five or six steps. Thus every turn has contribution interval $[3,7]$. Denote this symmetric seven-vertex piece by $S$.

The copies of $K_{2,3}$ are vertex-disjoint. Each contains all edges of its hubs, and any edge joining its leaves would give a triangle in $Q$, so contraction produces no loop. If new parallel edges occur, at least one end is $S$. Go out and back on these two base edges and choose paths independently at both ends in the original graph. The sum interval hits a forbidden length, containing $8$ when $S$ is paired with $V,T,H,S$ and $16$ when paired with $F$. Thus the new graph is simple cubic. A new triangle or four-cycle must use some $S$. In the four-cycle classification $S$ contributes as an ordinary turn of $H$, already excluded. In a triangle containing $S$, if both other pieces are from $V,T$ the sum interval contains $8$. For one $H$ or $S$ paired with $V$, the lower endpoint is at most $8$ and the upper at least $8$. If the other two include an $F$, two seven-vertex pieces, or a seven-vertex piece with $T$, the interval contains $16$ (even with two copies of $F$ alongside $S$ the lower endpoint is at most $15$). Hence no new triangles or four-cycles arise. The original isolated four-cycles remain. The first stage is canonical and the second takes exactly all components of intersecting four-cycles, proving uniqueness. ∎
