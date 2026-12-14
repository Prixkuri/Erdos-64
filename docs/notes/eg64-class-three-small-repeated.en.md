# Small quotients with repeated labels for class-three monodromy

[中文原文](eg64-class-three-small-repeated.zh.md) · [Catalogue](../library.en.md#n049) · [Lean scope](../lean.en.md) · [Computations](../../computations)

> Written and computational evidence. No complete Lean proof is claimed.

Let a simple cubic bipartite graph have matching labels $1,a,b$, monodromy $P=\langle a,b\rangle$ of nilpotency class at most three and fibers indexed by $H\backslash P$. When two labels coincide in the abelian quotient $A=P/(H[P,P])$, permute the labels and normalize one color so that $a$ has trivial image and the image of $b$ generates $A$. Write $n=|A|$, $N=\gamma_3(P)$ and let $Y$ be the three-matching quotient with vertex set $HN\backslash P$ on each side. Let $d$ be the permutation order of $c=bab^{-1}a^{-1}$ on $HN\backslash P$.

**Proposition.** If $2\le n\le14$ and $d\ge2$, the original graph has a simple cycle of power-of-two length at most 256. For $d=2$ the conclusion holds for all $n$ with length at most 16. The three matchings may yield parallel edges in $Y$.

**Quotient coordinates.** In the monodromy of $Y$, $c$ is central and generates the commutator subgroup. Put $x=HN$. Since $a$ has trivial image in $A$, $xa=xc^r$. Replacing $x$ by $xb^{-r}$ we can take $xa=x$. Similarly $xb^n=xc^h$ with $h$ modulo $d$. As $c$ is central and all point stabilizers in a transitive group are conjugate, every orbit of $c$ has length $d$. Label position $i$ of row $j$ by $xc^ib^j$, with $0\le j<n$ and $i\in\mathbb Z/d$. These exhaust the row. Since $b^jab^{-j}=c^ja$, matching $a$ joins left position $i$ in row $j$ to right position $i+j$ in that row. Comparing the $a$-matching of the same point in coordinates $j=n$ and $j=0$ gives $d\mid n$. The identity matching preserves coordinates and matching $b$ increases the row by one, adding $h$ to the column on passage from $n-1$ to $0$.

Since $N$ is central it preserves the label of every edge upstairs and acts freely and transitively on each fiber over $Y$. Freeness follows from faithfulness of the monodromy, since a central element fixing one point fixes the entire permutation domain. Thus the original graph is a regular abelian cover of $Y$. Each component of the preimage of a connected subgraph of $Y$ is still a regular abelian cover of that subgraph.

**Three equal arms.** Every quotient with $3\le d\mid n\le14$, $0\le h<d$ except $(n,d,h)=(3,3,0)$ has three internally vertex-disjoint simple paths with common ends and equal length $D$. In the computation 14 quotients use $D=4$, 116 use $D=8$ and six use $D=16$. The verifier checks each witness path edge by edge in the actual quotient and checks that the union of the vertex sets has exactly $3D-1$ vertices. Contract the lifts of each path to a matching between two fibers. If two matchings coincide somewhere, the original graph has a simple cycle of length $2D$. Otherwise apply the 4-, 8- or 16-cycle result for abelian three-label graphs, then expand each edge to $D$ steps to obtain a power-of-two cycle of length at most $16D$. See [matching contraction and abelian covers](metabelian-haar.zh.md) and [short cycles for abelian three-label graphs](involutions.zh.md).

**Two remaining subgraphs.** For $d=2$ take just the four left-right pairs of rows 0 and 1, all within-row matching edges of both rows and the two $b$-matching edges from row 0 to row 1. This eight-vertex multigraph is independent of $n,h$. For the other case take all of $Y(3,3,0)$, with 18 vertices and 27 edges. The table gives the certificates for all simple regular abelian covers of the two multigraphs.

| Base multigraph | Lattice states | Forced-parallel terminal states | Same-base-vertex pairs checked on cycles | Length bound |
|---|---:|---:|---:|---:|
| First two rows for $d=2$ | 6 | 2 | 20 | 16 |
| $Y(3,3,0)$ | 150 | 11 | 1596 | 32 |

Fix a spanning tree of the base and assign an independent integer coordinate to each nontree edge, treating parallel edges as distinct. Begin with relation lattice $L=0$. If the cover over $\mathbb Z^r/L$ already contains a pair of parallel edges, any further quotient of the cover retains the two distinct base edges. Thus this state cannot give a simple counterexample. The other states exhibit a simple cycle of length 4, 8, 16 or 32. If it self-intersects in the target cover, the difference $v$ of some pair of distinct positions over the same base vertex belongs to the target relation lattice. Pass to $L+\mathbb Zv$. The program verifies every step and distinctness of vertices on the cycle and handles every pair that could merge. Both finite state sets above are closed. See the [construction of relation-lattice certificates](abelian-quotients.en.md).

Run the following command in `computations/` to replay the 136 triples of paths and the cover certificates of the two multigraphs.

```powershell
python verify_class_three_small_repeated.py
```

**Programs and inputs**
[`verify_class_three_small_repeated.py`](../../computations/verify_class_three_small_repeated.py)
