# Four consecutive commutation points on a 2-factor of a cubic graph

[中文原文](eg64-dec10-projection.zh.md) · [Catalogue](../library.en.md#n086) · [Lean scope](../lean.en.md) · [Computations](../../computations)

> Written and computational evidence. No complete Lean proof is claimed.

Let $G$ be a finite simple cubic graph. Fix a 2-factor, orienting each cycle arbitrarily. Let $T$ send a vertex to its successor in this orientation and let $M$ be the fixed-point-free involution of the complementary perfect matching. Put
$$
 B=MTM,\qquad U=B^{-1}TB.
$$
Composition acts from right to left. Call $y$ a commutation point if $U(Ty)=T(Uy)$. We need neither minimality of $G$ nor a restriction to two factor cycles.

**Theorem.** If $x,Tx,T^2x,T^3x$ are all commutation points, $G$ has a simple cycle of length 4, 8 or 16. If we assume only that $x,Tx,T^2x$ are consecutive commutation points and $G$ avoids these three power lengths, the local subgraph they generate must contain **all three** of a triangle, a 6-cycle and a 7-cycle.

It follows that a graph avoiding 4-, 8- and 16-cycles has at least $\lceil L/4\rceil$ noncommutation points on each factor cycle of length $L$. If it also lacks any one of the lengths 3, 6 and 7, this rises to $\lceil L/3\rceil$. Assign to each cyclic window of four or three successive vertices one noncommutation point in the window. Each point serves at most as many starting positions as the window length. This covers windows wrapping around a cycle of length $L=3$ as well.

**Limit of three positions.** For every prescribed positive integer $K$ there is a finite connected simple cubic graph with an oriented 2-factor and three consecutive commutation points but no simple power cycle of length at most $K$. Thus three positions alone cannot force any uniform finite upper bound on the length of a power cycle. The completed graph may still have longer power cycles.

## Finite proof on the base graph

We exhaust vertex identifications of a finite graph. For $k=3$ or $4$, put $y_i=T^ix$, $z_i=Uy_i$, $A_i=By_i$ and $D_i=Bz_i$ for $0\le i\le k$. Write these $4(k+1)$ formal symbols $w$ and a formal matched vertex $w'=Mw$ for each one. First draw the matching edges $ww'$. The following arcs represent the action of $T$.
$$
 y_i\to y_{i+1},\ z_i\to z_{i+1}\quad (0\le i<k),\qquad
 A_i\to D_i,\ y_i'\to A_i',\ z_i'\to D_i'\quad (0\le i\le k).
$$
An $x$ as in the theorem forces these local equations in the host. Conversely, realizing these edges with actual $T,M$ gives $By_i=A_i$ and $Bz_i=D_i=T A_i$, hence $Uy_i=z_i$, giving the desired consecutive commutations. We allow coincidences in the host among the formal symbols.

Start with no imposed identifications. Each time two vertices are identified, identify their images under $M,T,T^{-1}$ wherever defined, iterating to stability. A loop, a two-element orbit of $T$ or an undirected edge belonging to both the factor and the matching makes the branch impossible in a simple cubic base. Otherwise choose any simple cycle of a forbidden length in the current state. If its image fails to be simple of the same length, some pair of vertices on it coincide in the host. Their cyclic distance must be at least three because adjacent vertices are distinct and distinct incident edges remain distinct in the host (matching, forward factor and backward factor edges). Recurse on all admissible pair identifications on this cycle. Each step reduces the number of vertices. A forbidden cycle without an admissible pair closes the branch immediately. If no forbidden cycle remains, return the state. Thus a report of no surviving state accounts for all possible images.

The [Python implementation](../../computations/verify_dec10_projection.py) constructs the graph directly from the edge table and caches labeled partitions. The [independent Node.js implementation](../../computations/crosscheck_dec10_projection.mjs) expands the seven-step word for $U$ from the root each time and adds the commutation equations. It shares neither the initial edge table, the merging procedure nor the search order, and keeps repeated states in the tree. Both implementations were run. No state survived in any row.

| Consecutive points | Forbidden lengths tested together | Python states | Node.js states |
|---|---|---:|---:|
| 4 | 4, 8, 16 | 655 | 32401 |
| 3 | 3, 4, 8, 16 | 227 | 10289 |
| 3 | 4, 6, 8, 16 | 158 | 2673 |
| 3 | 4, 7, 8, 16 | 349 | 16681 |

To reproduce the four-position conclusion run `python -B verify_dec10_projection.py 4` and `node crosscheck_dec10_projection.mjs 4`. For the other rows use `3` as the first argument and the comma-separated list of integers in the table without spaces as the second. The reduction proves coverage. The numerical work uses the two programs and has no Lean formalization.

## A finite obstruction for three positions and its completion

The following five paths give a partial factor $T$ directed from left to right.
```text
4   5   6   7   9  13
11 15  27
20 28
21  8  12
22 17   0   1   2   3
```
The matching on the twenty vertices is
$$
(0,9),(1,17),(2,7),(3,15),(4,20),(5,21),(6,22),(8,13),(11,27),(12,28).
$$
The edges form a connected simple graph. Direct evaluation gives $Uy_i=4,5,6,7$ for $y_i=0,1,2,3$, respectively. Thus the first three $y_i$ are commutation points in every completion preserving these arcs and matching edges. Up to cyclic shift and reversal, all simple cycles within a copy have the following distribution.

| Length | 3 | 5 | 6 | 7 | 9 | 10 | 11 | 12 | 13 | 14 | 15 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Count | 2 | 1 | 3 | 4 | 1 | 3 | 2 | 2 | 2 | 2 | 1 |

Run `python -B verify_dec10_projection.py` with no arguments to check all simple cycles and the three commutation equations directly from these tables, independently of the search for the example by identifications.

For a finite completion choose a finite group $Q$ with five generators whose undirected Cayley graph has girth greater than $\max(K,4)$. To construct one, take the finite set of reduced words on five free generators of length at most $h=\max(K,4)$. Right multiplication by a generator is a partial injection wherever the image remains in the set. Extend it arbitrarily to a permutation. The five permutations generate the required finite group. In fact, any nonempty reduced word of length at most $h$ acting on the empty word stays in the original set along all its prefixes and ends at a nonempty word. Hence there is no nontrivial reduced relation of these lengths.

Put one copy of the twenty-vertex graph at each $q\in Q$. For factor path $i$, add an arc from its last vertex in copy $q$ to its first vertex in copy $qg_i$, where $g_i$ is the corresponding generator. Each vertex now has exactly one incoming and one outgoing arc, with matching unchanged. This gives a finite connected simple cubic graph. Each undirected Cayley edge between copies represents exactly one new linking edge since all the generators and their inverses are distinct and none is self-inverse. If a simple cycle uses new edges, contract each copy to one vertex. The traversed linking edges form a nonempty closed trail in the Cayley graph with no repeated edge. It contains a simple cycle of length greater than $K$. All cycles staying within one copy are listed in the table. Hence the new graph has no power cycle of length at most $K$ and retains the three prescribed commutation points in each copy. ∎
