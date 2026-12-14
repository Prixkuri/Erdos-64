# Two terminals and a prescribed edge deletion at diameter four

[中文原文](eg64-dec10-native-shore-d4.zh.md) · [Catalogue](../library.en.md#n083) · [Lean scope](../lean.en.md) · [Computations](../../computations)

> Written and computational evidence. No complete Lean proof is claimed.

**Computer-assisted theorem.** Let $H$ be a finite connected simple graph on at least three vertices with two distinct prescribed roots $s,t$. All other vertices have actual degree at least three. If $F=H+st$ has diameter at most four, then $H$ itself has a simple cycle of length 4, 8 or 16. There is no bound on host order or actual maximum degree.

If a root has degree one, [delete that leaf and move the root inward](eg64-dec10-compact-shore.en.md). Every actual edge remaining is original. The new augmented graph comes from the old one by contraction or leaf deletion and diameter cannot increase. A cycle survives throughout since the degree conditions exclude trees. After finitely many steps both roots have degree at least two.

Let $k=d_H(s,t)$. If $k\ge2$, a shortest actual terminal path forms an isometric cycle with the virtual edge, hence $k\le8$. Start from this path and use finite branching to exclude completions without actual cycles of lengths 4, 8 or 16. None of the cases below bounds the host order. Maximum order in the table means only the largest state reached by the proof tree.

| $k$ | Actual degree cap | Native search nodes | Largest search order |
|---:|---:|---:|---:|
| 1 | None | 2,130,915 | 34 |
| 2 | None | 2,635,229 | 34 |
| 3 | None | 4,656,475 | 35 |
| 4 | None | 11,642,952 | 35 |
| 5 | None | 2,218,417 | 28 |
| 6 | None | 752,508 | 28 |
| 7 | None | 48,940 | 27 |
| 8 | None | 1,016 | 24 |

All eight cases closed completely, proving the theorem. This is a finite computational proof without Lean formalization. With actual maximum degree restricted to three an independent JavaScript implementation also closed all eight cases. For $k=1,\ldots,8$ it visited 10,917, 19,958, 21,198, 24,876, 17,503, 9,355, 2,003 and 258 states. With no degree cap, the independent implementation also closed all eight distances. In the same order it visited 1,549,214, 2,024,979, 3,712,286, 9,319,555, 1,845,278, 609,469, 44,118 and 981 states, **19,105,880** in total. The maximum orders were 34, 34, 35, 35, 28, 28, 27 and 24. The JavaScript checker skips some previously closed states, so its counts can differ from those of the C program.

The most time-consuming case, distance four, was also split into six runs at the fifth branching choice, assigning the 4,518 entries by traversal index modulo six in a deterministic order. These runs closed 1,462,709, 1,082,403, 1,218,833, 5,854,847, 942,401 and 1,087,589 nodes. Subtracting five duplicates of the 1,166 common initial states gives exactly 11,642,952 nodes for the full tree. This is a partitioned replay of the same native program.

**Edge deletion corollary.** If $G$ is a connected simple graph of minimum degree at least three and diameter at most four, after deletion of any prescribed edge $st$ each component has a cycle of length 4, 8 or 16. If connected, restoring the edge gives the original diameter. For a bridge, each shore retains at least three vertices, distances within a shore do not need the bridge and only its endpoint may have degree below three. Choose any other vertex of the shore as second root.

**Two-vertex cut corollary.** If $G$ above is also 2-connected and deletion of $s,t$ gives $r\ge2$ components, each component with both roots and the actual incident edges contains a 4-, 8- or 16-cycle. The chosen cycles avoid any edge $st$ and are pairwise edge-disjoint. Every component meets both roots. Adding $st$ can replace excursions outside the shore, and every private vertex retains all its actual neighbors.

## Completeness of the finite check

The current actual subgraph $J$ allows more edges and vertices in a completion. Use $J+st$ for distances, choosing pairs beyond the distance bound and testing substitutions of old segments. Use only $J$ for degrees, forbidden cycles and the lower bound on actual terminal distance. For a pair of old vertices at distance greater than four in $J+st$, consider a shortest path in any augmented host, breaking ties by minimizing edges outside $J+st$. Its length is at most four. Internal vertices are distinct known vertices or new vertices labeled in order of appearance.

1. If a subsegment between two old vertices is longer than their distance in $J+st$, the path cannot be shortest. If the subsegment uses new edges and ties the old distance, replacing it reduces the number of new edges. Should this replacement repeat a vertex, deleting the resulting closed section gives a shorter path, also a contradiction.
2. For a new segment of length $l$ between old vertices $a,b$ with no old internal vertex, a simple $a,b$ path in $J$ of positive length $4-l$, $8-l$ or $16-l$ forms a forbidden cycle with it. If $d_J(s,a)+l+d_J(b,t)<k$ or the same holds interchanging $a,b$, there is a shorter actual terminal walk. For several new segments on one path, insert actual edges successively. Before each insertion check for a simple path of length $3,7,15$ between its ends, and recheck actual terminal distance. The virtual edge participates in none of these tests. If $k=1$ the actual terminal edge is in the seed.
3. When no pair is beyond the distance bound, choose a deficient vertex and enumerate an old nonneighbor or a new vertex as a neighbor. A completion candidate is reached and the run halted only when all actual lower degree bounds and all distance requirements hold. If a maximum degree is specified, also check it on every option.

One may select any violated requirement each time. Choosing one with the fewest candidates affects only running time. If a host exists, an embedding of the current state must persist into some child. No candidates gives a contradiction. The native program reports CLOSED after closing the whole search. A representation limit, timeout or actual completion candidate gives UNDECIDED. Each row of the table uses a full root search without restricting to an individual child.

## Reproduction

The [native checker](../../computations/verify_dec10_d4.c) uses the C11 standard library and GCC bit-count builtins. Run the following in a GCC environment with ordinary development headers.

~~~sh
gcc -O3 -march=native -std=c11 verify_dec10_d4.c -o ./shore4
for k in 1 2 3 4 5 6 7 8; do ./shore4 "$k" 3600 4; done
~~~

In PowerShell the following calls the [independent JavaScript checker](../../computations/crosscheck_dec10_compact_shore_d4.mjs). An actual degree cap of zero or an unset cap means no restriction.

~~~powershell
$env:EG64_REAL_MAX_DEGREE=3
node crosscheck_dec10_compact_shore_d4.mjs 120 1 2 3 4 5 6 7 8
$env:EG64_REAL_MAX_DEGREE=0
$env:EG64_MAX_STATES=24000000
node crosscheck_dec10_compact_shore_d4.mjs 12600 1 2 3 4 5 6 7 8
~~~
