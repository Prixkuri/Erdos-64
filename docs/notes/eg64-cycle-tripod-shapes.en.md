# Attachment order of tripods outside a cycle and exact power lengths

[中文原文](eg64-cycle-tripod-shapes.zh.md) · [Catalogue](../library.en.md#n073) · [Lean scope](../lean.en.md) · [Computations](../../computations)

> Written and computational evidence. No complete Lean proof is claimed.

Let $C$ be a cycle in a finite simple graph. Take distinct star centers outside $C$, each with three distinct designated neighbors on $C$ as leaves. The designated leaf sets are pairwise disjoint. Centers and leaves may have other incident edges in the graph. Sort the three successive arc lengths between the leaves as $(x,y,z)$ and call this the shape of the star. Stars of the same shape may be independently rotated and reflected.

**Local theorem.** If consecutive vertices on $C$ are designated leaves of stars of one common shape, the following guarantees hold. The two other leaves of each star can occur anywhere on the cycle.

| Condition on $C$ and the chosen stars | Consecutive vertices needed | One guaranteed simple cycle length |
|---|---:|---|
| Any cycle | 12 | 4, 8, 16 or 32 |
| Any cycle with $x\ge2$ | 9 | 4, 8 or 16 |
| A longest even cycle | 5 | 4, 8 or 16 |

Each window size is minimal for its own local assumptions. The graph need not be cubic, 2-connected or Hamiltonian. On a longest even cycle of a power-cycle-free graph, every fixed tripod shape misses at least $\lceil |C|/5\rceil$ cycle vertices for $|C|\ge5$. Every five-vertex window misses at least one and every vertex lies in just five such windows.

## Seven translated paths exhaust the shapes

Write $n=x+y+z$ and use labels in $\mathbb Z/n$. The leaf set of a star of shape $(x,y,z)$ is always a translate of $T=\{0,x,x+y\}$ or its reflection. All permutations of the three gaps arise by rotation and reversal. With central vertices $0,\ldots,m-1$, retain their path and all equal-length paths translated by $T-T$. The seven possible starts are $0,\pm x,\pm y,\pm z$. All six candidate leaf sets at each central vertex lie on these paths. Identify coincidences on the actual circle. Each star added may have leaves outside the central window, with no coverage requirement on the outside vertices.

The seven starts in circular order have gaps

$$x,\quad y-x,\quad \min(x,z-y),\quad |z-x-y|,\quad \min(x,z-y),\quad y-x,\quad x.$$

If $z\ge x+y$, set $(a,b,d)=(x,y-x,z-x-y)$. The gaps are $(a,b,a,d,a,b,a)$ with $a\ge1$, $b,d\ge0$. If $z<x+y$, set $(a,b,d)=(z-y,y-x,x+y-z)$. Now $x=a+d$ and the gaps are $(a+d,b,a,d,a,b,a+d)$ with $a,b\ge0$, $d\ge1$. In both domains cap the three parameters individually at $m+1$. Each gap then either keeps its value or has both old and new values at least $m+1$. The path lengths are $m-1$. Removing the middle of an uncovered gap neither identifies path vertices nor creates a new unit edge across the gap. Overlaps, offset labels in all windows and the candidate stars at central points are preserved. On untruncated small circles with $n<m$ use the entire vertex set. The condition $x\ge2$ is also preserved by the truncation.

Start with the retained circular paths. At each step try all six stars at the first uncovered central vertex. Occupied leaves cannot be reused. Before adding a center test whether any of its three leaf pairs already admits a simple path of length $2^k-2$ for a forbidden power. If so, the new star closes a $2^k$-cycle and the choice is discarded. Given no prior forbidden cycle, any new one must pass through the new center and two distinct leaves. The program enumerates paths without repeated vertices, using shortest-path lower bounds only for pruning. If the original paths already cover a whole circle of forbidden length, discard the case directly.

Two additional tests apply to a longest even cycle. If two stars each have adjacent leaves, replace the two disjoint unit cycle edges by their respective two-step star paths, giving an even cycle of length $n+2$. If for two stars $A,B$ there are two unit cycle edges from an $A$ leaf to a $B$ leaf in the chosen direction, label the four points $a_1,b_1,a_2,b_2$ in cyclic order. Remove $a_1b_1,a_2b_2$ and connect $a_1,a_2$ through $A$ and $b_1,b_2$ through $B$. This again gives one simple even cycle of length $n+2$. Neither test removes a genuine longest even cycle case. Even keeping odd orders in the parameter enumeration for the two positional tests only enlarges the possibilities checked for actual even cycles.

At each level refine only surviving cells whose parameters reached the previous cap. Values below that cap are already determined. Each triple in the table gives parameter representatives checked, recursive states and surviving representatives, in order.

| Case | Levels $m$ with results |
|---|---|
| Arbitrary cycle, exclude through 32 | $7:(1296,74766,38)$, $10:(380,89364,4)$, $11:(9,132,4)$, $12:(9,322,0)$ |
| $x\ge2$, exclude through 16 | $7:(1206,70101,48)$, $8:(126,27868,40)$, $9:(108,39034,0)$ |
| Longest even cycle, exclude through 16 | $4:(360,3792,40)$, $5:(108,3094,0)$ |

No complete branch remains at any final level. This proves the local theorem. [Full finite verification](../../computations/verify_cycle_tripod_shapes.mjs)

## Examples with one fewer vertex

Use just the entire $n$-cycle and the stars listed below, numbering cycle vertices from zero. Each triple gives all leaves of one star. The consecutive central points covered start at zero. Compress the arcs between consecutive leaves to edges weighted by their actual lengths, enumerate all simple cycles of the small graph and sum their weights. The program recomputes the number of lengths, maximum even length and all power lengths in all three examples.

| Consecutive vertices | $n$ | Leaf sets | Distinct lengths | Maximum even length | All power lengths |
|---:|---:|---|---:|---:|---|
| 4 | 836 | $(0,115,425),(722,1,311),(413,528,2),(3,118,428)$ | 172 | 836 | None |
| 8 | 718 | $(0,178,410),(541,1,233),(310,488,2),(3,181,413),(4,182,414),(313,491,5),(546,6,238),(7,185,417)$ | 334 | 720 | 64, 128, 256, 512 |
| 11 | 666 | $(0,1,269),(3,2,400),(4,5,273),(7,6,404),(8,9,277),(407,408,10)$ | 128 | 672 | None |

The three gap triples are $(115,310,411),(178,232,308),(1,268,397)$ respectively. The original cycle in the first example really is a longest even cycle. Uncovered cycle vertices may have degree two in these examples. Minimality is for the local assumptions in the table.

## Multiple shapes with large distances between leaves

**Analytic corollary.** Given $p\ge1$, take a power of two $Q\ge32p(p+1)$, set $P_i=Q^{i+2}$ for $0\le i\le p$ and put $M=6P_p$. Suppose $M$ consecutive cycle vertices are covered by the stars above, every two leaves of the same star have distance greater than $M$ along $C$, and among all directed displacements from vertices of this segment to the other two leaves of their respective stars there are at most $p$ values. Then the graph has a simple power cycle. The shapes may differ and no maximality is needed.

In the central segment take the even positions $z_i=P_i-P_i/Q$. Choose one other leaf of the corresponding star at each position. Two positions $z_i,z_j$ with $i<j$ select the same displacement $t_0$. Set $h=z_j-z_i$. The two two-step star paths and two equally directed circular arcs of length $h$ give a cycle of length $2h+4$. The arcs are disjoint since $t_0$ is farther than $M$ from zero. Reaching length $2P_j$ requires $(P_j-h-2)/2$ increments of four. This is a nonnegative integer less than $P_j/Q$ since $P_j/Q\le P_j-h=P_j/Q+z_i<2P_j/Q$.

Partition the interior vertices of the central arc into consecutive blocks of $p+1$ vertices, dropping any remainder. At each vertex the two possible target displacements are farther than $M$ apart, so at least one is farther than $2P_p$ from $t_0$. Make such a choice throughout each block. Two points $u<v$ in the block have the same chosen displacement $t$. Replace $[u,v]$ by the two-step star path to $u+t$, the exterior arc to $v+t$ and the two-step star path back to $v$, adding exactly four. By the distance bounds this exterior arc misses both original tracks of the constructed cycle. The centers used are distinct because the central segment in use has diameter at most $P_p$ and cannot contain two leaves of the same star.

The blocks use at most $p$ different chosen displacements. Restricting to a common displacement makes the translated exterior arcs disjoint as well. Since $h\ge P_j/2$, there are at least $\lfloor(h-1)/(p+1)\rfloor$ blocks. One displacement occurs in at least $P_j/(4p(p+1))$ blocks, more than needed. Make the required number of detours. The resulting cycle remains simple and has length exactly $2P_j$. ∎
