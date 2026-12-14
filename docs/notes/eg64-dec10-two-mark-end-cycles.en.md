# One central cycle and arbitrarily many terminal cycles

[中文原文](eg64-dec10-two-mark-end-cycles.zh.md) · [Catalogue](../library.en.md#n102) · [Lean scope](../lean.en.md) · [Computations](../../computations)

> Written and computational evidence. No complete Lean proof is claimed.

**Theorem.** Let a finite connected simple cactus on at least two vertices meet the two-mark degree conditions. Every leaf has both $F,D$ and each degree-two vertex has at least one of them. Suppose a cycle $C$ can be chosen so that each root-to-leaf path from $C$ in the block-cut tree passes through at most one other cycle. Then the graph has a power cycle, a simple path of length $2^j-1$ between distinct $F$ vertices ($j\ge1$), or a simple path of length $2^j-2$ between distinct $D$ vertices ($j\ge2$).

This covers all cacti with just one, two or three cycles. For three cycles, if one is between the other two in the block-cut tree choose it, and if none is between the other two choose any one. Cycles can share a cut vertex or be joined by arbitrary trees of bridges.

For a counterexample first minimize the number of cycles and then the order. The class is closed under taking connected subgraphs. If the central cycle survives intact it can be retained as center. If it is cut open, the remaining intact cycles are all in the original terminal positions with none between two others. Allow acyclic graphs when needed, excluded by the [tree theorem](eg64-dec10-two-mark-tree.en.md). Pruning while retaining the degree conditions and normalizing marks within a branch are as in the [induction for a cycle with a parent port](eg64-dec10-two-mark-cactus.en.md).

## Two types of depth information from a terminal cycle

Each terminal cycle has a single root $r$ toward $C$. Its other sites carry at most ordinary trees. An even terminal cycle acts as an ordinary branch of odd type by the induction with a parent port. If it shares its root with the central cycle, count this site as an ordinary $E$ on the central cycle. For an odd terminal cycle the parent-port check has already restricted its length to three or five.

In the odd case record separately the sets of depths to $F,D$ attainable by simple paths in the branch from $r$. List only guaranteed values at most seven, ignoring other actual depths. A triangle contains at least one of the first three rows below and a 5-cycle contains at least the last. Both columns of a row must hold simultaneously.

| $F$ depths | $D$ depths |
|---|---|
| $1,2$ | $1,2$ |
| $2,3,4$ | $2,3,4$ |
| $3,4,5,6,7$ | $1,2$ |
| $2,3,5$ | $1,2,3,4,5$ |

Indeed triangles and 5-cycles have ten and two legal site words respectively. From $r$ to site $i$ of a terminal cycle $C'$ one may follow an arc of length $i$ or $|C'|-i$. Add each arc length to each recorded mark depth at that site. Minimizing the resulting pairs of columns under simultaneous inclusion gives the table. Each depth is individually realized by an actual simple path. When two depths from different branches are combined the witnessing paths are disjoint.

## Propagation through the bridge tree

When the far side of a bridge contains an odd terminal cycle, recurse along the bridge tree toward $C$. An intermediate vertex has at most two children. With one child the root is marked either $F$ or $D$, and with two it is unmarked. Increase the child depths by one and retain just those through seven. Exclude a combination if between the parent and a child or between the two children it gives an $F$ path of length $1,3,7$ or a $D$ path of length $2,6$. For an ordinary child use the seven root types in the unicyclic induction for its $F,D$ depths. The two deep types require only $F$ depths $0,2,4,6$ or $1,3,5$.

Five depth patterns permit immediate elimination. They are **all** the root depths of small trees attached through a single parent bridge.

| $F$ depths | $D$ depths |
|---|---|
| $0$ | $0$ |
| $1$ | $0,1$ |
| $0,2$ | $1,2$ |
| $1,3$ | $1,2,3$ |
| $0,2,4$ | $2,3,4$ |

Take a doubly marked leaf for the height-zero tree. Add a $D$ root above it for height one, then an $F$ root above that for height two. For height three take an unmarked root with the height-zero and height-two trees as children. For height four add an $F$ root above it. Directly, each small tree meets the degree conditions after attaching the parent bridge and has no internal forbidden path. If both depth columns of a branch containing an odd terminal cycle include a row of the table, replace the whole branch by the corresponding tree. For a forbidden path leaving the new tree through the parent bridge, replace its section in the tree by a path from the old root to a mark of the same type at the same length. The remainder lies wholly outside the branch, so the path stays simple. A simple path between two vertices of the new tree cannot leave and return, and no outside simple cycle uses the bridge. The replacement thus gives a counterexample with fewer cycles.

Starting from the first table, enumerate the one- and two-child combinations above, allowing the other child to be ordinary or to contain an odd terminal cycle as well. At each round remove entries replaceable by small trees and keep only minimal entries under simultaneous inclusion. This gives a stable six-row table.

| $F$ depths | $D$ depths |
|---|---|
| $1,2$ | $1,2$ |
| $2,3$ | $1,2,3$ |
| $2,3,4$ | $2,3,4$ |
| $3,4,5$ | $0,3,4,5$ |
| $0,4,5,6$ | $1,4,5,6$ |
| $3,4,5,6,7$ | $1,2$ |

The operations are monotone under inclusion. Keeping a smaller pair of sets can only relax the tests. Thus by induction on the bridge tree every surviving branch containing an odd cycle realizes at least one row.

## Checking the central cycle

Keep the nine ordinary site types on $C$. When a parent bridge comes from one of the six rows above, increase its root depths by one to obtain six extra site records measured on $C$. Values above seven may be ignored. For an odd terminal cycle sharing its root directly with $C$, use the first four-row table without adding one. Call these additional sites $M$. Make no assumption of common parity for all $F$ marks at such a site.

For every arc of distinct cycle vertices, add its length to the two $F$ depths at distinct ends and exclude totals $1,3,7,15$. For $D$ exclude $2,6,14$. Even with the local depths truncated at seven, an entire path can reach length fifteen. Use the even-length segment exclusion of the [unicyclic proof](eg64-dec10-two-mark-unicycle.en.md) only for a segment containing no $M$. The resulting graph may still contain terminal cycles but the central cycle has been cut open and the cycle count falls, so minimality suffices.

Fix an $M$ in the middle. Starting from it add sites alternately on the right and left, allowing all ordinary sites and all $M$ at every step. After checking each subsegment, the surviving numbers of words of lengths two through sixteen are

$$
12,10,8,10,7,5,4,3,3,3,3,3,3,3,0.
$$

Thus a cycle containing this site has fewer than sixteen vertices. Test all cyclic shifts of the remaining words of lengths three through fifteen to include both arcs between distinct sites. No cycle word survives at any length. The [full standard-library computation](../../computations/verify_dec10_two_mark_end_cycles.py) recomputes the first table from the terminal cycle words, iterates the bridge recursion to stability and recomputes every central cycle word count.

The central cycle therefore has no $M$ site and each branch is treated as ordinary. Any odd terminal cycle would have a branch toward the center that is either replaceable by a small tree or must supply an $M$, both excluded. The original check of the nine ordinary sites now gives even length for all cycles and a single bipartition class for all $F$ vertices. Removing leaves from this class and suppressing its remaining degree-two vertices gives the same arrangement of central and terminal cycles. Indeed every cut vertex attached to a bridge or shared by cycles has degree at least three and belongs to the other, retained side. Each cycle is only halved in length and the bridge chains still connect the corresponding blocks. The new cycles have at least three vertices, and the absence of original 4-cycles rules out parallel edges. Transferring marks as in the [cactus compression proof](eg64-dec10-two-mark-cactus.en.md) yields a strictly smaller counterexample, a contradiction.

Thus with the six-row table of this note alone the cacti still to consider have at least four cycles and, for any chosen root cycle, some path in the block-cut tree passes through at least two more cycles successively. The [theorem for all cacti](eg64-dec10-two-mark-all-cacti.en.md) counts cycle roots and parent bridges separately and extends the finite tables to complete induction at arbitrary depth.
