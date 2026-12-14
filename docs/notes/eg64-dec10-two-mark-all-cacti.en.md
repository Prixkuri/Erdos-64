# Two kinds of marks on arbitrary cacti

[中文原文](eg64-dec10-two-mark-all-cacti.zh.md) · [Catalogue](../library.en.md#n100) · [Lean scope](../lean.en.md) · [Computations](../../computations)

> Written and computational evidence. No complete Lean proof is claimed.

**Theorem.** Let $G$ be a finite connected simple cactus on at least two vertices. Each leaf belongs to $F\cap D$ and each degree-two vertex belongs to $F\cup D$. At least one of the following holds.

1. $G$ has a simple cycle of length $2^j$ for $j\ge2$.
2. Two distinct $F$ vertices are joined by a simple path of length $2^j-1$ for $j\ge1$.
3. Two distinct $D$ vertices are joined by a simple path of length $2^j-2$ for $j\ge2$.

The number of cycles, depth of the block-cut tree and maximum degree are all unrestricted. Path lengths count edges and we consider all simple paths, including those that are not shortest. The proof below uses fixed finite tables.

Suppose otherwise. Among counterexamples first minimize the number of cycles and then the number of vertices. By the [tree theorem](eg64-dec10-two-mark-tree.en.md) we can take a cycle as the root block. Retain just one mark on each degree-two vertex and no marks on vertices of degree at least three. Recur up the block-cut tree toward the root. At a vertex on a cycle, besides the two parent cycle edges there is at most one child bridge or one child cycle. Otherwise one can prune a branch leaving degree at least three. A vertex entered by a parent bridge has at most two child edges or a child cycle rooted there. This is the pruning used in the [induction for cycles with a parent port](eg64-dec10-two-mark-cactus.en.md).

## Paths supplied by branches

A marked depth in a branch is the length of a simple path from its root to a mark in the branch. Depth zero is supplied only by the corresponding mark on the root. A pair of sets in the table gives lower bounds on the sets of actual depths. Each number separately has a witnessing path. Unlisted depths are unrestricted.

Ordinary branches retain the even and odd types and the corresponding nine cycle sites of the [unicyclic proof](eg64-dec10-two-mark-unicycle.en.md). An ordinary type guarantees that **all** simple paths from an $F$ vertex to the root have the same parity. The [proof for a cycle with a parent port](eg64-dec10-two-mark-cactus.en.md) gives the induction for ordinary children and the transmission of an even cycle without exceptional children to its parent. Specifically, a cycle with a parent port and ordinary sites can only be even apart from lengths three and five. In the even case all its $F$ marks lie at odd path lengths from the root, and depths $1,3,5$ occur. A cycle sharing a root with its parent cycle can also use the ordinary $E$ entry there. The special 6-cycle table supplies the additional required depths. All operations cutting off a branch and supplying $F$ at even distances use minimality of the whole graph and allow the cut-out graph to contain cycles. When all children are ordinary but the cycle has length three or five, use the exceptional cycle types below.

The table has eleven rows. The seven marked in column $R$ are for an exceptional cycle with a parent port, and the ten marked in column $B$ for an exceptional branch entered by a parent bridge. Ranges include both ends.

| $F$ depths | $D$ depths | $R$ | $B$ |
|---|---|:---:|:---:|
| $1,2$ | $1,2$ | ✓ | ✓ |
| $2,3,4$ | $2,3,4$ | ✓ | ✓ |
| $2,3,5$ | $1,2,3,4,5$ | ✓ | |
| $3,4,5$ | $1,2,3,4,5$ | ✓ | ✓ |
| $1,2,4,5,6$ | $3,4,5,6$ | ✓ | ✓ |
| $3,\ldots,8$ | $1,2$ | ✓ | ✓ |
| $5,\ldots,11$ | $1,2,3,4,5$ | ✓ | ✓ |
| $2,3$ | $1,2,3$ | | ✓ |
| $3,4,5$ | $0,3,4,5$ | | ✓ |
| $0,4,5,6$ | $1,4,5,6$ | | ✓ |
| $0,4,5,6$ | $2,3,4,5,6$ | | ✓ |

Every one of the seven $R$ rows contains a $B$ row. Triangles and 5-cycles with a parent port and only ordinary sites have ten and two legal words respectively. Computing depths along both arcs gives an $R$ row in every word.

In a tree of bridges, when a child is exceptional increase both its columns of depths by one. For a single child add depth zero for $F$ or $D$ at the root. With two children increase the other child's depths by one as well, then take the union columnwise. Witnessing paths through distinct children have no common vertex except the parent, so we may test sums for paths between marks. With one child we may test lengths to the parent mark. The check shows that each combination either gives a forbidden path, contains a $B$ row, or contains **all** the root depths of one of [five actual small trees](eg64-dec10-two-mark-end-cycles.en.md). The pairs of columns for these five trees are $(\{0\},\{0\})$, $(\{1\},\{0,1\})$, $(\{0,2\},\{1,2\})$, $(\{1,3\},\{1,2,3\})$ and $(\{0,2,4\},\{2,3,4\})$.

In the last case replace the entire branch containing cycles by that tree, attaching its root in the old position. The internal vertices of the small tree meet the degree conditions and the root needs just one or more original external edges. If the root needs a particular mark, the corresponding column of the tree contains zero, so the old root already had that mark. The replacement also works when a cycle shares a cut vertex with its parent cycle. Use the same cut vertex as the new tree root, with at least two outside edges. The new tree itself has no forbidden path. If a forbidden path uses just one section of the tree, replace that section by a path of the same length from the old branch root to an endpoint of the same mark. The tree and the exterior meet only at their root, so the restored path remains simple. A simple path with both ends in the new tree cannot leave it and return to the root. The new tree adds no cycles while the old branch had at least one, contradicting the choice of counterexample.

## A cycle with exceptional branches

Keep the original nine ordinary site types on the current cycle. For an exceptional branch attached through a bridge, increase every depth of a $B$ row by one. For a child cycle with a shared root use an $R$ row without a shift. Keep only the fourteen records minimal under simultaneous inclusion in the two columns, calling these sites $M$. This relaxation misses no actual configuration and imposes no parity alignment on $M$ sites. On a nonroot cycle also have a site $X$ with no record, the root leading to the parent block. Branches at distinct sites attach at their respective roots on the cycle and are disjoint.

For two distinct sites, a chosen cycle arc of length $s$ and depths $i,j$ of marks of the same kind give a simple path of length $i+s+j$ in the original graph. The finite check forbids $1,3,7,15,31,63$ for $F$ and $2,6,14,30,62$ for $D$. Also use the even-length cut from the unicyclic proof. Cut only a segment with no $M$, ends of type $O$ or $T$, and all $F$ marks at even distance along the segment and branches from its start. Supply $F$ at both ends. If $X$ occurs, require its index to be even and supply $F$ there too for its degree-two condition. This retains the branches and breaks at least one cycle, so minimality rules it out. The test never presumes that the $F$ marks of an exceptional branch are on one side.

First leave out $X$. Start at an $M$ and extend alternately to the right and left, allowing all twenty-three sites at each step. The surviving linear word counts for lengths two through sixteen are

$$
10,11,9,11,7,6,5,4,4,4,3,3,3,3,0.
$$

For the surviving words of lengths three through fifteen check all rotations. No legal cycle word remains at any length. Thus the root cycle cannot contain $M$. Separately, extending in just one direction from $M$ with only ordinary sites gives $10,10,6,3,3,2,2,0$ words after one through eight additional sites.

A nonroot cycle containing both $M,X$ has order at most 23. Indeed if its order is at least sixteen, the window from seven places left to eight places right of any $M$ consists of sixteen distinct cycle vertices. It must contain $X$ by the first count. Hence every $M$ together with $X$ lies on an arc of at most sixteen vertices. Within that arc take the smallest subsegment containing all special sites, with special sites at both ends. At least one end is an $M$. At cycle length at least twenty-four there are at least eight consecutive ordinary sites going outward from that end, contrary to the second count.

Finally check cycles of lengths three through twenty-three with parent ports directly, skipping power lengths. Fix an $M$ at position zero. By reflection put $X$ at forward distance $1\le d\le\min(8,\lfloor |C|/2\rfloor)$. Assign the other sites in turn, checking both arcs between two distinct sites. Adding to the record at site $i$ each of the two arc lengths from $i$ to $X$ gives two batches of actual depths from the new root. The root depths of every legal cycle word contain either an $R$ row or the entire root spectrum of one of the five small replacement trees. No other output occurs. Thus the seven and ten rows apply to block-cut trees of arbitrary depth.

The [fixed-table verifier](../../computations/verify_dec10_two_mark_all_cacti.py) checks every containment assertion directly. In the finite enumeration with $X$, once a partial word contains a target row it is unnecessary to visit the remaining sites since adding depths preserves containment. Tests for forbidden paths between sites use the two arcs only for distinct sites. They never compare a site's record with itself after a full turn. Run `python -B verify_dec10_two_mark_all_cacti.py` with no external dependencies. A separate [independent check importing none of the other programs](../../computations/audit_dec10_recursive_cactus.py) verifies the same fixed tables.

## Compression to a smaller cactus

The root cycle contains no $M$. If there were an exceptional branch anywhere, propagation toward the parent would either allow replacement by a small tree or continue giving exceptional branches up to an $M$ on the root cycle. Thus all branches are ordinary. The nine-entry table without a parent port gives an even root cycle. Every ordinary child cycle is even too and all $F$ vertices lie in one bipartition class $A$ of the whole graph.

Supply $F$ to every vertex of $A$. If $v\in A$ has degree at least three, delete a bridge or cycle branch attached to it while retaining degree at least two. When a bridge branch exists remove its connecting edge and that branch. Otherwise each branch occupies two cycle edges and the original degree is at least four. The remaining graph is a nontrivial cactus meeting the degree and forbidden-path conditions, contrary to minimality. Thus $A$ has only leaves and degree-two vertices, and contains all leaves.

Delete the leaves of $A$ and suppress the two-step path through each remaining vertex of $A$ to one edge. Parallel edges would give a 4-cycle in the original graph, so the new graph is simple. Each original cycle still corresponds to a new cycle of length at least three, now halved. Two-step expansion of simple cycles preserves their common vertices, so the new graph is still a cactus and has no power cycle. On the other side make the old $D$ vertices the new $F$ vertices and the neighbors of old leaves the new $D$ vertices. Each vertex has at most one old leaf neighbor because old $D$ leaves cannot be two steps apart. A new leaf originally had degree two with one leaf neighbor. A new degree-two vertex originally had degree two or had a leaf neighbor. Thus the new marks satisfy the required degree conditions. A forbidden new $F$ path expands to an old forbidden $D$ path of length $2(2^j-1)=2^{j+1}-2$. Expand a forbidden new $D$ path and append a distinct old leaf at each end to get an old forbidden $D$ path of length $2(2^j-2)+2=2^{j+1}-2$. Thus the new graph is also a counterexample, with the same number of cycles and smaller order, a contradiction.
