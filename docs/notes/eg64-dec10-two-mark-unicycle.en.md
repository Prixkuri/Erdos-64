# Two kinds of marks on a unicyclic graph

[中文原文](eg64-dec10-two-mark-unicycle.zh.md) · [Catalogue](../library.en.md#n105) · [Lean scope](../lean.en.md) · [Computations](../../computations)

> Written and computational evidence. No complete Lean proof is claimed.

**Theorem.** Let a finite connected simple graph have exactly one simple cycle. Each leaf belongs to $F\cap D$ and each degree-two vertex to $F\cup D$. Then the graph has a simple power cycle, a simple path of length $2^j-1$ between distinct $F$ vertices ($j\ge1$), or a simple path of length $2^j-2$ between distinct $D$ vertices ($j\ge2$). We consider all simple paths between two vertices.

Suppose otherwise and take a counterexample $G$ of minimum order with unique cycle $C$. Remove marks at degree at least three and keep just one mark at each vertex of degree two. At a branch vertex with three or more children one can prune a child branch leaving degree at least three. Similarly, each cycle vertex has at most one off-cycle tree or one could prune a branch leaving degree at least three. Such pruning cannot create a new forbidden path, so in a minimum counterexample the need to prune does not arise.

## Trees off the cycle

Direct the parent-child relation away from the cycle. A descendant tree rooted at an off-cycle vertex $v$ has one of two types. For the even type $v$ has mark $F$ and degree at most two, and all descendant $F$ vertices are at even distance from $v$. For the odd type $v$ has no $F$ and has a child marked $F$, and all descendant $F$ vertices are at odd distance from $v$. Types alternate across every parent-child edge within the tree.

This is the upward induction in the proof of the [two-mark theorem for trees](eg64-dec10-two-mark-tree.en.md), equally valid for each proper branch here. Leaves are even. When a child is even its parent cannot have $F$. For a single odd child and a parent marked $D$, cut out the parent and its descendants and supply $F$ to the parent. The parent becomes a doubly marked leaf with all other $F$ marks at even distance, contradicting the tree theorem. Two children of different types yield a three-step $F$ path. With two odd children, cut out the parent and descendants and mark the parent, now of degree two, with $F$, again contradicting the tree theorem. Thus with two children both are even.

Along a deepest chain from a branch root to a leaf, every position whose depth agrees in parity with the leaf is marked $F$. For height $h$ the parity of $h$ determines the root type. In the table below all depths are measured from the **cycle vertex**. Columns $(F,D)$ list guaranteed mark depths. Types $S,T$ have no branch. At a degree-three cycle vertex the letter records the type of its unique child off the cycle, with $E$ even and $O$ odd.

| Type | Height of child tree | $F$ depths | $D$ depths |
|---|---:|---|---|
| $S$ | None | 0 | |
| $T$ | None | | 0 |
| $O$ | 1 | 2 | 1,2 |
| $O$ | 3 | 2,4 | 2,3,4 |
| $O$ | Odd $\ge5$ | 2,4,6 | |
| $E$ | 0 | 1 | 1 |
| $E$ | 2 | 1,3 | 2,3 |
| $E$ | 4 | 1,3,5 | 3,4,5 |
| $E$ | Even $\ge6$ | 1,3,5,7 | |

To check the shallow $D$ entries, measure temporarily from the child itself. Height zero gives a doubly marked leaf. At height one the root must be a $D$ vertex with a single child, since two leaf children would be $D$ vertices two steps apart. Thus the $D$ depths are $0,1$. Height two gives an $F$ root attached to this height-one branch, with $D$ depths $1,2$. A height-three root has a height-two child and thus a $D$ two and three steps from the root. It cannot have only one child, since then the root itself would be marked $D$. Its other child cannot have height two as well, since a $D$ at depth two from each child would give distance six. The other child is therefore a leaf, so $D$ depths include $1,2,3$. Height four is one $F$ root above the height-three tree. Add one to all these numbers for the table.

## Checks on seven cycle vertices

Read distinct vertices of an arc in order. If positions $i<j$ have recorded depths $a,b$ for the same kind of mark, there is a simple path of length $a+j-i+b$ between the two marks. Branches at distinct cycle sites are vertex-disjoint and the arc repeats no vertex. Exclude totals $1,3,7$ for $F$ and $2,6$ for $D$.

Also exclude the following kind of subsegment. Its length in edges is positive and even and both ends are of type $O$ or $T$. Numbering from its start, every $F$ at a non-$T$ site lies at even distance from the start. Equivalently non-$T$ sites of odd index are $E$ and those of even index are $S$ or $O$. Retain this arc, all its original branches and all their marks, deleting the remaining edges including any complementary arc between its ends. An $O$ end now has degree two and a $T$ end becomes a leaf already marked $D$. Supply $F$ at both ends to meet the degree conditions. All old $F$ marks are at even distance from the start and the two new $F$ marks are also at even distance from each other, so no odd-length $F$ path is created. Tree paths between old marks already occurred in $G$. This gives a nontrivial tree violating the tree theorem.

Using only these two exclusions start with the empty word and append one of the nine entries at a time. A word is mixed when both parities occur among distances from its start to $F$ marks at non-$T$ sites. The counts at each step are as follows.

| Vertices on arc | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---:|---:|---:|---:|---:|---:|---:|---:|
| Surviving words | 9 | 34 | 79 | 167 | 352 | 683 | 1448 |
| Mixed among these | 0 | 1 | 2 | 3 | 2 | 1 | 0 |

The [reproduction program](../../computations/verify_dec10_two_mark_unicycle.py) checks all subsegments of each word directly. If $|C|\ge7$, successive sites containing $F$ have at most two $T$ sites between them because three consecutive $T$ sites give a two-step $D$ path. Nor can the whole cycle consist of $T$. Thus successive sites containing $F$ lie together on a seven-site arc. The table gives alignment of their $F$ parities. Going all the way around forces $|C|$ to be even as well. For lengths three, five and six enumerate words of exactly that length and require each cyclic shift to pass the linear tests. This examines both arcs between distinct sites and never compares a site with itself after a complete turn. The surviving counts are $0,0,382$ respectively. No surviving six-site word is mixed. A 4-cycle is itself a power cycle.

Thus $G$ is bipartite and all $F$ vertices lie on one side $A$, with the other side denoted $B$. Here we use that all $F$ vertices of each branch really agree in parity. The finite table records a subset of the actual depths in this parity class.

## Compression

We may now add $F$ to all vertices of $A$ since every simple path between two vertices of $A$ has even length. This side cannot have a vertex of degree at least three. We could prune one off-cycle tree there (or one child branch if the vertex is off the cycle), leaving degree at least two with an $F$ mark if the degree drops to two. This would give a smaller unicyclic counterexample. All leaves are in $A$, so every vertex in $A$ has degree one or two.

Use $B$ as vertex set, suppressing the two edges through each degree-two vertex of $A$ to one edge and removing the leaves of $A$. Parallel edges would give an original 4-cycle, so the new graph is simple. It remains connected with a unique cycle of half the original even length, at least three. Each new simple path or cycle expands in the original graph by internally disjoint two-step paths replacing the edges. In particular the new graph has no power cycle. Each $b\in B$ has at most one original leaf neighbor or two $D$ leaves would be two steps apart. In the new graph put $F'=B\cap D$ and let $D'$ consist of the vertices of $B$ having an original leaf neighbor. A new leaf originally had degree two and an original leaf neighbor, so carries both new marks. A new degree-two vertex without an original leaf neighbor originally had degree two and mark $D$, and otherwise has $D'$. A forbidden $F'$ path expands to an original forbidden $D$ path of length $2(2^j-1)=2^{j+1}-2$. Expanding a forbidden $D'$ path and adding a distinct original leaf at each end gives an original forbidden $D$ path of length $2(2^j-2)+2=2^{j+1}-2$. Both expansions preserve simplicity. This gives a strictly smaller unicyclic counterexample, a contradiction.
