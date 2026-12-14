# Two depth-two trees with an arbitrary 2-factor on their leaves

[中文原文](eg64-dec10-two-trees-leaf-cycles.zh.md) · [Catalogue](../library.en.md#n106) · [Lean scope](../lean.en.md) · [Computations](../../computations)

> Written and computational evidence. No complete Lean proof is claimed.

**Theorem.** Take two vertex-disjoint trees of depth two. Each root has at least two children and each child has exactly two leaves. Add any simple 2-factor on all the leaves, that is, disjoint cycles covering the leaves. The resulting graph has a 4-, 8- or 16-cycle. There is no bound on root degrees, order or number of leaf cycles. Planarity is unnecessary and the original graph may have additional edges.

When an edge joins leaves of different colors the roots are exactly five steps apart in this construction. It is then a class of graphs for the two-center problem consisting of the two trees and the leaf 2-factor. The proof includes small explicit finite enumerations and does not assume the Erdős–Gyárfás conjecture.

## A long leaf cycle

Color leaves red or blue by their root. Two leaves sharing a parent are siblings. The tree path between two leaves of the same color has length two for siblings and four otherwise. Suppose the graph lacks all three specified cycle lengths. Orient and number a leaf cycle of length $L$. Same-colored leaves four or twelve steps apart must be siblings provided the number of steps is strictly less than $L$, or the four-step tree return gives an 8- or 16-cycle. Likewise siblings cannot be two, six or fourteen steps apart.

For $L\ge13$ with $L\ne16$ write $w_j=i+4j\bmod L$ along a step-four orbit. The orbit has at least five vertices. If $w_0,w_1$ have the same color, they are siblings. Both $w_{-3},w_{-1}$ must differ in color from $w_0$ since either would otherwise be a second sibling of $w_0$. Similarly $w_{-2}$ differs in color from $w_1$. Thus three distinct positions $w_{-3},w_{-2},w_{-1}$ have one color, forcing two siblings for the middle leaf, a contradiction. Hence $i$ and $i+4$ always differ in color. The orbit length is even, so $8\mid L$. For $L\ge24$ take four disjoint four-step arcs. The red end of each can be a sibling of at most one other red end, and likewise for blue. Two of the four arcs have no conflict. Join their red ends and their blue ends by four-step tree paths through the respective roots. With the two arcs they give a 16-cycle. For $L=16$ the leaf cycle itself suffices.

For $L=10$ same-colored leaves four steps apart must be siblings but the reverse six-step arc forbids this. A step-four orbit has length five and cannot have alternating colors. For $L=12$ each residue class modulo four contains three leaves and must have both colors, or one leaf has two siblings. The two leaves of the same color in the class must be siblings. Choose the minority position and majority color in each of the four triples, then enumerate partial sibling matchings among the other four leaves, allowing siblings outside the cycle. The [twelve-leaf check](../../computations/verify_dec10_twelve_leaf_cycle.py) gives 6,156 labeled options consistent with colors. Removing siblings two or six steps apart leaves 4,536 options, all having two vertex-disjoint four-step arcs with ends of different colors and no shared parent on either side, thus giving a 16-cycle.

This also gives an independent local conclusion. In a depth-two forest with two roots, if a cycle of leaves contains at most two leaves at each parent then length ten or at least twelve forces a 4-, 8- or 16-cycle, independently of how the other leaves are connected.

## At most one nontriangular leaf cycle remains

Each remaining nontriangular leaf cycle has length $5,6,7,9,11$. On one such cycle join $i$ and $i+4$ by an auxiliary edge. Every step-four orbit here has at least three vertices, so this is a simple 2-regular graph, each edge representing an oriented four-step arc. Its same-color edges form a matching, or a leaf has two siblings. Thus at least $\lceil L/2\rceil$ edges change color. The number of changes on each orbit is even, so there are at least four in total.

If there are two such leaf cycles, fix any four-step arc with differently colored ends in the first. It conflicts by siblings at the red or the blue end with every such arc in the second, or there is already a 16-cycle. Each of the siblings of its two ends is incident with at most two candidate arcs of the other cycle. Thus the second cycle has exactly four candidates, using both slots at each end. By symmetry the first cycle has exactly four as well. Hence every leaf participating in a candidate arc has a sibling participating in two candidate arcs in the other cycle. Applying this to the sibling in turn, the original leaf also participates in two. Each step-four orbit either has no changes of color or changes color at every edge. The former would force siblings along the entire orbit, already excluded. The latter gives $L\ge5$ candidates over the entire cycle, contradicting exactly four.

## Siblings between leaf triangles

A triangle cannot contain siblings, since the two leaves have distinct two-step paths through the third leaf and through the parent. Two triangles cannot have two pairs of siblings between them. The two sibling paths of length two together with a two-step path in each triangle would make an 8-cycle. Thus taking leaf triangles as vertices and connecting sibling pairs as edges gives a simple graph $Q$ of maximum degree three.

Take an edge $AB$ of $Q$. Set aside the corresponding leaf in each of $A,B$. Any remaining leaf of $A$ and any remaining leaf of $B$ must differ in color. Otherwise their parents are distinct by the exclusion of parallel edges. From the first parent to its leaf, one step in $A$, two sibling steps, one step in $B$, then from the last leaf to its parent gives length six. Two further steps through their common root give an 8-cycle. Thus the two remaining leaves of $A$ have the same color, and the two remaining leaves of $B$ have the opposite color.

If $A$ has at least two neighbors in $Q$, applying this to two edges shows that all three leaves of $A$ have one color. Two triangles of degree at least two cannot be adjacent in $Q$, since siblings make their colors agree while the condition just proved makes them differ. Each component of $Q$ is therefore an isolated vertex, a single edge, a two-leaf star or a three-leaf star. With $m$ triangles we have $|E(Q)|\le 3m/4$, so at least $3m-2|E(Q)|\ge3m/2$ triangle leaves have siblings on nontriangular cycles. Thus there must be a nontriangular cycle. It has length $L\le11$ and the total number of leaves is even and at most $3L\le33$.

## Reconstructing the remaining cases on the unique nontriangular cycle

Fix the colors and cyclic numbering of this cycle. Its positions partition into groups of the following kinds.

| Structure represented by a group | Positions on the cycle | Reconstruction |
|---|---:|---|
| Both siblings on this cycle | 2 | Give the two leaves the same parent |
| An isolated triangle in $Q$ | 3 | Join each position to a distinct leaf of the triangle by a sibling path |
| A single edge in $Q$ | 4 | Divide into two pairs, one attached to each triangle, and make the third leaves siblings |
| A two-leaf star in $Q$ | 5 | Attach one site to the central triangle and a pair each to the two outer triangles |
| A three-leaf star in $Q$ | 6 | Attach a pair to each outer triangle, with the three central leaves linked to the respective triangles |

Every actual graph has such a reconstruction. Two cycle positions assigned to the same leaf triangle cannot be $2,3,10,11$ steps apart in either direction, counting only steps less than $L$. The two sibling pairs and that triangle give routes of lengths five and six. The corresponding cycle arc gives an 8- or 16-cycle. In a single-edge group the pairs are each monochromatic with opposite colors, while the sibling pair connecting the triangles can have either color. In a two-leaf star group the center has the color of the singleton site and the four outer sites have the other color. In a three-leaf star group the six sites have one color and the center has the other. All these color rules follow from the constraints on edges of $Q$.

The [remaining-case check](../../computations/verify_dec10_leaf_factors.py) enumerates cycle colorings up to rotation, first inserting siblings forced by step four, then grouping unused positions by the table. At each step it uses the least unused position and enumerates all choices of the other positions and the small pairings inside the group. The program checks simple cycles directly on the reconstructed adjacency lists. For $L=5,6,7,9,11$ the numbers of representations passing the local group filters and the lower bounds on root degrees are $0,0,0,18,10$ respectively. Every representation in the last two cases has an actual 8-cycle. Distinct representations need not give nonisomorphic graphs.

The [reverse enumeration](../../computations/crosscheck_dec10_leaf_factors.py) first constructs all unordered families of groups satisfying the color rules of the table and only then orders the $L$ free positions around a cycle. For an isolated triangle specify just the number of red ends among its three outside ends. For a single edge choose also the parent color connecting its two triangles. Other groups have just two color choices. All group types may repeat arbitrarily. The numbers of families passing the root degree conditions are $4,16,26,80,200$ respectively. This implementation uses none of the step-four coloring constraints, forbidden sibling gaps or forbidden gaps between triangle ports. It tries all cycle orders, searching directly before each edge insertion for an existing simple path of three or seven steps between its ends. Every cycle order of every family was excluded upon creating a 4- or 8-cycle. This independently checks the last finite classification.

~~~powershell
python -B verify_dec10_twelve_leaf_cycle.py
python -B verify_dec10_leaf_factors.py
python -B crosscheck_dec10_leaf_factors.py
~~~

A general two-center network may have parents with more than two children, edges between parents or a different final layer. No reduction of arbitrary networks to these trees and leaf cycles is given here, so the general problem remains open.
