# A balanced cycle through many marked vertices using a negative cycle

[中文原文](eg64-balanced-cycle-marked-vertices.zh.md) · [Catalogue](../library.en.md#n038) · [Lean scope](../lean.en.md)

> Written result. No complete Lean proof is claimed.

Give the edges of a 3-connected simple graph $F$ binary weights. A cycle of weight sum one is negative and one of sum zero is balanced. Let the maximum degree be at most $\Delta$, mark $m$ distinct vertices and fix a negative cycle $D$ of length $t$. Choose a positive integer $q$ with $t+\Delta tq\le m/2$. For sufficiently large $m$, at least one of the following holds.

* There is a cut of at most $(t+2)\Delta$ edges with at least $q$ marks on each side.
* There is a balanced simple cycle through $\Omega_\Delta(m^{\beta_\Delta})$ marks, where $\beta_\Delta>0$ is the exponent in the prescribed-edge cycle theorem for bounded-degree 3-connected graphs.

Remove all vertices of $D$. Decompose the remainder at its components, cut vertices and two-cuts into the usual blocks and triconnected skeletons, adding an empty common root to the component trees. One can use the block-cut tree with each 2-connected block node replaced by its SPQR tree, attaching each cut-vertex node to a skeleton containing it in the block. Adjacent bags intersect in at most two vertices and the bags containing a given vertex form a connected subtree. Assign each remaining mark to one bag containing it. Take a weighted centroid bag $B$ of the resulting tree, so each adjacent branch carries weight at most $(m-|V(D)\cap S|)/2$, where $S$ is the marked set.

Let $U_i$ consist of the vertices exclusive to the $i$th branch, excluding those of $B$. In $F-V(D)$ its exterior neighbors lie in the corresponding interface of at most two vertices. Each nonempty $U_i$ has an edge to $D$, since otherwise the interface separates it from $D$ in $F$. Thus at most $\Delta t$ of these sets are nonempty. All marks of $U_i$ were assigned within its branch, so there are at most $m/2$. If there are at least $q$, the cut isolating it has at most $(2+t)\Delta$ actual edges and the opposite side also has at least $q$ marks. Otherwise $B$ itself contains at least $m-t-\Delta tq\ge m/2$ actual marks.

For sufficiently large $m$ the bag must be a cycle or a 3-connected skeleton. We state the claim in this range. Although every theta has a balanced cycle, retaining marks requires the marked-vertex argument. For a cycle skeleton use the whole cycle. For a 3-connected skeleton designate one incident edge per marked vertex, obtaining at least $m/4$ distinct prescribed edges. The skeleton's maximum degree is at most $\Delta$ since virtual edges also use distinct original incident edges. By Theorem 3 of Feder and Motwani some cycle uses $\Omega_\Delta(m^{\beta_\Delta})$ designated edges. Each comes from a marked endpoint and each marked vertex designates just one. Expand every virtual edge to an actual terminal path in its branch, obtaining a simple cycle $C$ through those marks in $F-V(D)$. [Feder–Motwani, Theorem 3](https://eccc.weizmann.ac.il/report/2006/156/download/#page=6)

If $C$ is balanced we are done. Otherwise 2-connectivity gives two vertex-disjoint paths from $C$ to $D$. Trim them so their interiors miss both cycles and their four endpoints are distinct. Keep the arc of $C$ with more marks, take the two links and choose between the two arcs of $D$. Since $D$ is negative, the two closures have opposite weight parity. The balanced choice is a simple cycle retaining at least half the marks of $C$.
