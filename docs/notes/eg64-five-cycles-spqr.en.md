# How many pentagons allow independent path changes on one simple cycle?

[中文原文](eg64-five-cycles-spqr.zh.md) · [Catalogue](../library.en.md#n136) · [Lean scope](../lean.en.md)

> Written result. No complete Lean proof is claimed.

**Proposition.** Let $G$ be a finite simple 3-connected cubic graph containing $m$ pairwise vertex-disjoint chordless pentagons. There is a simple cycle visiting $k$ selected pentagons without repetition, using only two outgoing edges at each, with

$$
 k=\Omega\bigl(\log(2+m)\bigr)\qquad(m\ge1).
$$

Here $k$ counts only the subfamily selected below. Visits to other cycles are unrestricted. At each selected pentagon one can independently choose either arc, always obtaining a simple cycle, with length increment one or three. Consequently the simple cycle lengths contain an arithmetic progression of common difference $1$ or $3$ with at least $1+\lceil k/2\rceil$ terms.

If $G$ has girth at least five and every edge cut of size at most five with a cycle on each shore has exactly five edges and one shore equal to the vertex set of a pentagon, the bound improves to $k=\Omega(m^\alpha)$ for an absolute $\alpha>0$. Neither statement assumes vertex expansion or that the pentagons cover all vertices.

## Every two-vertex separator meets the marks

Let $H$ be a 2-connected simple graph of maximum degree at most a fixed $d$, with a set $S$ of $s\ge1$ marked vertices. Suppose deleting any two unmarked vertices leaves $H$ connected. If $k$ is the maximum number of marks on a simple cycle, then

$$
 \log(2+s)=O_d(k).
$$

Take the reduced SPQR tree without Q nodes. Keep real edges in the skeletons. Each tree edge corresponds to a pair of virtual edges with the same endpoints in two skeletons, and the two sides intersect only in these endpoints. An S skeleton is a simple cycle, a P skeleton consists of at least three parallel edges on two vertices, and an R skeleton is a 3-connected simple graph. Adjacent S nodes have been merged. The skeletons containing any original vertex form a connected subtree. A simple cycle in a skeleton lifts to a simple cycle in $H$ through all its skeleton vertices. Each virtual edge expands to a terminal path in the subgraph it represents, and distinct expansions are internally disjoint. [SPQR decomposition and real-edge convention](https://dmtcs.episciences.org/articles/15222/download)

For an original vertex $v$ let $T_v$ be the subtree of skeletons containing it and $d_i(v)$ its degree in skeleton $i$. At each common endpoint a tree edge produces one virtual edge on either side. Real edges of the original graph are counted once. Thus

$$
 \sum_{i\in T_v}(d_i(v)-2)= d_H(v)-2 .
$$

All summands are nonnegative. In particular each skeleton has maximum degree at most $d$. Each non-S skeleton contributes at least one, so there are at most $d-2$ such skeletons and their $d_i(v)$ sum to at most $3(d-2)$. If $T_v$ has more than one node, each S node is adjacent to a non-S node whose tree degree in $T_v$ is at most $d_i(v)$. Hence $|T_v|\le\max\{1,4(d-2)\}$.

Each skeleton has at most $O_d((2+k)^{p_d})$ marks, with $p_d$ depending only on $d$. For an S skeleton lift the entire cycle to obtain at most $k$, and for P there are at most two. If an R skeleton has $a$ marks, mark one incident edge at each, giving at least $a/2$ distinct marked edges. Theorem 3 of Feder–Motwani gives a skeleton cycle using at least $(a/2)^{1/(c\log d)}$ marked edges. Each marked vertex on the cycle accounts for at most two of those edges. Lifting the cycle gives the required polynomial bound. [Feder–Motwani, Theorem 3](https://eccc.weizmann.ac.il/report/2006/156/download/#page=6)

At least one of the two separator vertices of each tree edge is marked. Indeed, if the tree has more than one node then every leaf has a private vertex apart from the common pair. S and R leaves have this property, and P leaves are impossible since simplicity allows at most one real edge per pair. Take a leaf on either side of the tree edge. Deleting its separator pair separates the two private vertices. Thus the pair contains a mark. The tree degree of a skeleton equals its number of virtual edges, at most $d$ times its number of marks.

Root the tree. For every nonroot skeleton $B$ require its cycle to use the virtual edge to its parent. The root has no such requirement. Replace each used child edge by the path left after deleting the parent edge from the cycle in the child skeleton, continuing until only real edges remain. At each substitution the two parts share only the relevant endpoints, so the final root cycle is simple. Let $h(B)$ be the maximum number of tree edges used in the subtree starting at $B$, excluding its parent edge. For children $B_i$ set $w_i=1+h(B_i)$. Then

$$
 h(B)=\max_C\ \sum_{i:\, e_i\in C}w_i .
$$

Here $C$ ranges over skeleton cycles meeting the parent-edge condition and $e_i$ is the virtual edge to $B_i$. Choices at different child edges combine independently. Each substitution retains both endpoints of the virtual edge on the resulting root cycle. Every used tree edge has a marked endpoint, and each marked vertex occurs in only $O_d(1)$ skeletons by the earlier bound. Thus $h(\mathrm{root})=O_d(k)$.

Among any $t\ge1$ prescribed child edges some cycle satisfying the parent-edge condition uses at least $c_dt^{\alpha_d}$, with $c_d,\alpha_d>0$ depending only on $d$. An S skeleton can use all of them. A P skeleton has at most $d$ child edges and can use a specified one. For an R skeleton apply the Feder–Motwani theorem above. If its cycle misses the required parent edge, subdivide that edge and take a two-fan from the new vertex to the cycle. The subdivided graph stays 2-connected, so the two paths share only the start, have distinct endpoints on the cycle and avoid the cycle internally. Join them using the arc containing more of the prescribed edges and suppress the subdivision vertex. The resulting cycle contains the parent edge and retains at least half the prescribed edges on the original cycle.

Write $h=h(B)$. When $h\ge1$ the number of children is therefore at most a polynomial bound $P_d(h)$ depending only on the degree bound. In particular at most a constant $b_d$ child edges have $w_i>h/2$, since no allowed cycle can use two of them and the preceding argument applies to this set of edges too. Each child has $w_i\le h$, since one can require its edge.

Let $N(B)$ count the nodes of the subtree rooted at $B$. Choose $A\ge b_d+2$ sufficiently large that $P_d(h)\le A^{h/2}$ for all integers $h\ge1$. We prove $N(B)\le A^{h(B)+1}$ by induction. If $h=0$ there are no children. Otherwise at most $b_d$ heavy subtrees contribute at most $A^h$ each, and the others at most $A^{h/2}$ each. Hence

$$
 N(B)\le 1+b_dA^h+P_d(h)A^{h/2}\le A^{h+1}.
$$

At the root $h=O_d(k)$, so there are at most $\exp(O_d(k))$ skeletons. Multiplying by the polynomial bound for the number of marks per skeleton gives $s\le\exp(O_d(k))$. ∎

The logarithmic order cannot be improved for this abstract lemma. Start with an edge $J_0$ with left and right terminals. Place two disjoint copies of $J_j$ between new terminals, joining the new left terminal to both left ends and the new right terminal to both right ends, to get $J_{j+1}$. For $j\ge1$ the graph $J_j$ is simple and 2-connected with maximum degree at most three. Any simple terminal path uses only one copy at the next level down and has length exactly $2j+1$. A cycle using a new terminal must use one lower-level path in each copy and has length $4j+2$. Other cycles lie in one copy. There are $4\cdot 2^j-2$ vertices. Mark all vertices for the logarithmic example. This upper example applies only to the abstract lemma.

## Contraction and expansion

Greedily select $\Omega(m)$ pentagons at pairwise distance at least five. At each step at most $5(1+3(2^4-1))$ vertices lie within distance four of the chosen pentagon, bounding the number of disjoint pentagons excluded at that step. Contract each selected pentagon to a marked vertex, remove loops and merge parallel edges. This gives a simple graph $H$ of maximum degree at most five. Fix one original representative for every retained edge. If $m$ is bounded by an absolute constant, simply take a cycle using two ports of one specified pentagon $C$, by joining two distinct vertices of $C$ through a component of $G-C$.

For any selected pentagon $C$, the graph $G-C$ is connected. Otherwise each component must attach to at least three distinct vertices of $C$ by 3-connectivity of $G$, whereas $C$ has only five outgoing edges. Thus deleting a marked vertex leaves the quotient connected. After deleting one or two ordinary vertices the quotient is also a contraction of the corresponding connected original graph. When $H$ has at least three vertices it is 2-connected and the marked-vertex lemma applies. There are $s=\Omega(m)$ marks, giving $\Omega(\log(2+m))$ visits on one cycle.

On the quotient cycle the entry and exit edges of each pentagon land at different vertices since it is chordless and cubicity gives each vertex exactly one outgoing edge. The quotient cycle visits the gadget only once. Either arc is available without meeting any expansion elsewhere. If the quotient cycle has length $q$ and $a$ turns use adjacent endpoints while $b$ use endpoints at distance two, the lengths of this family of expansions are **exactly**

$$
 q+a+2b+3i+j,\qquad 0\le i\le a,\quad 0\le j\le b .
$$

Every pair $i,j$ is attainable independently. Taking the more frequent kind of turn proves the progression assertion. If $b\ge2$, all integers from $q+a+2b$ through $q+4a+3b$ occur, so the next power of two can be hit exactly if it lies in this interval. Only growth of $a+b$ has been proved here. There is no general guarantee of $b\ge2$ or of the interval's position.

The argument also applies to disjoint chordless odd cycles of bounded length in a 3-connected cubic graph when deletion of each cycle leaves the graph connected. The contraction still has bounded maximum degree and each visited cycle offers a positive odd increment. Group by the finitely many possible increments. For pentagons connectivity after deletion is automatic.

## Strengthening with small cyclic edge cuts

Assume the additional hypotheses of the second assertion. The five neighbors outside a pentagon are distinct, since a common neighbor together with a pentagon arc of at most two steps would make a triangle or 4-cycle. Thus after deleting loops the quotient already has no parallel edges. We claim that $H$ is 3-connected. It is 2-connected, and any disconnecting pair contains at least one mark. Each remaining component touches both deleted vertices or one of them alone would be a cut vertex. The preimages of the components are connected in the original graph and their boundary sizes sum to at most the degree sum of the deleted pair.

If the pair consists of a mark and an ordinary vertex $y$, its total degree is at most eight. Some preimage $D$ has boundary at most four. Its complement contains the deleted pentagon and is connected, since another remaining component meets both the deleted pentagon and $y$, as do all other remaining components. A cycle in $D$ would violate the cyclic cut hypothesis. Thus $D$ is a tree with $|D|=|\partial D|-2\le2$. A single vertex can have at most one edge to the pentagon and one to $y$, too few for degree three. In a two-vertex tree both ends must meet $y$ to have degree three, creating a triangle.

If the pair consists of two marks, the boundary sum is at most ten, and some preimage $D$ has boundary at most five. Its complement is connected since at least one other remaining component connects the two deleted pentagons and every other component meets both. If $D$ is a tree it has at most three vertices. Otherwise the cut condition forces $D$ itself to be a pentagon since its complement contains two pentagons. In either case any two vertices of $D$ are at distance at most two inside it. As it meets both deleted pentagons this gives an original path of length at most four between them, contradicting their chosen separation. Hence $H$ is 3-connected. Mark one edge at each marked vertex and apply Feder–Motwani, Theorem 3, to obtain $k=\Omega(m^\alpha)$. ∎

When a nontrivial cyclic 5-edge cut does occur, Máčajová–Rajník proved that each nonpentagonal shore can be completed with three extra vertices to a smaller cyclically 5-edge-connected cubic graph under the cyclic 5-edge-connectivity hypothesis. If a new path is used by the target cycle, lifting still requires the actual terminal path spectrum of the other shore. [Máčajová–Rajník theorem](https://doi.org/10.1016/j.disc.2022.113036)
