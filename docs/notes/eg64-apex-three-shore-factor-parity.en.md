# Degrees of the other two cut vertices when all three components meet every root

[中文原文](eg64-apex-three-shore-factor-parity.zh.md) · [Catalogue](../library.en.md#n036) · [Lean scope](../lean.en.md)

> Written result. No complete Lean proof is claimed.

Suppose $G$ is a minimum-order Erdős–Gyárfás counterexample without two vertex-disjoint odd cycles. Deleting three vertices leaves exactly three components $C_1,C_2,C_3$, each adjacent to all three cut vertices. Earlier results give a unique vertex $z$ meeting all odd cycles. It belongs to the cut and has neighbors of both colors in every nonsingleton component, so has degree at least five. At least one of the three roots is cubic. Call it $x$ and the remaining root $y$. One edge from $x$ to each component exhausts its degree, so in particular $xy,xz$ are absent. [Branches at the three roots and odd cycles](eg64-separator-degrees-and-three-shores.zh.md) · [Uniqueness of the transversal](../chapters/separators.en.md#sec-6-9)

**Conclusion.** We have $d_G(y)\le4$. In any bipartition of $H=G-z$, if $x,y$ have the same color they are both cubic. If they have opposite colors each of the three components has equal color classes. In the latter case, if $y$ has degree four it either has one neighbor per component and is adjacent to $z$, or is nonadjacent to $z$ with counts $2,1,1$ in the three components.

We use [parity of 2-factors after deletion in §6.9](../chapters/separators.en.md#sec-6-9). The two sides of $H$ have equal size. Choose either side for edge selection and prescribe three original incident edges at each of its vertices. After deleting $z$ the remaining candidates always have an odd number of spanning 2-factors. Denote an individual factor by $F$.

## Roots of the same color

Write $U$ for the side containing $x,y$ and $W$ for the other side. Put $d_i=|W\cap C_i|-|U\cap C_i|$. Counting the degrees of $F$ in both colors in $C_i$ gives $2d_i$ edges of $F$ from $x,y$ into $C_i$. Thus $d_i\ge0$ and $\sum_i d_i=2$. A value $d_i=2$ would require all four root edges there but $x$ has only one neighbor there. Reorder so $(d_1,d_2,d_3)=(1,1,0)$. Since $x$ has only one original edge to each component, every $F$ uses one edge each from each of $x,y$ to each of $C_1,C_2$.

If $y$ had three original edges missing $C_1$, prescribing those three would eliminate every required factor. Thus at most two edges of $y$ miss $C_1$, and at least one goes to each of $C_2,C_3$. Interchange $C_1,C_2$ to conclude that $y$ has exactly one neighbor in each component and no edge to $z$.

All neighbors of the two roots in $C_1,C_2$ have original degree three. Every edge from a root to these two components occurs in every $F$, so no choice of three candidate edges at its $W$ end can omit it. With candidates restricted to three on either side, $C_3$ has an odd number of internal spanning 2-factors. Indeed the global choices factor as the choices in $C_1,C_2$ with their two fixed root edges and the independent internal choice in $C_3$. Their product is odd. In particular the neighbors of the two roots in $C_3$ differ and neither is adjacent to $z$. Otherwise at a single vertex in this shore we could prescribe two outgoing edges and any third edge, leaving fewer than two inside.

## Roots of opposite colors

Take $y\in U,x\in W$ and write $d_i=|U\cap C_i|-|W\cap C_i|$. For every $F$, $2d_i$ equals the number of edges of $F$ from $x$ to $C_i$ minus the corresponding count from $y$. At most one can come from $x$, so $d_i\le0$. Equal global class sizes give $\sum_i d_i=0$, hence every $d_i=0$. Thus $x,y$ use equal counts in each component. Each root has two factor edges, one to each of the same two components. If $y$ had three neighbors in one component, prescribing those three eliminates all factors. If $yz$ exists, prescribing two edges to one component and $yz$ does the same. It remains to exclude two neighbors each in two components.

Take $U$ as the selection side and fix the triples at all its vertices except $y$. For distinct edges $b,c$ of $y$ in $H$, let $q_{bc}\in\mathbb F_2$ be the parity of the number of spanning 2-factors using exactly those two edges at $y$ and respecting all other candidate restrictions. For each triple $b,c,d$ at $y$,

$$
q_{bc}+q_{bd}+q_{cd}=1.
$$

Two edges to the same component have $q_{bc}=0$. Suppose $b_1,b_2$ go to $C_1$ and $c_1,c_2$ to $C_2$. Applying the triple identity to pairs of entries in a row or column gives row and column sums one in $(q_{b_j c_k})_{j,k=1,2}$. It must be one of the two permutation matrices, of rank two.

On the other hand, for every entry of this matrix the two edges used at $x$ are determined, the original edges going to $C_1,C_2$. Given $b_j,c_k$, in each of these two components choose internal edges making the inside degrees two after including the two prescribed exterior edges. The third component contributes an independent spanning 2-factor. If a prescribed edge of $x$ was omitted at its $U$ end the number of local choices there is zero. Otherwise the local choices can be combined freely, each combination giving one spanning 2-factor. Hence some $p_1,p_2,r_1,r_2,h\in\mathbb F_2$ satisfy $q_{b_j c_k}=p_j r_k h$. The matrix has rank at most one, a contradiction. At most one component can have two neighbors of $y$, proving the conclusion. No 3-connectivity assumption on $G$ was used.

## Internal 2-factors in each shore at degree four

If $d_G(y)=4$, then for any fixed candidate triples on $U-\{y\}$, each $C_i$ has an odd number of spanning 2-factors wholly within the shore. In particular $x,z$ have no common neighbor and every shore has minimum internal degree at least two.

Let $h_i$ be the parity of the internal spanning 2-factor count in $C_i$, and $p_b$ the parity of internal choices making all degrees in that shore two after including a prescribed edge $b$ from $y$ and the unique edge from $x$. If $b,c$ go to shores $i,j$, respectively, then $q_{bc}=p_b p_c h_k$ where $k$ denotes the remaining shore. When $yz$ exists, take $b,c$ into any two shores and prescribe $b,c,yz$. This gives $q_{bc}=1$, hence all $h_k=1$.

Otherwise denote the two edges from $y$ to $C_1$ by $b,b'$ and the other two by $c,d$. From $q_{bc}+q_{b'c}=1$ obtain $(p_b+p_{b'})p_c h_3=1$, and replacing $c$ by $d$ gives $(p_b+p_{b'})p_d h_2=1$. Thus $p_c=p_d=h_2=h_3=1$. Now $q_{bc}=q_{bd}=p_b$ and the triple identity gives $q_{cd}=1$, so $h_1=1$. If $x,z$ have a common neighbor $w$, it lies in $U$ in some shore. Prescribing the edges to $x,z$ and any third at $w$ leaves at most one internal candidate, contradicting the odd count just proved.

The three neighbors of $x$ also have original degree three. Each shore has an edge $a$ from $y$ with $p_a=1$. For $yz$ present each unique choice works, and in the $2,1,1$ case use $p_b+p_{b'}=1$ and $p_c=p_d=1$. This holds for any choices of triples elsewhere. If one could omit the edge from $x$ into some shore at its inside endpoint, every $p_a$ there would vanish, a contradiction.
