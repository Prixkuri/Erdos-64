# Excluding an odd-cycle transversal of degree eleven with one further vertex of degree four

[中文原文](double-hub-eleven.zh.md) · [Catalogue](../library.en.md#n027) · [Lean scope](../lean.en.md)

> Written result. No complete Lean proof is claimed.

Let $G$ be an Erdős–Gyárfás counterexample of minimum order among all finite simple graphs, with every odd cycle passing through $x$. We exclude the case in which $x$ has degree eleven, another vertex $y$ has degree four, the rest are cubic and $x,y$ are nonadjacent. Write $H=G-x$ with color classes $U,W$ each of size $t$. Take $y\in W$ and put

$$
T=U\cap N_G(x),\qquad S=W\cap N_G(x).
$$

Summing degrees on the two sides gives $3t-|T|=3t+1-|S|$, hence $|T|=5$, $|S|=6$. We use global order minimality since the reductions below can change the degree sequence. [Bipartite reduction and the odd-cycle transversal](../chapters/separators.en.md#sec-6-9)

## Reduction convention and the neighbors of the degree-four vertex

Select edges of the original graph so each designated midpoint uses zero or two edges. Compress each two-edge path at an active midpoint to one edge. The midpoints are outside the carrier set and each supplies only one edge. Since $G$ has no 4-cycle the projection is simple, and every simple cycle lifts with doubled length. If the projection has an edge and after removing isolates has at most $t$ vertices with at most one vertex of degree below three, minimality is contradicted. Delete a leaf if present. If a bivalent vertex remains, identify it across two copies. This preserves power-cycle avoidance and yields minimum degree three on at most $2t-1<|V(G)|$ vertices. [Repair with a single low degree](eight-neighbor-apex.zh.md)

Put $Y=N_H(y)$, of size four. In the bipartite incidence graph with independent side $W$ and carriers $U\cup\{x\}$ choose any three of the four edges of $y$ and all three edges at every other vertex of $W$ as candidates. Fix $u\in Y$ and omit just $yu$, then delete carrier $x$. The spanning 2-factor parity theorem gives an odd number of spanning 2-factors. If $u\in T$, it would have only one remaining edge, impossible. Hence $Y\cap T=\varnothing$. [Parity of spanning 2-factors](../chapters/separators.en.md#sec-6-9)

All matrices below are over $\mathbb F_2$. Let $A$ be the biadjacency matrix of $H$ with rows $U$ and columns $W$, and let $F=A[U\setminus T,W\setminus S]$. In the graph after deletion of $x$ and omission of $yu$, the bivalent vertices on the two sides are exactly $T\cup\{u\}$ and $S$. The complement of a spanning 2-factor is precisely a perfect matching between the two remaining sets of vertices. Hence deleting row $u$ of $F$ gives an invertible square matrix, for every $u\in Y$. Thus $F$ has full column rank and a one-dimensional left kernel. Extend a nonzero left kernel vector $\ell$ by zeros on $T$. For every $u\in Y$ we have $\ell_u=1$, since otherwise deleting that row leaves the nonzero relation supplied by $\ell$ among the remaining rows.

## The common kernel of the two boundaries

Write $B=W\setminus(S\cup\{y\})$ and $M=A[U\setminus(T\cup Y),B]$. This matrix has $t-9$ rows and $t-7$ columns. For $b\in\ker M$ activate its selected columns of $B$, taking all edges of each selected column and none of the rest. Only vertices of $T$ or $Y$ can now have odd degree on the $U$ side. At each such vertex in $T$ add its edge to $x$, and at each such vertex in $Y$ add its edge to $y$. All $U$ degrees become even. Project using $U$ as midpoints. All active $B$ vertices are cubic. If $b\ne0$ and either of $x,y$ is inactive or has degree at least three, at most one active low-degree vertex remains, contradicting minimality. Thus the two boundary parity vectors are nonzero and both have weight one or two for every $b\ne0$.

Since $\ell^{\mathsf T}A[:,B]=0$ and $\ell$ vanishes on $T$ and equals one on $Y$, the $Y$ vector always has even weight, hence weight two for $b\ne0$. This map on $\ker M$ is injective. Only six four-bit vectors have weight two, too few for the seven nonzero vectors of a three-dimensional space. Together with $\dim\ker M\ge2$ this gives $\dim\ker M=2$ and full row rank for $M$. The three nonzero images on $Y$ are all three pairs on a triple, leaving one vertex unused. Indeed two distinct weight-two vectors whose sum also has weight two meet in exactly one coordinate.

The projection to $T$ is injective as well, and its three nonzero images have only two possible forms. Three weight-two vectors give all pairs on a triple. If a unit vector occurs, exactly two of the three images are unit vectors, the other their sum, so exactly two coordinates are used.

Let

$$
Q=\mathbb F_2^U/\operatorname{im} A[:,B].
$$

The columns of $A[:,B]$ are independent since their restrictions to $U\setminus T$ are part of $F$. Hence $\dim Q=7$. Identify each vertex of $U$ with the image of its unit vector in $Q$ when referring to labels. The images of the nine vertices of $T,Y$ span $Q$ by full row rank of $M$. Their relation space is exactly the two-dimensional common kernel just obtained from $\ker M$. In particular the images of $T$ and of $Y$ are separately independent.

## Three pair sums among the six marked columns

Quotient further by the span of $Y$, obtaining $V=Q/\langle Y\rangle$ of dimension three. For $j\in S$ let $c_j$ be the image of $A[:,j]$ in $Q$ and $\bar c_j$ its image in $V$. The map $\mathbb F_2^S\to V$ with these six columns has as its kernel the six-mark selection code when edges of $y$ are freely chosen. Indeed take each selected column of $S$ in full. If their sum vanishes in $V$, some edges at $y$ and some full $B$ columns make all $U$ degrees even. Both choices are unique by independence of $Y$ in $Q$ and of the columns of $A[:,B]$.

There is no codeword of weight two. Such a selection, projected through $U$ and with the two active vertices of $S$ paired through $x$, would leave only $y$ possibly of low degree. The code has dimension at least three, hence its even part has dimension at least two. Nonzero even words have weight four or six. If the all-ones word occurs, adding any other nonzero even word gives weight two. Thus all nonzero even words have weight four. Their complements are pairs, and two different such pairs are disjoint since meeting in one point would give a weight-two sum. The even part therefore has dimension exactly two and its three nonzero words have complements partitioning the six marks into pairs.

Denote these pairs by $S_0,S_1,S_2$. For $j=0,1,2$, the sums $\sum_{w\in S_j}\bar c_w$ equal one common nonzero vector $\tau$. They are equal because the union of any two pairs is a weight-four codeword, and nonzero because no pair is a codeword. The six marked columns in $V$ are distinct for the same reason. Thus the three pairs occupy three different cosets of $\langle\tau\rangle$ in $V$.

## Ordering the six columns using the unused marks

We use a dual projection. For a nonzero linear functional $\lambda$ on $Q$, activate all vertices of $U$ whose unit labels have value one. Each ordinary vertex in $B$ has an even number of active neighbors, zero or two. The same holds for a vertex $j$ of $S$ unless $\lambda(c_j)=1$. Then it has one active neighbor, and we complete the two-edge path by the edge to $x$, using $x$ as an extra carrier. If $\lambda$ activates exactly two vertices of $Y$, join them through $y$. If it activates none, take no edges at $y$.

When zero or two vertices of $Y$ are active, the only possible low-degree carrier besides the active vertices of $T$ is $x$. The active vertices in $T$ have degree two in $H$, and other active vertices of $U$ retain degree three. The projection has an edge since $\lambda$ is nonzero and each active vertex of $U$ has degree at least two. The four vertices of $Y$ lie outside $T$, so $t\ge9$ and $|B|\ge2$. No vertex of $B$ has all three neighbors active. Hence the active part of $U$ is proper, and even with $x$ the order is at most $t$. Thus if $\lambda$ activates at most one vertex in $T$, it must activate one or two columns of $S$. With zero or at least three, $x$ contributes no low-degree vertex, contradicting minimality.

First let $\lambda$ factor through $V$, so it activates none of $Y$. If the common kernel has two unit images on $T$, these two marks have zero label in $V$ and the remaining three form a basis. Each dual basis vector activates one vertex of $T$. If it takes value one on $\tau$ it activates exactly one column in each pair of $S$, totaling three, a contradiction. All three would therefore vanish on $\tau$, forcing $\tau=0$. Thus the image on $T$ also consists of the three pairs on a triple.

Number the participating triples of $T,Y$ by $1,2,3$ so the three nonzero relations are $t_i+t_j+y_i+y_j=0$, where $t_i,y_i$ denote the unit labels in $Q$. Such alignment is possible because every permutation of the pairs of a triple comes from permuting its vertices. Thus $g=t_i+y_i$ is independent of $i$. Write $p=\bar g$ and denote the other two labels of $T$ in $V$ by $q,r$. Its five labels are $p,p,p,q,r$, with $p,q,r$ a basis.

The dual functionals of $q,r$ each activate only one mark of $T$, so both vanish on $\tau$, forcing $\tau=p$. Each activates an even number of columns of $S$, hence exactly two. Thus the three occupied cosets in $V/\langle p\rangle$ are precisely $0,q,r$. If $q+r$ occurred it would exhaust the one allowed nonzero evaluation for each dual functional on the cosets. The two other occupied cosets would both have to vanish under both, impossible. Reorder the labels in $V$ as

$$
0,\ p,\ q,\ p+q,\ r,\ p+r.
$$

## Excluding all three pairs with one functional

For each pair of $S$ write the sum of its columns in $Q$ as $g+d$ with $d\in\langle Y\rangle$. The same restriction follows for each pair. Fix any participating vertex $i\in\{1,2,3\}$ of $T$. Take all incident edges of both vertices of the pair in $S$ and take the edges of $y$ indicated by $d+y_i$. The selected degree vector in $Q$ is

$$
g+d+(d+y_i)=t_i.
$$

Some full $B$ columns can therefore adjust the odd degrees in $U$ to occur only at $i$. Choose a neighbor $z$ of $i$ in $B$ and toggle $iz$ to make all $U$ degrees even. Such a neighbor exists since $i\notin Y$ and it has at most one neighbor in $S$, as two would give a 4-cycle with $x$.

After projection onto $W$, use $x$ as a midpoint to join the two active vertices in $S$. Toggling leaves $z$ active, so the projection has an edge and at most $t$ vertices. Only $z,y$ can now be active with low degree. Hence $d+y_i$ must have weight one or two. This holds for all three $i$. Checking the weight of $d$ leaves only zero, the unused unit $y_4$ and $y_1+y_2+y_3$. A unit on the first three coordinates could become zero. At weight two some unused first coordinate raises the weight to three. At weight three all first three coordinates must occur or one could reach four. Weight four always drops to three.

Finally activate only $t_1$ in $T$ and precisely $y_2,y_3$ in $Y$. The assignment annihilates the common kernel since each $t_i+y_i$ has value one, so it defines a nonzero functional $\lambda$ on $Q$. It takes value one on all three sums $g+d$, since $\lambda(g)=1$ and it vanishes on zero, $y_4$ and $y_1+y_2+y_3$. Thus it activates exactly one column in each pair of $S$, totaling three. Apply the dual projection with $x$ a cubic carrier and $y$ joining the two active vertices of $Y$. Only one active vertex of $T$ has degree below three, contradicting minimality and excluding the degree-eleven configuration.
