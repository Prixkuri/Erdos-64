# Many even cycles just above powers of two from adjacent degree-three vertices

[中文原文](eg64-even-cycles-from-paired-degree-three-vertices.zh.md) · [Catalogue](../library.en.md#n121) · [Lean scope](../lean.en.md)

> Written result. No complete Lean proof is claimed.

Let $G$ have minimum order among all finite simple Erdős–Gyárfás counterexamples of minimum degree at least three. Write $n$ for its order and suppose its maximum degree is at most $D$. For each integer $R\ge8$ put
$$
 B_D(r)=1+D\sum_{j=0}^{r-1}(D-1)^j,\qquad
 m_0=\left\lceil \frac{n}{3B_D(R+1)}\right\rceil .
$$
Then there are at least $m_0$ **distinct simple even cycles**. For each such cycle its length $L$ and the largest power of two $P$ below it satisfy
$$
                2\le L-P\le \max\{4,4L/R\},\qquad P\ge4 .
$$
We can simultaneously choose as many additional simple cycles with all cycles distinct, the additional cycles also having positive gap bounded above by the same expression. In the cubic case take $D=3$. Minimality is always relative to all graphs of minimum degree at least three.

## Sites admitting simultaneous shortening

Delete edges of $G$ to obtain an edge-minimal spanning subgraph $H$ of minimum degree at least three. This is still a minimum-order counterexample. Its vertices of degree above three are pairwise nonadjacent. Each of the following specifies a vertex set $S$ and a local operation. Independently choose $t=0,1,2$ at each site, with zero leaving it unchanged.

1. If $S$ consists of the three vertices of a triangle, for positive $t$ contract the whole triangle. When a quotient cycle visits the contracted vertex, use one or two steps according to $t$ to connect the two ports actually used. If the external edges were attached at the **same** triangle vertex, stay at that vertex, contributing zero. This can happen at degree above three. Put $w_S(C)=1$ if the original cycle $C$ uses one or two internal triangle edges and zero otherwise.
2. If $S=\{b,z\}$ is an edge with $b$ of degree three on no triangle and $d_H(z)\ge4$, for positive $t$ delete $b$. Join its other two neighbors by an edge for $t=1$ or identify them for $t=2$. Let $w_S(C)$ indicate whether the cycle uses the two-step path through $b$ avoiding $bz$.
3. If $S=\{x,y\}$ is an edge with both ends of degree three on no triangle, for positive $t$ delete $x,y$ **simultaneously**. At each end add an edge between its other two neighbors for $t=1$ or identify them for $t=2$. Let $w_S(C)\in\{0,1,2\}$ count how many of the two-step paths through these centers avoiding $xy$ are traversed in full by the cycle. Adjacency of the centers ensures no other vertices besides the four endpoints lose degree on deletion.

Choose a maximal family of these three kinds of sites with distinct sets $S$ at distance at least $R$ in $H$. Write $m$ for its size. Every vertex is on a triangle, adjacent to a triangle, or has no triangle vertex in its closed one-step neighborhood. In the last case a high-degree vertex must meet a degree-three vertex. A degree-three vertex meets a high-degree vertex or another degree-three vertex, so the vertex belongs to a site of the second or third kind. Each site has diameter one. By maximality all vertices of $H$ lie within distance $R+1$ of the union of selected sets. Each has at most three vertices, so $m\ge m_0$.

An external vertex meets at most one vertex of a triangle, since otherwise the third triangle vertex gives a 4-cycle. Thus contraction costs no external degree and the merged vertex has degree at least three. Each pair of neighbors to be reconnected is nonadjacent and has no common neighbor other than the center being deleted, since otherwise there is a triangle or a 4-cycle. At a site of the third kind all four neighbors are distinct and there is no edge between the two pairs, since otherwise there is a triangle or 4-cycle through $xy$. Thus every added edge is new, and each identification gives degree at least four without lowering another degree. In the second case $z$ loses just one degree. The distances make operations at different sites independent. Every nonzero choice therefore gives a smaller finite simple graph of minimum degree at least three.

## Lifting quotient cycles and assigning them to sites

In the smaller graph take a simple cycle of power length $P\ge4$. Expand every new edge to the original two-step path. At an identification, join the two cycle edges by two steps if they originally attached at distinct vertices and stay at the vertex otherwise. Expand triangles by the preceding rule. The private vertices used are all distinct, so this lifts to a simple cycle $C$ of the original graph satisfying
$$
                  L(C)-P=\sum_S t_S w_S(C)>0 .
$$
Strict positivity follows from the absence of power cycles in the original graph. Let $q$ count all sites with $w_S(C)>0$, including those with operation parameter zero. If $q\ge2$, choose one vertex on $C$ at each such site. In cyclic order consecutive chosen vertices are at least $R$ steps apart. Thus $L(C)\ge Rq$ and the increment is at most $4q\le L(C)/2$. For $q=1$ it is at most four and $P\ge4$, so again it is at most $L(C)/2$. Consequently $C$ determines $P$ uniquely and the increment is at most $\max\{4,4L(C)/R\}$.

Each cycle ever lifted corresponds to an affine hyperplane $\sum_S t_S w_S(C)=L(C)-P$ avoiding the origin. These hyperplanes cover the ternary grid except for zero. Following the [finite-grid interpolation proof and Hall assignment](eg64-shortening-many-two-edge-paths.zh.md), impose one unrestricted cycle requirement and one even-cycle requirement per site. A candidate at $S$ must have $w_S(C)>0$. For sets $A$ of unrestricted and $B$ of even-cycle indices under consideration, allow ternary choices on $A$, choices $\{0,2\}$ on $B\setminus A$ and zero elsewhere. A witness missing $A$ necessarily has positive even increment and meets $B$. Hence hyperplanes of neighbors cover every nonzero grid point. The Alon–Füredi bound gives at least $2|A|+|B\setminus A|\ge|A|+|B|$ neighbors and Hall's theorem assigns distinct cycles to all $2m$ requirements. The $m$ designated even cycles have positive even gaps. [Alon–Füredi, Theorem 2](https://web.math.princeton.edu/~nalon/PDFS/Publications/Covering%20the%20cube%20by%20affine%20hyperplanes.pdf#page=2)

For a single edge $xy$ of the third kind one may choose edge addition or identification independently at the two centers, operating at both. This gives the following alternative avoiding $xy$. Either there is a simple odd cycle using at least one of the indicated turns, of length a power of two plus one or three, or there are three distinct simple even cycles of length a power of two plus two using exactly the turn sets $\{x\},\{y\},\{x,y\}$ respectively. Indeed if the first case fails, for operations $(1,2),(2,1),(1,1)$ the positive increments upon expansion can only come from the second turn alone, the first turn alone and both turns respectively. In all cases the increment is two.

## A pair of cycles differing by one step inside each prescribed disjoint triangle

Drop the maximum degree bound and prescribe any $m$ pairwise vertex-disjoint triangles, possibly at distance one from one another. Assign each a pair of simple cycles taking one and two steps respectively between the same ports in that triangle and agreeing on every other edge. All $2m$ cycles are distinct. In each pair the shorter cycle is odd and the longer even, and they have the same largest power of two below them.

Work directly in the original minimum counterexample. Between two disjoint triangles there is at most one edge. With two such edges, distinct endpoints give a 4-cycle, and if an endpoint is shared one obtains a 4-cycle via the third vertex of the opposite triangle. Thus any nonempty subfamily $T$ may be contracted simultaneously with the quotient simple of minimum degree at least three. On a quotient cycle of power length $P$ let $k$ contracted vertices require expansion at distinct ports. At coincident ports stay put. If $k=0$ the original graph already has a power cycle. Otherwise every integer in $[P+k,P+2k]$ is attainable by expansion and $k\le P$. Since the interval avoids $2P$, we must have $2k<P$. Let $C_e$ take two steps everywhere and switch one effective site to a single step to obtain $C_o$. Their common lower power is $P$ with positive gaps $2k,2k-1$.

Label this witness pair by $(I,k)$ where $I$ indexes all prescribed triangles in which $C_e$ uses at least one internal edge. Switching to one step does not change $I$. Either cycle alone thus determines the label, since its edge set reveals $I$ and its gap gives $k$. The contraction vector satisfies the equation $\sum_{i\in I}\mathbf1_T(i)=k$, which avoids the origin. Join each label to all indices at which a switch to one step has occurred for it. For any set $S$ of indices contract only within $S$. Equations of neighbors of $S$ cover all nonzero Boolean grid points since there is always an effective switch site in $S$. The grid bound forces at least $|S|$ distinct neighboring labels. By Hall's theorem assign a different label to each index and choose an actual witness pair for that label switching at the assigned triangle. As each cycle determines its label, none is assigned twice.

Cycles are distinguished by their edge sets. Several may have equal length or intersect. The count does not bring a positive gap down to zero.
