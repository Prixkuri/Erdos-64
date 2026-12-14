# Positive density in both directions for partner rails of two matched cycles

[中文原文](eg64-asymmetric-partner-densities.zh.md) · [Catalogue](../library.en.md#n037) · [Lean scope](../lean.en.md)

> Written result. No complete Lean proof is claimed.

Consider finite graphs formed by matching two cycles whose lengths tend to infinity. Retain rail colors and directions, choose a uniform root and take a rooted local limit. Alternatively start with a random graph of the same type stationary under rerooting by forward and backward rail shifts and across the matching. Each matching edge joins an $A$-rail and a $B$-rail, with each rail a doubly infinite simple path. For rails $X,Y$ joined by the matching, write $p_X(Y)$ for the asymptotic density on $X$ of vertices matched to $Y$. By the [partner class density lemma](eg64-zero-density-neighbour-rails.zh.md), in a typical root component the densities on the positive and negative half-lines exist and agree simultaneously for every such ordered pair.

**Theorem.** If almost surely the limit has no finite simple power cycle, then almost surely for all joined rails in the root component,

$$
                         p_X(Y)>0\quad\Longleftrightarrow\quad p_Y(X)>0 .
$$

Moreover the root has positive probability of belonging to a partner class of density zero in both directions. This last claim follows by combining the equivalence with the earlier proposition giving positive probability of a zero-density class at the root. We prove the equivalence.

## Actual return paths after selecting partner rails

If the equivalence fails, measure preservation under rerooting and accessibility of the root component by countably many finite moves allow us to exchange the colors and assume positive probability of seeing $p_A(B)=0<p_B(A)$ from a uniform $A$ root. Give the rails independent continuous labels for tie-breaking. On each $B$-rail rank its positive-density partner rails by decreasing density. On our event $A$ has finite rank, so fix $M$ such that imposing rank at most $M$ still gives positive probability. Keep the partner classes ranked at most $M$ on each $B$-rail.

Fix an $A$-rail with integer coordinates. On each $B$-rail that selected it, list in order all points matched to this $A$-rail, calling them contacts. Positive density gives infinitely many contacts in each direction. Each actual $B$ path between consecutive contacts gives an arc whose endpoints are labeled by the corresponding $A$ coordinates $x,y$. Put $d=|x-y|$ and let $l$ be the actual $B$ path length. Every retained contact starts exactly one arc in the positive $B$ direction. For this fixed $A$-rail two such $B$ paths can meet only at a shared contact. Those on different $B$-rails are disjoint. A detour using an arc and its two matching edges costs $l+2$ steps.

Along $B$ let each retained contact send one unit of mass to each point of its forward half-open return segment, including the start and excluding the end. Each $B$ point receives at most $M$ units, since for a given selected partner the half-open segments partition the rail. Sum over integer displacements using rail-shift invariance, then reroot by the matching. The expected sum of $l$ over retained arcs starting forward at a uniform $A$ coordinate is at most $M$, with unretained coordinates contributing zero. Forward always means the direction on the partner $B$-rail.

If only finitely many $B$-rails select an $A$-rail, order those rails by their independent labels. On this horizontally shift-invariant event any fixed-rank class with density zero on $A$ contains the root with probability zero. Average its root indicator on long windows and use bounded convergence. Thus there is positive probability of an $A$-rail selected by infinitely many $B$-rails.

## Infinitely many crossings by arcs with small actual cost

At a cut $i\mid i+1$ of an $A$-rail count the retained arcs with ends on opposite sides. Counts at adjacent cuts differ only through at most two arcs incident to one coordinate, so either all counts are finite or all are infinite. In the finite case each tail of every doubly infinite contact sequence tends to one of the two signed infinities. Otherwise distinctness of coordinates would force infinitely many crossings of some fixed cut by that tail. A path with both tails tending to positive infinity has a unique minimum coordinate. Only finitely many such minima lie to the left of each cut, since each corresponding path crosses the cut. If any such path existed the set of minima would therefore have a least member. A stationary random subset of the integer line almost surely has no least element, so these paths are absent almost surely. Argue similarly toward negative infinity. Every remaining path crosses the central cut, so finite crossings imply finitely many participating $B$-rails. The positive-probability event above thus requires infinite crossings.

Take $\epsilon=1/100$. Charge an arc of actual cost $l+2>\epsilon d$ once at each cut it crosses. Summing along $A$ by translation invariance, a uniform cut has expected charge at most $(M+2)/\epsilon$, since each arc crosses $d$ cuts. Almost surely every cut therefore has only finitely many such arcs. In a horizontal ergodic component with infinite crossings every cut has infinitely many arcs satisfying $l+2\le\epsilon d$. Work in such a component. Translation frequencies of all finite arc patterns exist, and in a typical sample every pattern occurring has positive frequency. Apply the ergodic theorem separately to the countably many marked events encoding finite integer coordinates, arc orders and actual step counts.

## Savings on one cycle

Here are details of the [two-scale argument for infinite crossings](eg64-tight-successor-steps.zh.md) with variable arc costs. Fix $m_1\ge1000$. Choose a finite $M_1$ so the origin is covered with probability greater than $0.999$ by a low-cost arc whose span interval contains between $m_1$ and $M_1$ integer points. Set $m_2=10000M_1$ and choose $M_2$ similarly. Infinite crossings and the bound of two incident arcs per coordinate ensure such upper cutoffs exist. In intervals containing the origin with endpoints tending to opposite infinities, the proportion of points missed by each scale is eventually below $0.002$.

Use a low-cost arc crossing the central cut to close its $A$ interval $I=[a,b]$. We can take $a\to-\infty,b\to+\infty$. Write $D=b-a$. Inside $I$ greedily take disjoint second-scale arc intervals by decreasing span, covering $P$ points. Each unchosen interval meeting a chosen one lies in its triple enlargement, so $3P\ge0.998D-O(M_2)$. In the remainder at most $2M_1(D+1)/m_2$ more points lie within $M_1$ steps of the chosen intervals. Repeat greedily on first-scale intervals lying wholly in the remainder. The combined coverage is at least $P+(D-P-0.003D-O(M_2))/3>0.55D$ points. Each interval contains $d+1$ points and the detour saves $d-l-2\ge(1-\epsilon)d$ steps. Total savings exceed $0.54D$, with each saving at most $M_2$.

For exact lengths allow the whole real path between any two contacts on one $B$-rail. The signed saving is $s(x,y)=|x-y|-\mathrm{dist}_B(x,y)-2$, measuring $B$ distance along the infinite path. Among five contacts in $B$ order three have their $A$ coordinates in increasing or decreasing order. These three $x,y,z$ give $s(x,z)-s(x,y)-s(y,z)=2$ by additivity of both rail distances. Thus the gcd $g$ of the absolute nonzero savings is one or two. Choose finitely many absolute values with the same gcd. All sufficiently large multiples of $g$ are nonnegative integer sums of them. Fix a sufficiently large multiple $K$ of $g$ and reserve enough copies of each pattern to realize all multiples of $g$ in $[K,K+2M_2]$ using each copy at most once.

For each reserved pattern include in its integer support interval the entire $A$ segment and the coordinates of **all** contacts on its $B$ segment matched to this $A$-rail. Positive frequency lets us choose pairwise disjoint support intervals contained together in a fixed window. Overlapping patterns on the same $B$-rail would share a contact, contrary to disjoint support. In $I$ initially choose the longer route for each pattern, increasing the original cycle by a fixed $C\ge0$ steps in all. Thus the starting length is $H=D+l_{ab}+2+C$. Remove greedy intervals meeting the fixed window or either endpoint of the closing arc. This costs only $O(1)$ steps. Each remaining arc is a segment between consecutive contacts, so it conflicts with neither a reserved whole $B$ path nor the other consecutive segment closing the cycle. All detours occur on the same actual simple cycle.

Switching reserved patterns from long to short supplies the initial interval of savings. Group the remaining arcs in groups of at most $g$ with sums divisible by $g$, leaving at most $g-1$ unused. For $g=2$ pair the odd savings. Each group saves at most $2M_2$, so choosing all or none of each group extends the attainable multiples of $g$ without gaps from $K$ through $K+2M_2+T$, where $T>0.53D$. For $g=2$ the closing arc saving is also even, so $D+l_{ab}+2$ and $H$ are even. Since $D\le H\le1.01D+C$, for large $D$ the lower end of $[H-K-2M_2-T,H-K]$ is below half its upper end, and every even length there occurs. This gives a power of two, a contradiction. The equivalence follows.

## A finite-graph criterion using only one direction

Let $x_j$ be the first-rail partner coordinate of the $j$th second-rail vertex, with $j$ modulo $n$. Fix $q\ge1$ and choose $j$ uniformly. If for a sequence of orders tending to infinity the distributions of

$$
      \min_{1\le k\le q} d_A(x_j,x_{j+k})
$$

are tight, there exist $L<\infty,c>0$ such that every sufficiently large graph of the sequence has $cn$ disjoint power cycles of one common length at most $L$. The length may depend on the graph and the constants may depend on the tightness bounds and $q$.

Otherwise pass to a subsequence with packing density tending to zero for each fixed power length, and take a rooted local limit. A positive-probability local witness to a finite power cycle gives a linear packing in the finite graphs, so almost surely the limit has none. Tightness ensures that from a typical $B$ point at least one of the next $q$ partners is on the same $A$-rail as its partner. Check bounded horizontal distance in a finite root ball and let the bound increase. Rerooting along $B$ gives this simultaneously at every point. Thus each partner rail, once seen, recurs at intervals of at most $q$, with positive-half-line lower density at least $1/q$. A uniform $B$ root cannot belong to a zero-density class, contrary to the theorem requiring positive probability of a class with zero density in both directions. Only the nearest partner among the next $q$ matters. No fixed step or first moment in that direction is needed. [Earlier mean-distance criterion for a fixed step](eg64-run-counts-and-expansion-in-cycle-permutations.zh.md)

## Using just a positive fraction of the semicircles

Join two $n$-cycles by any perfect matching. Let $m=\lfloor n/2\rfloor$ and let $r(I)$ count the runs on the second rail of the partners of $m$ consecutive first-rail vertices $I$. Fix $K\ge0$ and $\delta>0$. If at least $\delta n$ such $I$ satisfy

$$
                         \min(r(I),m-r(I))\le K,
$$

there are constants $a>0,L,N$ depending only on $K,\delta$ such that every such graph with $n\ge N$ contains at least $an$ vertex-disjoint simple cycles of one common power length $P\le L$. The power may vary with the graph.

**Boundary weights.** Call the first rail $A$ and the second $B$. Choose $k\ge\delta n/2$ semicircles all satisfying $r(I)\le K$ or all satisfying $m-r(I)\le K$. Call these the few-run and many-run cases. Label the forward edge $x-1,x$ of $A$ by position $x$. Give each selected interval unit weight at its two boundary positions. A position has weight at most two and total weight is $2k$. Define $c(x)$ as the sum of weights from a fixed cut to $x$ including its entering edge, modulo $2k$. At least $k$ positions have positive weight.

For $u,v$ take a shorter arc between them, with at most $m$ edges. It crosses at most one boundary of each selected interval because the circular distance between its boundary positions is at least $m$, whereas $m$ consecutive edge positions span only $m-1$. The arc weight therefore counts selected semicircles separating $u,v$ and is at most $k$. It is precisely the short distance $d^*(u,v)$ between $c(u),c(v)$ on the circle of length $2k$. Several original points may have the same compressed coordinate.

List the partners $x_0,\ldots,x_{n-1}$ in $B$ order, subscripts modulo $n$. With few runs label the $j$th $B$ edge by $e_j=d^*(x_j,x_{j+1})$. The image of each chosen semicircle has $2r(I)$ boundary rail edges, so $\sum_j e_j\le2Kk$. With many runs put $e_j=k-d^*(x_j,x_{j+1})$. There are $m-r(I)$ rail edges inside the image and $n-m-r(I)$ outside, so $\sum_j e_j\le(2K+1)k$. In either case for a uniform $B$ edge and any $T>0$,

$$
\mathbb P(e_j>T)\le (2K+1)/T .
$$

**Antipodal shift on the original rail.** In the many-run case also use the bijection $S(x)=x+m\bmod n$ on $A$. The forward arc from $x$ to $Sx$ passes exactly $m$ edge positions. At even order exactly one boundary of each selected semicircle lies there. At odd order a pair of boundaries both missing the arc must occupy the first and last positions of the complementary $m+1$ consecutive edges. Only the semicircle beginning at its first position can do so. Thus

$$
c(Sx)=c(x)+k+\eta_x\pmod{2k},\qquad
\eta_x=0\ (n\text{ even}),\qquad \eta_x\in\{-1,0\}\ (n\text{ odd}).
$$

Hence in the many-run case $d^*(Sx_j,x_{j+1})\le e_j+1$, also with the two ends exchanged. The actual weights of any fixed-length forward $A$ arc and its $S$ image differ by at most one for large $n$. Subtract the endpoint identities, using that both weights are at most twice the arc length and $2k$ tends to infinity. The shift commutes with the rail successor. Its square is the identity for even order and the rail predecessor for odd order.

**Rails containing weighted positions.** If the claimed uniform constants fail, choose a violating sequence with $n\to\infty$ and maximum disjoint packing $o(n)$ for each fixed power length. Pass to a subsequence fixing the run case and parity of $n$. Take a uniform-root local limit retaining rail colors, directions, the actual matching, the boundary weights on $A$ and the labels $e_j$ on $B$. In the many-run case record $S$ by directed edges of another color, used only to identify points of the original rail. Every rerooting bijection and its inverse preserves the uniform root, extending $S$ by the identity on $B$. Only boundedly many rerooting words occur in a ball of fixed radius. The tail bound above gives tightness for each $B$ edge label there, so one can take limits simultaneously for all radii, with finite labels in a typical root component. In the graph of actual edges the limit almost surely has no finite power cycle. Otherwise some fixed power length appears with positive probability in a real ball of fixed radius, and greedily choosing disjoint such balls in the finite graphs gives a linear packing.

Call a limiting $A$-rail active when the weights sum to infinity in both directions. A uniform $A$ root has probability at least $\delta/2$ of occupying a positive-weight position. Recurrence of this event in both directions under rail shifts places almost every such root on an active rail. With many runs $S$ maps active rails to active rails since translating any fixed interval changes its weight by at most one. Also $S^2$ acts trivially on the set of rails.

Translate a compressed distance bound back to actual rails. Suppose $z$ in a local limit lies on an active rail, $y$ is the partner of the other end of a $B$ edge, and the corresponding finite points always satisfy $d^*(z,y)\le E$ for the edge label or that label plus one. Then $y$ lies on the same actual $A$-rail as $z$. In the limiting sample choose finite $R$ large enough to accumulate weight greater than $E$ within $R$ steps from $z$ in either direction. In a corresponding marked finite ball, if $y$ were outside these two segments both rail arcs from $z$ to $y$ would have weight above $E$, contradicting the compressed bound. A countable union over integers $R,E$ permits sample-dependent radii. Here $z$ is the starting partner in the few-run case and its $S$ image in the many-run case, both identifiable a bounded number of marked steps from the $B$ edge.

Once a $B$-rail is matched at a point to an active $A$-rail $U$, reading partners in either direction on $B$ therefore stays on $U$ in the few-run case and alternates between $U,SU$ in the many-run case. Each induction step stays on an active rail. Thus any actual connected component meeting an active $A$-rail contains only active $A$-rails and such $B$-rails. Every nonempty partner class there has density at least $1/2$ from the $B$ side.

Condition on the actual root component containing an active rail. This has positive probability and is invariant under rerooting by actual rail and matching edges. After forgetting auxiliary edges and weights the rooted law still satisfies the stationarity assumptions of the theorem. With no finite power cycle, a matching edge at the root should have positive probability of seeing zero-density classes at both ends, contradicting the $B$-side bound. Passing the positive-probability finite witness back to the finite graphs gives the fixed length range and linear packing claimed.
