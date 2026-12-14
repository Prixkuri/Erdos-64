# Replacing the maximum degree bound of an expander by a degree moment

[中文原文](eg64-expander-degree-moments.zh.md) · [Catalogue](../library.en.md#n123) · [Lean scope](../lean.en.md)

> The principal statement is proved in Lean. Check extensions separately.

The [exact even-length interval](../../lean/Erdos64/ExpanderDegreeEvenWindow.lean#L40) is formalized. The power-cycle corollary under cardinality expansion and the weaker sequence condition still use written arguments.

**Theorem.** Fix $0<\alpha\le1$, $A<\infty$, $\phi>0$, $\eta>0$ and a positive integer $m_0$. Let $G$ be a 2-connected finite simple graph on $n$ vertices with minimum degree at least three and
$$
  \sum_v d(v)^{1+\alpha}\le An,\qquad
  \frac{|\partial_E U|}{\min(\operatorname{vol}U,\operatorname{vol}U^c)}
       \ge \phi\quad(\varnothing\ne U\ne V).
$$
Here $\operatorname{vol}U=\sum_{v\in U} d(v)$. Suppose at least $\eta n$ vertices lie on cycles of length at most $m_0$ and put
$$
  \pi(v)=d(v)/\operatorname{vol}V,\qquad H=\Big(\sum_v\pi(v)^2\Big)^{-1/2}.
$$
Then for $C,c>0$ depending only on the fixed parameters and all sufficiently large $n$, every even integer in $[C\log n,cH]$ is the length of a simple cycle. In particular $H\ge 3A^{-1/(1+\alpha)} n^{\alpha/(1+\alpha)}$, retaining a square-root upper endpoint for bounded second moment. This uses $\|d\|_2\le\|d\|_{1+\alpha}$.

**Power-cycle corollary.** Fix $A,\alpha,h>0$ with $0<\alpha\le1$. A sufficiently large 2-connected graph with minimum degree at least three, the above degree moment bound and $|\partial_E U|\ge h\min(|U|,|U^c|)$ contains a simple cycle of power-of-two length. Indeed in a hypothetical counterexample every subgraph has average degree below the absolute constant $a$ from the Liu–Montgomery theorem. For the side $W$ of smaller cardinality we have $\operatorname{vol}W\le a|W|+|\partial_E U|$, so volume conductance is at least $h/(a+h)$. Fixed-girth Theorem B gives linearly many disjoint cycles of bounded length. The ratio of the endpoints of the interval tends to infinity and it must contain a power of two. [Average degree theorem](https://arxiv.org/abs/2010.15802) · [Fixed-girth theorem](https://doi.org/10.5281/zenodo.24635956)

## Local limit at a random root

Along a sequence of violations choose a missing even length $P$ with $P/\log n\to\infty,\ P/H\to0$. In the absence of uniform constants take $C=j,c=1/j,n\ge j$ simultaneously to obtain this sequence. Write $\chi=H^{-2}$ and use a half-lazy simple random walk with root distribution $\pi$ and transition kernel $K$. By reversibility and conductance, the operator norm on the orthogonal complement of constants is at most $\rho<1$, and
$$
 |K^t(u,v)-\pi(v)|\le\rho^t\sqrt{\pi(v)/\pi(u)} .
$$
Since $\pi_{\min}\ge c_A/n$, there exists $L=O_{A,\phi}(\log n)$ such that for all $t\ge L$ we have $(2/3)\pi(v)\le K^t(u,v)\le(4/3)\pi(v)$. See [Levin–Peres, Chapters 12 and 13](https://pages.uoregon.edu/dlevin/MARKOV/).

The moment bound gives $\pi(d>B)\le A/(3B^\alpha)$. For each fixed radius $r$ the distributions of rooted ball types are tight. First bound the root degree by $b_0$ with high probability. If the first violation of increasing layer degree bounds is at distance $j\le r$, there is a path of length $j$ from the root to that vertex with departure degrees bounded by $b_0,\ldots,b_{j-1}$. The lazy walk follows that path with probability at least $\prod_{i<j}(2b_i)^{-1}$. By stationarity the probability that such a path exists is at most $\prod_{i<j}(2b_i)\pi(d>b_j)$. Choose $b_j$ successively to make each term small. Only finitely many rooted balls satisfy the bounds. A diagonal subsequence gives a locally finite stationary reversible limit. As the connected finite graphs have growing order, the limit is infinite almost surely. A finite shore with just one separating vertex is witnessed in a finite ball and excluded by 2-connectivity. Minimum degree at least three persists. Since the total degree is $O_A(n)$, the positive proportion of vertices on short cycles also has positive root probability.

## Walk tails from two arbitrary starting vertices

In the limit $K^t(u,v)\le\rho^t\sqrt{d(v)/d(u)}$ for all vertices and finite $t$. This follows by computation on finite balls and $\max\pi\le\sqrt\chi\to0$. From a distant vertex $u$ the probability of returning to a fixed finite set $F$ is at most $\sum_{v\in F}\sqrt{d(v)}\,\rho^{\operatorname{dist}(u,F)}/(1-\rho)$. In particular, if from a vertex of $F$ there is a path to infinity avoiding $F$ at all positive times, a walk there has positive probability of avoiding $F$ at every positive time.

Also, almost surely two walks have only finitely many pairs of times at which their positions coincide. First start two conditionally independent walks $X,Y$ at a common stationary random root $o$. In the finite graphs reversibility and stationarity give
$$
  \Pr(X_s=Y_t)=\sum_z\pi(z)K^{s+t}(z,z)
               \le \chi+\rho^{s+t}.
$$
Take local limits for fixed $s,t$ and then sum. The expected number of meeting time pairs is finite. Thus for almost every rooted graph, two independent walks from the root have almost surely only finitely many meeting time pairs. In each such rooted graph take any $u,v$ and force the walks to follow fixed finite paths from the root to $u,v$ respectively, an event of positive probability. Their independent continuations give the same property from $u,v$. There are countably many pairs. This avoids comparing degree ratios at unrestricted meeting points.

The [escape port lemma](eg64-expander-escape-arcs.en.md) now applies throughout its proof, including constructing finite shores and a minimally filled cycle, trimming finite intersections for countably many samples, applying Menger's theorem and excluding countably many null events. Balls are finite and we have transience, escape from finite sets and finiteness of intersections of two traces. Hence as in the [bounded-degree proof](eg64-expander-exact-cycles.en.md), on limit graphs of positive probability fix a piece size bound $M$ and a set of available increments $S$ with $\gcd(S)=1$ or $2$. For each $s\in S$, the specified short path giving increment $s$ and two escaping tails occur with positive probability at the stationary root. Indeed by countable selection bound the witness distance from the root on an event of positive probability. There is positive probability of following a path to such a witness within bounded distance. By stationarity the root itself is a witness with positive probability.

Further require the start $x$ of each piece to have degrees at most $B$ throughout its radius-$2M$ ball. Call such vertices good. By local finiteness and monotone convergence we can fix $B$ large enough that each increment still has full success probability $\mu_s>0$. The $2M$-ball of a good vertex has bounded size, and the stationary mass of each vertex in it in the finite graphs is at most $B/(3n)$. This restricts witness vertices. Walks may traverse any vertex of the graph.

## Losses and collisions in finite walks

Apply the early and late windows in the [original proof](eg64-expander-exact-cycles.en.md) to three independent stationary walks of length $N=\lceil100P/\min_s\mu_s\rceil$. We still have $N^2\chi=o(1)$. Local events of a fixed window converge in the limit, and the covariance bound $\rho^t$ follows from the $L^2(\pi)$ operator norm. Thus the same variance estimates hold for window counts. To extend a local success at time $i$ to the entire path it suffices to exclude the following two additional events.

* For each fixed integer $1\le\ell\le M$, discard all extra conditions on the short arc and require only equality of the positions at $i-b$ and $i+\ell+d$ with $\max(b,d)>k$. By stationarity each unconditional probability is at most $\chi+\rho^{b+\ell+d}$. Summing over $\ell,b,d$ gives $O_M(N^2\chi+(k+1)\rho^k)$, with the implicit constant allowed to depend on $\rho$.
* If $X_i$ is good and a distant part of the walk hits the piece again, some time at distance $a>k$ from $i$ has position in $B_M(X_i)$. Conditional on $X_i=x$, the forward and backward kernels are identical. Each term is at most $O_{B,M}(1/n+\rho^a)$, giving $O_{B,M,\rho}(N/n+\rho^k)$ in total.

Taking large fixed $k$ and then large $n$, the expected fraction of local successes lost to distant segments can be made arbitrarily small. The early window retains $\Omega(P)$ sites of each type, and the late window $\Omega(N)$ sites. The constant lower bounds of the original proof hold on all three walks simultaneously with probability at least $9/10$. In selecting disjoint pieces, each chosen good start excludes boundedly many successful starts in its $2M$-ball. Retention of the short paths under loop erasure and the stopping times for prescribed lengths are unchanged from the bounded-degree case.

Finally check the bridges in the [stopping-time closure](eg64-expander-walk-closing.en.md). Define a symmetric relation $R(x,y)$ by $x=y$, or distance at most $2M$ with at least one good vertex. For independent $\pi$-vertices this has probability at most $\chi+O_{B,M}(1/n)=O_{B,M}(\chi)$. The bound holds also for two stationary positions separated by at least $L$ steps, since the joint density relative to independent vertices is at most $4/3$. On the three full walks exclude every cross-walk $R$-collision and every same-walk $R$-collision separated by more than $L$ steps. The probability cost is $O(N^2\chi)$. This keeps the main paths disjoint, limits contact of an extension to its own last window and protects reserve paths at good starts. If two reserve pieces of different walks intersect, their good starts have distance at most $2M$, also excluded.

The two bridges connecting the three original starts each have length $2L$. A conditional bridge between independent $\pi$-endpoints has density $\pi(v)/K^{2L}(u,v)\le3/2$ relative to an unconditioned stationary walk. Thus each bridge-time marginal is bounded by $3\pi/2$. Conditional on all starts and initial bridges, the marginal of any main walk at $j>L$ is bounded by $4\pi/3$. Integrating, the probability of an $R$-collision between that position and a bridge time is $O(\chi)$, summing to $O(LN\chi)$.

On each walk stop at the first time its loop erasure reaches the target length, capped at $N-L$. Even if the target has not been reached by $N-L$, continue $L$ steps from the stopping time, then sample two final bridges between the three extension endpoints. Given only the stopped prefixes and initial bridges, the three endpoints are independent with marginals bounded by $4\pi/3$. Each final bridge has conditional trajectory density at most $(4/3)^2(3/2)$ relative to an unconditioned stationary walk. Protect every stopped prefix vertex, the $M$-balls of good vertices there and the initial bridge vertices. The expected stationary mass of this union is at most $O(N\chi+N/n+L\chi)$. Enlarge the prefix sums to full stationary walks. Each time contributes $\sum_v\pi(v)^2$ in expectation, good balls deterministically have mass $O(1/n)$ and each initial bridge vertex has marginal bounded by $3\pi/2$. The final bridges thus hit the protected union with probability $O(LN\chi+L^2\chi)$. All estimates apply before conditioning on successful adjustment.

Collision errors tend to zero, so there is a realization also satisfying the window successes. Edge counts in the two end networks and trimming lengths depend only on step counts. The stopping-time closure proof now gives a simple even cycle of length $P$, contradicting the chosen violations. ∎

**Weaker sequence condition.** For a sequence satisfying the same conductance, short-cycle density and 2-connectivity assumptions, if
$$
 \lim_{B\to\infty}\sup_n\sum_{d(v)>B}\pi(v)=0,
$$
then every sequence of even targets with $P/\log n\to\infty,\ P/H\to0$ is eventually attainable. Indeed choose $B$ with tail mass less than one half. Then $\operatorname{vol}V\le2Bn$. Also $\max\pi\to0$, since degrees at most a fixed $B'$ have mass $O(B'/n)$ each, while each other vertex has mass at most the total tail. Thus local tightness, infinitude of the limit and all collision estimates follow as before. To guarantee a power of two in the interval under this corollary one may additionally require $H/\log n\to\infty$.

The exact even cycle theorem is checked in Lean as [`exact_degree_even_cycle_window`](../../lean/Erdos64/ExpanderDegreeEvenWindow.lean). Its endpoints are $C\log n$ and $c/\lVert\pi\rVert_2$, quantifying over every even integer between them. The power-cycle corollary and the sequence version assuming only uniform decay of the stationary degree tail remain written derivations. There is no such expansion lower bound or degree-tail control yet for general 2-connected counterexamples.
