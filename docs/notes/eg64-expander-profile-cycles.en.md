# Expansion decaying with set size and exact even cycle lengths

[中文原文](eg64-expander-profile-cycles.zh.md) · [Catalogue](../library.en.md#n127) · [Lean scope](../lean.en.md)

> The principal statement is proved in Lean. Check extensions separately.

Lean proves the [logarithmic](../../lean/Erdos64/ExpanderProfileEvenWindow.lean#L308) and [power-law $d>4$](../../lean/Erdos64/ExpanderProfileEvenWindow.lean#L224) intervals and their [power-cycle corollaries](../../lean/Erdos64/ExpanderProfilePowerCycles.lean#L85). In the four-dimensional critical case only [some estimates](../../lean/Erdos64/ExpanderCriticalProfile.lean#L304) are formalized. The critical interval and the recursive sparse-cut conclusions still depend on written derivations.

**Theorem.** Fix $D,\kappa>0,\ a\ge0,\ \eta>0,\ m_0\ge3$, with $D,m_0$ integers. Let $G$ be a finite simple 2-connected graph on $n$ vertices with $3\le\delta(G)\le\Delta(G)\le D$, and assume every set $S$ of size $1\le |S|\le n/2$ satisfies
$$
 |\partial_G S|\ \ge\ \frac{\kappa |S|}{(\log(2|S|))^a},                       \tag{1}
$$
where $\partial_G S$ consists of the edges crossing the cut of $S$. If at least $\eta n$ vertices lie on cycles of length at most $m_0$, there exist $C,c>0$ depending only on the fixed parameters such that for all sufficiently large orders every even number in
$$
 [C(\log(2n))^{2a+1},\ c\sqrt n]
$$
is a simple cycle length. By the short-cycle packing theorem of the fixed-girth paper, $\eta,m_0$ can be absolute constants under the hypothesis of no power cycles. Hence every sufficiently large 2-connected graph as above contains a power cycle without a separate short-cycle density assumption. [Short-cycle packing theorem](https://doi.org/10.5281/zenodo.24635956)

## Transition probability bounds directly from the cut condition

Move along each incident edge with probability $1/(2D)$ and hold otherwise. The transition matrix $K$ is symmetric with spectrum in $[0,1]$. In counting measure put $\mathcal E(f)=\langle f,(I-K)f\rangle=(2D)^{-1}\sum_{uv\in E}(f(u)-f(v))^2$. For nonnegative $g$ with support of size at most $k\le n/2$, integrate over the superlevel sets of $g^2$ and apply (1) to get
$$
 \sum_{uv\in E}|g^2(u)-g^2(v)|
 \ \ge\ \frac{\kappa}{(\log(2k))^a}\|g\|_2^2.
$$
The left side is at most $\big(\sum_{uv\in E}(g(u)-g(v))^2\big)^{1/2}\sqrt{2D}\|g\|_2$. Thus
$$
 \mathcal E(g)\ \ge\ \frac{\kappa^2}{4D^2(\log(2k))^{2a}}\,\|g\|_2^2.       \tag{2}
$$
For a general centered $f$ let $b$ be a median and apply (2) separately to $(f-b)_+$ and $(b-f)_+$. The sum of their energies is at most $\mathcal E(f)$ and $\|f-b\|_2^2\ge\|f\|_2^2$. Thus the global spectral gap satisfies $\gamma_n\ge c_1(\log(2n))^{-2a}$. By the operator norm bound,
$$
 |K^t(x,y)-1/n|\le(1-\gamma_n)^t .
$$
Choose an integer $L=O_{D,\kappa,a}((\log(2n))^{2a+1})$ such that $|nK^t(x,y)-1|\le1/3$ whenever $t\ge L$. Below we can use $L=\lceil C_1(\log(2n))^{2a+1}\rceil$ with $C_1$ sufficiently large.

We must also control intersections of two walks before mixing. Fix $x$, write $f_t=K^t(x,\cdot)$ and let $u_t=\|f_t\|_2^2$, which is nonincreasing. When $u_t\ge 8/n$ set $g=(f_t-u_t/4)_+$. Since $\|f_t\|_1=1$, the support of $g$ has size at most $4/u_t\le n/2$, and
$$
 \|f_t-g\|_2^2\le (u_t/4)\|f_t\|_1=u_t/4,\qquad
 \|g\|_2^2\ge u_t/4.
$$
Truncation does not increase energy. Also $I-K^2\succeq I-K$, so
$$
 u_t-u_{t+1}\ \ge\ \mathcal E(f_t)\ \ge\
 \frac{c_2u_t}{(\log(8/u_t))^{2a}}.                                   \tag{3}
$$
Before $u_t$ first falls below $8/n$, $z_t=\log(8/u_t)$ satisfies $z_{t+1}-z_t\ge c_2/z_t^{2a}$. Convexity gives $z_{t+1}^{2a+1}-z_t^{2a+1}\ge (2a+1)c_2$. After crossing the threshold we always have $u_t\le8/n$. Apply the estimate at time $\lfloor t/2\rfloor$ and use Cauchy–Schwarz and the norm bound one for $K$ for the even and odd steps to obtain
$$
 0\le K^t(x,y)\le \frac8n+F(t),\qquad
 F(t)=C_2\exp\big(-c_3(t+1)^{1/(2a+1)}\big).                         \tag{4}
$$
All constants are independent of $n$. Formula (4) bounds the uncentered probability. The upper and lower bounds by constant multiples of $1/n$ needed for sampling conditional bridges come from the global mixing estimate above. Since $\sum_{t\ge0}(t+1)F(t)<\infty$, two independent walks in the local limit have finite expected trace intersection size. Starting at distance at least $R$ from a finite set $A$, the hitting probability in the limit is at most $|A|\sum_{t\ge R}F(t)$, tending to zero as $R$ grows. These are the two bounds required in the escape port proof. [Escaping ports and rooted paths](eg64-expander-escape-arcs.en.md)

## Variance of local events and complete adjustment sites

Take a subsequence of violations of increasing order with even targets $P$, first assuming $P/L\to\infty,\ P/\sqrt n\to0$. Local convergence, absence of finite shores separated by a single vertex and the gcd argument do not require a constant global spectral gap. Taking finite-step limits in (4) gives a fixed finite set $S$ and positive numbers $\mu_s$ as in the original proof. [Local graph limits and increments](eg64-expander-exact-cycles.en.md)

Fix an adjustment event of bounded radius and duration. Write $w=2k+M+O(1)$ for its window width and count occurrences on a deterministic interval of length $t_0$. At most $O(wt_0)$ pairs of indicators overlap. For disjoint windows separated by $j$ steps, conditioning on the facing endpoints gives absolute covariance at most $(1-\gamma_n)^j$. Indeed it is an inner product via $K^j$ of two centered conditional expectations with norms at most one under the uniform stationary measure. Thus
$$
 \operatorname{Var}(\text{window count})
      \le C t_0(w+\gamma_n^{-1})
      =O_{k,M,D,\kappa,a}\big(t_0(1+(\log(2n))^{2a})\big).              \tag{5}
$$
For $t_0$ a fixed positive fraction of $P$ the right side is $o(t_0^2)$. Counts of all types of windows retain positive density with high probability even as $\gamma_n$ tends to zero.

Extend a fixed window to the full $N=K_0P$ steps, with $K_0$ fixed along the subsequence. Given a specific short path traversal, the two outward traces from its ends are independent. The chance their tails meet at times $b,c$ is $K^{b+c}(u,v)$. A union bound for $\max(b,c)>k$ gives
$$
 O\big((N+1)^2/n\big)+\sum_{t>k}(t+1)F(t).
$$
Likewise the probability of hitting a fixed bounded piece after time $k$ is at most $|A|\bigl(O((N+1)/n)+\sum_{t>k}F(t)\bigr)$, where $A$ is its vertex set. First choose fixed $k$ so both series tails are sufficiently small, then increase $n$ along the subsequence. Together with (5) this gives positive density of full successes on both the early and late observation intervals of the original argument. Their starts are distinct throughout and can be greedily spaced at a fixed graph distance. Late successes ensure the loop erasure reaches the required length.

After the corresponding bounded stopping times take $L$ further steps before sampling final bridges. Subsequent collision estimates use only $N^2/n=o(1)$, $L=o(P)$ and the first mixing bound. The trimming and length adjustment errors are still $O(L)$. Thus $P$ is attainable. Were there no uniform $C,c$ in the theorem, taking $C=j,c=1/j$ and increasing orders would give the violations above, a contradiction. [Full proof of sampling bridges after the mixing delay](eg64-expander-walk-closing.en.md)

## Power-law isoperimetry in dimension greater than four

**Corollary.** Retain finite simple 2-connectivity, $3\le\delta(G)\le\Delta(G)\le D$ and positive density of bounded-length cycles. Suppose there are fixed $d>4,\kappa>0$ such that every $1\le |S|\le n/2$ satisfies
$$
 |\partial_G S|\ge\kappa |S|^{1-1/d},
$$
Then for $C,c>0$ depending only on the fixed parameters and sufficiently large orders every even number in $[C n^{2/d},c\sqrt n]$ is a simple cycle length.

Repeating the superlevel estimate for a nonnegative function with support of size at most $k\le n/2$ gives
$$
 \mathcal E(g)\ge \frac{\kappa^2}{4D^2}k^{-2/d}\|g\|_2^2.
$$
Again let $f_t=K^t(x,\cdot)$ and $u_t=\|f_t\|_2^2$. For $u_t\ge8/n$ truncate to $g=(f_t-u_t/4)_+$. Since $|\operatorname{supp}g|\le4/u_t$ and $\|g\|_2^2\ge u_t/4$,
$$
 u_t-u_{t+1}\ge c_4u_t^{1+2/d}.
$$
Decrease $c_4$ so $c_4u_t^{2/d}<1$. By $(1-z)^{-2/d}\ge1+(2/d)z$ we have $u_{t+1}^{-2/d}-u_t^{-2/d}\ge2c_4/d$ until crossing the threshold, after which $u_t\le8/n$. Split the steps in two and apply Cauchy–Schwarz again to get
$$
 0\le K^t(x,y)\le 8/n+C_3(1+t)^{-d/2}.
$$
The condition $d>4$ is precisely what makes $\sum_{t\ge0}(t+1)(1+t)^{-d/2}$ converge as required by this proof. Thus escape and trace intersections in the local limit and collisions outside a fixed window in finite graphs all obey the preceding summation estimates.

Take $t_0=\lceil n^{2/d}\rceil$. The recurrence gives $u_{t_0}\le C_4/n$ for all $x$, so with $\Pi$ the orthogonal projection onto constants, $\|(K^{t_0}-\Pi)\mathbf1_{\{x\}}\|_2^2\le C_4/n$. On the other hand median decomposition gives global spectral gap $\gamma_n\ge c_5 n^{-2/d}$. Walk $t_0$ steps at each end, then use the spectral gap on the mean-zero subspace.
$$
 |K^{2t_0+r}(x,y)-1/n|
 \le (C_4/n)(1-\gamma_n)^r .
$$
Hence $r=\lceil c_5^{-1}\log(3\max\{1,C_4\})\,n^{2/d}\rceil$ suffices for $|nK^t(x,y)-1|\le1/3$ for all $t\ge L=2t_0+r=O(n^{2/d})$. Obtaining a prefactor $1/n$ first from the diagonal heat kernel removes the extra $\log n$ from the mixing bound.

Window count variance is still at most $O(t_0'(w+n^{2/d}))$, where $t_0'$ is the observation interval length and $w$ the fixed window width. Along a subsequence with $P/n^{2/d}\to\infty,\ P/\sqrt n\to0$ both observation intervals concentrate enough. We have $N=K_0P$ giving $N^2/n=o(1)$ and $L=o(P)$. All the stopping-time closure and length adjustment estimates still hold. Finally take $C=j,c=1/j$ for a contradiction, giving the stated uniform range. Since $2/d<1/2$ the interval eventually contains a power of two. The short-cycle packing theorem again supplies the required positive density in any hypothetical counterexample.

## A logarithmic improvement at the four-dimensional critical exponent

Keep 2-connectivity, minimum degree at least three, maximum degree at most a fixed $D$ and a positive proportion of vertices on cycles of bounded length. Let $b>1/4$ and suppose all sets of size $1\le s=|S|\le n/2$ satisfy
$$
 |\partial S|\ge \kappa s^{3/4}\bigl(\log(2s)\bigr)^b .
$$
Then every even number in $[C\sqrt n/(\log(2n))^{2b},c\sqrt n]$ is a simple cycle length with constants depending only on the fixed parameters. We check the summation at the critical exponent.

The function $s^{-1/4}(\log(2s))^b$ eventually decreases and has a positive lower bound on every bounded interval of positive integers. Its infimum on $1\le s\le k$ is therefore at least a fixed positive multiple of its value at $k$. The superlevel estimate and the same truncation give, when $u_t\ge8/n$,
$$
 u_t-u_{t+1}\ge c\,u_t^{3/2}\bigl(\log(8/u_t)\bigr)^{2b}.
$$
For $2^{-j-1}<u_t\le2^{-j}$ the decrease per step is at least $c'2^{-3j/2}(j+1)^{2b}$. Before first dropping to $8/n$ this level lasts at most $1+C2^{j/2}(j+1)^{-2b}$ steps. The total time through level $j$ is also at most $C'2^{j/2}(j+1)^{-2b}$ because the exponential factor ultimately gives growth by a fixed ratio, and the initial finite terms can be absorbed in the constant. Taking the largest $j$ for which this bound is at most $t$ gives
$$
 u_t\le 8/n+C(1+t)^{-2}\bigl(\log(2+t)\bigr)^{-4b}.
$$
For the inversion the largest $j$ satisfies $j+1\asymp\log(2+t)$ and $2^{j/2}\asymp t(j+1)^{2b}$. The case after passing the threshold is covered by $8/n$. Splitting time in half gives the same form of upper bound for $K^t(x,y)$. Its time tail remains summable after multiplication by $t+1$ precisely because $4b>1$.

For a general centered function use median decomposition and apply the energy lower bound to the two nonnegative parts supported on at most half the graph each. This gives $\gamma_n\ge c n^{-1/2}(\log(2n))^{2b}$. The level estimate also gives $u_{t_0}=O(1/n)$ for $t_0=\lceil C\sqrt n/(\log(2n))^{2b}\rceil$. Take $t_0$ steps at each end and then $O(\gamma_n^{-1})$ steps of centered spectral contraction to obtain relative mixing time $L=O(\sqrt n/(\log(2n))^{2b})$. Fixed-window variance, intersection of the two tails and stopping-time closure proceed as in the last section. All three estimates apply when $P/L\to\infty,\ P/\sqrt n\to0$, giving the stated interval by contradiction.

In particular, given a sequence of 2-connected power-cycle counterexamples of growing order, fixed maximum degree and minimum degree at least three, for each fixed $b>1/4$ take in each graph a nonempty smaller side $S_n$ minimizing the ratio below. Then
$$
 |S_n|\longrightarrow\infty,\qquad
 \frac{|\partial S_n|}{|S_n|^{3/4}(\log(2|S_n|))^b}\longrightarrow0 .
$$
Otherwise some subsequence has a uniform positive lower bound, while short-cycle packing supplies the cycle density and the ratio of the interval endpoints tends to infinity. The smaller sides grow since each nonempty proper set in a connected graph has at least one outgoing edge. This controls the boundary relative to the smaller side without ensuring the side occupies a positive fraction of the whole graph.

## Consequences for recursive sparse-cut decomposition

Fix $D,\kappa,a$. Suppose a 2-connected host of minimum degree at least three and maximum degree at most $D$ has an induced subgraph of order $m$ satisfying (1). There exist $\varepsilon>0,m_1$ such that if $m\ge m_1$ and at most $\varepsilon m$ edges lead outside the subgraph, the host has a power cycle. Repeat the sparse boundary argument. Along a sequence of violations with $o(m)$ external cut endpoints, bounded neighborhoods of a uniform root agree with the 2-connected host with probability tending to one. Attach copies of a fixed counterexample at the deficient vertices to transfer the linear short-cycle packing. Use (2)–(5) for internal mixing and tail collisions. [Sparse boundaries and restoring degrees](eg64-expander-sparse-islands.en.md)

Now take $a>1$. Starting with the host repeatedly split a current part at a cut violating (1), until every nonempty terminal part satisfies (1) for its own internal boundary. When the smaller side has $s$ vertices, charge the number of removed edges equally to those vertices. Each pays at most $\kappa/(\log(2s))^a$. Between successive charges to the same vertex the smaller side containing it at least halves in size. Thus a vertex is charged at most once at each scale $[2^j,2^{j+1})$. Put
$$
 C_a=(\log2)^{-a}\sum_{j\ge0}(j+1)^{-a},\qquad
 \tau_a(T)=(\log2)^{-a}\sum_{j\ge \lfloor\log_2 T\rfloor}(j+1)^{-a}.
$$
Let $n_s$ count all vertices in terminal parts of order less than $T$. Steps with smaller side size $s<T$ charge only vertices eventually in small parts. Summing the other steps over scales, the total number $q$ of removed edges satisfies
$$
 q\le \kappa C_a n_s+\kappa\tau_a(T)n,\qquad \tau_a(T)\longrightarrow0. \tag{6}
$$
In a host without power cycles, if $T\ge m_1$, each terminal part of order at least $T$ must have more than $\varepsilon$ times its order in external edges. All terminal boundaries sum to at most $2q$. Choose fixed $T\ge m_1$ large enough that $2\kappa\tau_a(T)\le\varepsilon/2$. By (6),
$$
 n_s\ \ge\ \frac{\varepsilon}{2(\varepsilon+2\kappa C_a)}\,n .
$$
Thus for a fixed degree bound $D$, constant $\kappa>0$ and exponent $a>1$, any such decomposition leaves a positive proportion of vertices in uniformly bounded terminal parts. This fraction and the order bound may depend on the fixed parameters. The result still allows graphs composed of many small parts.
