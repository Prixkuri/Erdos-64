# Matchings between two cycles covered by finitely many modular lines

[中文原文](eg64-cycle-permutations-covered-by-modular-lines.zh.md) · [Catalogue](../library.en.md#n071) · [Lean scope](../lean.en.md)

> Written result. No complete Lean proof is claimed.

The red and blue cycles each have $n$ vertices numbered by $\mathbb Z/n$ in their forward directions. The graph of the matching consists of the $n$ points $(i,\pi(i))$. Call

$$ A i+B j=C\pmod n,\qquad \gcd(A,B,n)=1 $$

a primitive modular line. It contains exactly $n$ points. The coefficients, constant and modulus may all vary with the graph. In particular every affine formula $j=ai+b$ gives such a line even when $a$ is not a unit modulo $n$.

**Theorem.** For each fixed positive integer $q$ there exist $\epsilon,\eta>0$ and integers $L,N$ with the following property. If $n\ge N$ and the union of $q$ primitive modular lines covers at least $(1-\epsilon)n$ matching edges, the graph has at least $\eta n$ pairwise vertex-disjoint simple cycles of the same power-of-two length at most $L$. Each matching edge may use a different formula independently, with no interval partition on the circle.

## One line and four rows of lattice points

Suppose one line covers at least $\delta n$ matching points for fixed $\delta>0$. Put $s=\gcd(B,n)$, $t=\gcd(A,n)$. The red projection is exactly one residue class modulo $s$, and each occupied red coordinate has $s$ preimages on the line. Blue has the corresponding property for $t$. This follows from solvability of linear congruences and $\gcd(A,s)=\gcd(B,t)=1$. Since matching endpoints are distinct on each side, $s,t\le1/\delta$.

Let $K=\{(u,v)\in\mathbb Z^2:Au+Bv\equiv0\bmod n\}$ and let $\lambda$ be the minimum one-norm of a nonzero vector of $K$. **Given $\delta$, if $\lambda$ exceeds a threshold depending only on $\delta$, the matching edges retained on this line alone suffice for linearly many vertex-disjoint cycles of the same bounded power length.**

First take any sequence with $\lambda\to\infty$ and pass to a subsequence fixing $s,t$. Take admissible translations $P=(s,b_0)$ and $Q=(a_0,t)$ in $K$. Choose a uniform point $U$ on the line. At integer lattice site $(x,y)$ mark whether $U+xP+yQ\bmod n$ is a retained matching point. The marking law is invariant under both lattice shifts and the origin is marked with probability at least $\delta$. Pass to a subsequence on which the joint distributions in all finite lattice windows converge, giving a stationary random marking with the same properties.

In every fixed lattice window the horizontal red and vertical blue paths can be realized without collisions. Red coordinates are $U_R+sx+a_0y$, with adjacent horizontal sites joined by $s$ consecutive red edges. If red paths in distinct rows met in a bounded window, some bounded nonzero integer $k$ would give $a_0 k\equiv d\bmod n$ for a bounded actual red step count $d$. Thus $(d,tk)\in K$, contrary to $\lambda\to\infty$. Bounded red segments within a row embed in order. For different blue columns use $b_0 k\equiv d\bmod n$ and $(sk,d)\in K$. This argument includes interior vertices of segments of lengths $s,t$. The two colors lie on different cycles of the original graph.

**Four rows.** In the stationary marking there exists a fixed $h>0$ such that rows $0,h,2h,3h$ have, with positive probability, a common set of marked columns of positive density on the positive half-line. Fix $M$ so large that every subset of $[1,M]$ of density at least $\delta/2$ contains a four-term arithmetic progression. In one column the expected number of marks in the first $M$ places is at least $\delta M$, so reaching $\delta M/2$ has positive probability. Among finitely many progressions some fixed one is fully marked with positive probability. Vertical stationarity lets its initial row be zero. Apply the pointwise ergodic theorem to the square of horizontal shift, obtaining frequencies on the ergodic components. The expected frequency on even columns of all four sites being marked equals their joint probability at column zero. Thus with positive probability the common marked even columns form a set $X$ of positive asymptotic density on the positive half-line. [Szemerédi's four-term progression theorem](https://www.cs.umd.edu/users/gasarch/TOPICS/vdw/szdensity.pdf) · [Pointwise ergodic theorem](https://www.tamuz.caltech.edu/teaching/ma144a/lectures.pdf#page=71)

Place the horizontal edges in the red layer and vertical edges in the blue layer. Switch layers in one matching step only at marked sites. Travel around the rectangle on rows $0,h$ and columns $x_0,z\in X$ with $x_0<z$. The four switches give base length

$$ B(z)=2s(z-x_0)+2th+4. $$

For any pair of common marked columns $u<v$ strictly inside the top side, move the intervening horizontal red segment to row $2h$ or $3h$, then return to the original row. The red step count stays fixed and we add four switches and two vertical paths. The two increments are

$$ e_1=2th+4,\qquad e_2=4th+4,\qquad d=\gcd(e_1,e_2)=\gcd(2th+4,4). $$

Any such changes on vertex-disjoint column intervals can be made simultaneously. The old top segments are removed. Each interval uses one new horizontal segment and two vertical paths in distinct columns, strictly between the left and right sides of the rectangle. The result always remains one simple cycle.

In fact these four fixed rows realize every sufficiently large multiple $T$ of four. Fix $x_0\in X$, put $F=(T-2th-4)/(2s)+x_0$ and take the largest $z\in X$ not exceeding $F-\sqrt T$. Positive asymptotic density places a point of $X$ eventually in each final interval of fixed positive relative size, so $F-z=o(T)$. The difference $T-B(z)$ tends to infinity and is $o(T)$. It is divisible by $d$ since $d\mid4$, $d\mid(2th+4)$ and $z,x_0$ are both even. All sufficiently large multiples of $d$ are nonnegative integer combinations of $e_1,e_2$. Choose a representative using $e_2/d$ modulo $e_1/d$ and make up the rest with $e_1/d$. Only $o(T)$ terms are needed. There are $\Theta(T)$ common marked columns inside the rectangle. Pairing them consecutively gives enough disjoint intervals to obtain the target length.

**Transfer to finite graphs.** On a positive-probability set of samples there is a power cycle in some finite lattice window. The union over windows, positions, lengths and routes is countable. Thus a fixed finite witness occurs with probability $p>0$. It needs marks at only finitely many switches. In sufficiently late finite graphs at least $pn/2$ distinct origins $U$ realize that witness, with interior vertices protected by the collision checks above. If its length is $D$, a specified original vertex lies in witnesses from at most $D\max(s,t)$ starts, since fixing its position in the witness fixes one projection of $U$. Greedy selection retains at least $pn/(2D^2\max(s,t))$ vertex-disjoint $D$-cycles. If the single-line threshold, length bound and proportion could not be chosen uniformly, choose example $j$ with $\lambda\ge j$ but fewer than $n/j$ disjoint cycles at each power length at most $j$. This contradicts the fixed witness along the subsequence.

## Short integer relations and finitely many neighboring tracks

Suppose the main theorem fails. Choose example $j$ with $n\ge j$, covered fraction at least $1-1/j$ and fewer than $n/j$ disjoint cycles of each power length at most $j$. Assign every covered matching point to one incident line by label. Pass to a subsequence on which each line's assigned fraction converges. Lines of limiting fraction zero together with uncovered positions account for only $o(n)$ points. By the single-line result, pass to a further subsequence where each positive-limit line has a fixed short translation $(u,v)\ne(0,0)$ in its $K$. Neither coordinate is zero since the shortest purely horizontal or vertical translations have lengths $n/t,n/s$ respectively with $s,t$ bounded. We can also fix all the $s,t$ simultaneously.

Choose a uniform root in the original graph, retaining track orientations, colors and the assigned matching line labels. Take a distributional limit of rooted finite balls. Both colors give bi-infinite tracks in the limit. Moving the root by one track step or across a matching edge preserves the law. The degree bound three makes the probability of meeting a discarded matching edge within any fixed root radius tend to zero. Almost surely the limit has no finite power cycle. Indeed, for each fixed power length $D$ the vertices of a maximal disjoint family of $D$-cycles meet every $D$-cycle and number at most $Dn/j$. The probability of meeting a $D$-cycle at bounded distance from the root tends to zero. Take a countable union over distances and lengths.

Now fix a red track in the limit and a line label, using any track vertex as origin. Within a residue class modulo $|u|$ take a vertex with that label as reference when one exists. Any other point with that label at directed red displacement $ku$ from it has blue coordinate relative to the reference partner in the finite graphs of the form

$$ kv+\ell n/s \pmod n,\qquad 0\le\ell<s $$

This follows by subtracting $k(u,v)$ in the line equation. Partners with the same $\ell$ are at bounded blue distance for fixed red positions, with bound depending only on the positions. Thus this residue class reaches at most $s$ blue tracks. More precisely, if $s+1$ partners lay on distinct blue tracks, take their fixed red positions. In finite graphs some pair has blue distance at most $\max_{k,k'}|(k-k')v|$ by the pigeonhole principle. Fix the pair on a subsequence to contradict the limit. Each red track thus has at most $\sum |u|s$ blue neighbors, summing over the positive-limit lines. Interchanging colors bounds the red neighbors of any blue track by $\sum |v|t$.

This contradicts the [finite neighboring tracks corollary for stationary matchings](eg64-zero-density-neighbour-rails.zh.md). Its inputs are oriented bi-infinite tracks, a perfect matching, invariance under three root moves and only finitely many neighboring tracks per track. Under these conditions a match to a different track with positive probability implies a finite power cycle in the local limit with positive probability. Here all matching edges join different colors. This proves the theorem.

The single-line large-$\lambda$ case uses only the edges retained on that line, leaving the rest of the matching entirely unspecified. The short-translation case requires sufficiently high combined coverage by finitely many lines. For instance, two integer tracks joined only at corresponding even positions have every finite simple cycle of length two modulo four. The identity formula alone at density one half does not force a power cycle on these two open tracks. The constants above follow by compactness and have no computed numerical values.
