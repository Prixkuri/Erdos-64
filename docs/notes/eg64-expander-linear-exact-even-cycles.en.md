# Exact even cycle lengths from logarithmic to linear order in 2-connected expanders

[中文原文](eg64-expander-linear-exact-even-cycles.zh.md) · [Catalogue](../library.en.md#n126) · [Lean scope](../lean.en.md)

> Written result. No complete Lean proof is claimed.

**Theorem.** Given a maximum degree bound $D$, an edge expansion lower bound $h>0$, $\eta>0$ and an integer $m_0$, there exist $C,c>0,n_0$ depending only on these parameters with the following property. Let $G$ be a 2-connected simple graph on $n\ge n_0$ vertices, $3\le\delta(G)\le\Delta(G)\le D$. Suppose every vertex set $U$ of at most half the order has at least $h|U|$ outgoing edges and at least $\eta n$ vertices lie on simple cycles of length at most $m_0$. Then

$$\text{every even integer in }[C\log n,cn]\text{ is a simple cycle length of }G.$$

We retain the short-cycle density and local escape conditions of the [earlier exact even-length theorem](eg64-expander-exact-cycles.en.md), raising its upper endpoint from square-root to linear order. The earlier theorem already gave existence of a power cycle. [Another result for decaying expansion](polynomial-expansion-cycles.zh.md) uses a different interval. This proof keeps an expanding subgraph at the tip of a long path and uses random walks only for adjustable prefixes of logarithmic length.

Fix the four parameters. If the theorem fails, take successively $C=j,c=1/j$ and increasing order thresholds to obtain missing even lengths $P$ with $P/\log n\to\infty$ and $P/n\to0$. All subsequences below preserve these conditions. The fixed constants may first be chosen on this subsequence. The resulting contradiction gives the uniform quantifiers of the theorem.

## One tree and four families of short connectors

Let $m=\lceil\max(n^{0.9},\sqrt{nP})\rceil$, so $m=o(n)$ and $P=o(m)$. Take an initial $m$-vertex breadth-first tree $B$ in $G$. Its diameter is $O(\log n)$ since vertex expansion is at least $h/D$. By the [2-connected expander block lemma after deletion](pruning-block-separators.zh.md), take an induced 2-connected subgraph $H$ of $G-B$ with at least $n-O(m)$ vertices, vertex expansion at least some fixed $\alpha>0$ and maximum degree at most $D$. We do not yet need minimum degree three in $H$. For fixed $r$ only $O_{D,r}(m)=o(n)$ vertices of the original graph are within distance $r$ of $G-H$, so deletion preserves the rooted local limit.

There are $\Omega(m)$ disjoint paths between $B,H$. Indeed if a separating set $S$ allowing endpoint deletion has size less than $m/2$, the number of vertices of $H-S$ is still above $n/2$. In $G-S$ take the union of components meeting $B-S$. It has between $m/2$ and $n/2$ vertices and all external neighbors in $S$, so $|S|\ge hm/(2D)$. Menger's theorem and truncation from the last vertex of $B$ to the next first vertex of $H$ give connectors with distinct ends and interiors in $G-(B\cup H)$. The latter region has only $O(m)$ vertices, so $\Omega(m)$ paths have length bounded by a fixed constant. Use only these paths and give unit weight to their tree endpoints.

In a tree of maximum degree at most $D$, total weight $W$ and individual weights at most one, cutting one edge can give two subtrees each of weight $\Omega_D(W)$. At a weighted centroid the heaviest neighboring branch has weight between $(W-1)/D$ and $W/2$. Cut each resulting tree once more to obtain four disjoint connected subtrees $U,V,C_1,C_2$. Their diameters are at most that of $B$. Denote the four sets of connector endpoints in $H$ by $Y_U,Y_V,Y_1,Y_2$, each of size $\Omega(m)$ and pairwise disjoint.

## Two short paths from prescribed endpoint sets with many adjustments

On $H$ use the symmetric lazy chain traversing each incident edge with probability $1/(2D)$ and holding otherwise. Let $N=|H|$ and write $K$ for the transition matrix. By fixed vertex expansion, the degree bound and Cheeger's inequality, choose $L=\lceil c_0\log n\rceil$ so that for $t\ge L$

$$1/(2N)\le K^t(v,w)\le2/N.$$

Take a uniform-root local limit along a subsequence. It is almost surely infinite and of minimum degree at least three, and with positive probability contains a bounded cycle. All these properties transfer from $G$. Almost surely no set of at most one vertex can separate a nonempty finite component, since any such finite witness could be reproduced in the 2-connected $H$. The uniform spectral gap of $H$ gives a uniform exponential heat kernel bound in the infinite graph. Thus both [local escape arcs and the two-cut case](eg64-expander-escape-arcs.en.md) and [stationary walk window counts from the earlier theorem](eg64-expander-exact-cycles.en.md) apply. We use the following consequence.

Fix $M$, a finite set of positive integer increments $S\subseteq[1,M]$ and $b>0$ with $\gcd S=1$ or $2$. In a stationary walk of length $T\to\infty$ with $T=o(\sqrt n)$, observe a central interval occupying a fixed positive fraction of its duration. With probability arbitrarily close to one, simultaneously for every $s\in S$ at least $bT$ switch sites remain there, allowing a decrease in $b$ after greedily selecting disjoint pieces over the finitely many types. Each piece has at most $M$ edges, the walk takes its shorter path and switching adds $s$. The traces before and after this segment are disjoint and avoid the entire piece apart from their respective contacts. Thus the short paths survive loop erasure. The window estimate needs only length $o(\sqrt n)$ and an observation interval growing in length away from both ends. The earlier proof first controls variance by the spectral gap for a fixed window, then uses the distant intersection bound $O(T^2/n+(k+1)\rho^k)$ to extend to the entire walk. The local positive increments and success probabilities are fixed on the subsequence. Random escape here requires more than two deterministic rays.

For any given fixed $A>0$ we now find two disjoint simple paths $R_i$ in $H$ from $Y_U$ to $Y_i$, each of length $O_A(\log n)$. On each path there are at least $A\log n$ independently usable sites for every $s\in S$, and the paths together with all their alternative pieces are disjoint from one another.

Independently for each $i$ sample a conditional walk bridge of length $T_*=b_0 L$ for a sufficiently large fixed integer $b_0$. First draw independent uniform endpoints in $Y_U,Y_i$ and then draw a Markov bridge between them. For fixed endpoints $z,w$, the middle segment $[L,T_*-L]$ has trajectory density relative to a uniform stationary walk of that length given by

$$\frac{N K^L(z,u)K^L(v,w)}{K^{T_*}(z,w)}\le8,$$

where $u,v$ are the ends of the middle segment. Observe the middle third of $[3L,T_*-3L]$. Taking fixed $b_0\ge12$ large enough gives more than $A\log n$ disjoint successful sites of each kind with probability greater than $0.99$. The short paths have length at most $M$, so for large $n$ each lies in time interval $[2L,T_*-2L]$. It remains to check that the first and last $L$ steps do not erase the successes.

Fix the bridge endpoints. For $t\le L$, $2L\le j\le T_*-L$ and any $u,v$,

$$\Pr(X_t=u,X_j=v\mid z,w)
=\frac{K^t(z,u)K^{j-t}(u,v)K^{T_*-j}(v,w)}{K^{T_*}(z,w)}
\le 8 K^t(z,u)/N.$$

Thus the first segment hits the $2M$-neighborhood of the trace on $[2L,T_*-L]$ with probability $O_{D,M}(T_*^2/N)=o(1)$, and similarly in reverse at the end. For the initial and final segments, the intervening gap of at least $L$ steps permits mixing. Conditional on $z,w$ their joint trajectory law has density at most four relative to independent $L$-step walks from $z,w$, reading the last segment backwards. With uniform random endpoints, at each time in either independent segment the maximum point mass is at most $1/\min|Y_j|=O(1/m)$ by double stochasticity. Thus the probability that the two ends come within $2M$ is $O_{D,M}(L^2/m)=o(1)$. The three estimates ensure each success in the middle observation interval still separates the past and future of the full walk, and its alternative piece still avoids both added segments. Loop erasure of the entire walk preserves these sites.

The two independent conditional bridges also stay farther than $2M$ apart with probability $1-o(1)$. Indeed at any time $t$ of one bridge, at least one of $t,T_*-t$ is at least $L$. If it is the latter, conditional on $z,w$ the time-$t$ distribution is bounded by $4K^t(z,\cdot)$. Averaging over uniform $z$ bounds every point mass by $O(1/m)$. Use time reversal in the other case. Sum over $O(T_*^2)$ pairs of times between the bridges. Hence there is a realization satisfying all requirements. Take the short choices and freeze every vertex of the two paths and all alternative pieces. They occupy $O_A(\log n)$ vertices of $H$. Extend their ends by their own short connectors to $U,C_i$.

## Maintaining a large expanding core at the tip of the long path

All counts refer to the same initial expander $H$. Let $Z$ be the increasing set of forcibly deleted vertices. After every forced deletion prune repeatedly as follows. From the current graph remove any nonempty set $E_0$ of size at most $N/4$ with fewer than $\alpha|E_0|/2$ edges to its current complement, until none exists. Write $W$ for the union of all freely removed sets. Forcibly delete only surviving vertices so $Z,W$ are disjoint. As long as only $o(n)$ vertices have been forcibly deleted, after each round the remaining graph $H'$ is connected with diameter $O(\log n)$ and

$$|W|\le 2D |Z|/\alpha.$$

Indeed for $|W|\le N/2$, original expansion and the outgoing edge counts at the moments of deletion give $\alpha |W|\le D|Z|+\alpha|W|/2$. Each new batch has at most $N/4$ vertices, so by induction using the previous bound the size can never first exceed $N/2$. Every set of at most $N/4$ surviving vertices has edge expansion at least $\alpha/2$. Larger sets of at most half the remaining graph lose at most $D(|Z|+|W|)=o(n)$ original outgoing edges. Thus expansion is uniformly positive after every round. The remaining graphs are nested and the expansion constant is not halved successively from round to round.

First forcibly delete the frozen sets of the two short paths and prune. For $i=1,2$, choose a fresh short connector from $C_i$ with endpoint $x\in Y_i$ still in the current core. Join the old and new contacts inside the tree $C_i$ to give an adjustable branch from $U$ to $x$. The third branch starts directly via a fresh connector from $U$ and needs no adjustment sites. Complete the three branches successively, excluding all used corridors from further selection. Enough ports survive at each step since total forced deletions below are $O(P+\log n)=o(m)$ and free deletions also total $o(m)$.

The current branch meets the core only at its tip $x$. Forcibly delete $x$ and prune. Inside the previous core follow a shortest path from $x$ to the new core, stopping upon first entry. The length is at least one and at most the old diameter $O(\log n)$. The interior lies among the vertices just deleted, so extension keeps the branch simple and meeting the new core only at its new tip. This operation needs no prescribed far end of the long segment. After stopping, join the tip by a shortest path in the current core to a surviving unused vertex of $Y_V$ and take its own corridor to $V$. This adds at most $O(\log n)$ steps. Forcibly delete all remaining core vertices of this segment and prune before constructing the next branch. The forced count is at most the total short-choice length of the three branches plus the frozen set size and a constant, confirming the budget. Equivalently start the induction with a budget $5P+O_A(\log n)$, which the stopping rule below never exhausts.

Take $J=\lceil c_1\log n\rceil$ bounding each extension into the new core, the final connection from the core to $V$ and the diameter of each of $U,V,C_1,C_2$. The constant $c_1$ depends only on the initial expansion, degree bound and connector length bound, independently of $A,b_0$. In the preceding section choose $A$ in advance so $A\log n\ge30J$. Count each branch's short-choice length from the $U$ end and connect to $V$ as above when first reaching $P/2-10J$. Before the successive extensions it has length $O_A(\log n)$, strictly below this threshold since $P/\log n\to\infty$. The completed branches thus have short-choice lengths $l_i$ between $P/2-10J$ and $P/2-8J$.

Each branch meets $U,V$ only at its ends and the branches are pairwise disjoint outside the trees. Root $U,V$ arbitrarily. Let $u_i,v_i$ be the depths of the contacts of branch $i$ in the two trees. Color the three numbers $l_i+u_i+v_i$ by parity and take two of the same color. Join the corresponding contacts by the unique paths in the two trees. The result is a simple even cycle since a tree distance has the parity of the sum of endpoint depths. Its base length $l$ satisfies

$$P-20J\le l\le P-14J.$$

At least one of the two branches has all the increments. The deficit $P-l$ is even, tends to infinity and is at most $20J$. Since $\gcd S\in\{1,2\}$, nonnegative sums of increments cover all sufficiently large even numbers. Each increment is at least one, so we need at most $20J$ copies. Switch according to the representation. The pieces are disjoint and the long tails avoid them, so we obtain a simple cycle of length exactly $P$, a contradiction.

## All even lengths after deletion and packings of prescribed lengths

**Corollary.** With the four parameters fixed there exist $\varepsilon,C,c>0$ and $n_0$ such that every graph of order $n\ge n_0$ satisfying the hypotheses retains a simple cycle of every even length in $[C\log n,cn]$ after arbitrary deletion of at most $\varepsilon n$ vertices.

Otherwise take successively $\varepsilon=c=1/j,\ C=j$ and increasing order thresholds. There is a sequence of violations with a forbidden set $F$ of size $o(n)$ and a missing even length $P$ in the remaining graph satisfying $P/\log n\to\infty,\ P/n\to0$. By the 2-connected expander block lemma after deletion, take an induced 2-connected subgraph $G_0$ of $G-F$ of order $n'=n-o(n)$ with fixed positive lower expansion bound and maximum degree at most $D$. For each fixed $r$ the fraction of vertices of $G$ within distance $r$ of $V(G)\setminus V(G_0)$ tends to zero. Thus $G_0$ and $G$ have the same uniform-root local limit. Now choose the breadth-first tree and the second disjoint expander block $H$ entirely within $G_0$. Only the limit graph needed minimum degree three and short-cycle density, both still valid. All other steps use only 2-connectivity, the degree bound and uniform expansion of $G_0$. Since $P/\log n'\to\infty,\ P/n'\to0$, the same construction finds a cycle of length $P$ in $G_0$, a contradiction.

In particular for any prescribed even $P\in[C\log n,cn]$ the original graph has at least $\lfloor\varepsilon n/P\rfloor+1$ vertex-disjoint $P$-cycles. Add each chosen cycle to the forbidden set. Before choosing the last one we have forbidden at most $\varepsilon n$ vertices. More generally for any sequence of even lengths $P_1,\ldots,P_k$ in this interval with $\sum_{i<k}P_i\le\varepsilon n$, successively choose disjoint simple cycles of those lengths.

This is a written proof. The general expander theorem of Friedman and Krivelevich gives bounded additive error from logarithmic to linear order. The adjusters of Liu and Montgomery generate exact lengths by local path choices. Here probability is used only to sample short prefixes, with the long segments and final error controlled by nested remaining graphs. [Friedman–Krivelevich, Theorem 1](https://arxiv.org/abs/1912.11011) · [Liu–Montgomery, §4](https://arxiv.org/abs/2010.15802)
