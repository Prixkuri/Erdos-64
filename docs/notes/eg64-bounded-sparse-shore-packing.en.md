# Linearly many disjoint bounded sets with sparse boundary in 2-connected counterexamples

[中文原文](eg64-bounded-sparse-shore-packing.zh.md) · [Catalogue](../library.en.md#n043) · [Lean scope](../lean.en.md)

> Written result. No complete Lean proof is claimed.

**Theorem.** Fix a maximum degree bound $D$, a real $b>1/4$ and any $\varepsilon>0$. There exist integers $M,n_0$ and a constant $c>0$ such that every finite simple 2-connected graph $G$ on $n\ge n_0$ vertices, of minimum degree at least three and maximum degree at most $D$, without a simple cycle of power-of-two length, has at least $cn$ pairwise vertex-disjoint nonempty connected sets $S$ each satisfying
$$
 |S|\le M,\qquad
 |\partial_G S|\le\varepsilon |S|^{3/4}\bigl(\log(2|S|)\bigr)^b.
$$

The boundary is measured in the original graph $G$. The parameters $M,c,n_0$ can depend on $D,b,\varepsilon$. In particular one can prescribe a lower bound $m$ and first shrink $\varepsilon$ to make every chosen set have more than $m$ vertices. A nonempty proper set has at least one outgoing edge and $M$ is independent of the graph order.

An earlier linear packing for the same graph class bounds the original boundary by $\varepsilon |S|^{11/12}$. The exponent here drops to $3/4$ with the displayed logarithmic factor, covering in particular all fixed pure powers $3/4<p<11/12$. See [the earlier linear packing](linear-bounded-theta-packing.zh.md).

**Sparse boundary is incompatible with internal expansion.** First record a consequence of the [critical isoperimetric proof](eg64-expander-profile-cycles.zh.md) and the [sparse-cut proof](eg64-expander-sparse-islands.zh.md). Suppose induced subgraphs $H_i=G_i[S_i]$ of a sequence of parent graphs as above have $s_i=|S_i|\to\infty$ and outer boundary $o(s_i)$. They cannot also satisfy
$$
 |\partial_{H_i}A|\ge\lambda |A|^{3/4}(\log(2|A|))^b
 \qquad (1\le |A|\le s_i/2)
$$
for a fixed $\lambda>0$. Indeed with a uniform root, boundary endpoints and their neighborhoods of any fixed radius occupy only $o(s_i)$ vertices. Local limits retain minimum degree three and the absence of finite shores separated by a single vertex. Attach a copy of a fixed parent graph without power-of-two cycles at each deficient vertex of $H_i$, then use Theorem B to transfer a positive density of short cycles back to $H_i$. The internal heat-kernel estimates, time-tail summation and mixing use only the internal isoperimetric inequality and the degree bound. This realizes in $H_i$ powers of two whose ratios to $\sqrt{s_i}/(\log(2s_i))^{2b}$ tend to infinity and whose ratios to $\sqrt{s_i}$ tend to zero. For example, round $\sqrt{s_i}/(\log(2s_i))^b$ up to the next power of two. This is a contradiction.

**A violating set of minimum size.** Fix $K\ge2$ large enough that $q=3/4+b/\log K<1$ and put
$$
 f(s)=s^{3/4}(\log(Ks))^b \qquad(s\ge1).
$$

This agrees with $s^{3/4}(\log(2s))^b$ up to constant factors depending on $K,b$. For $t\ge1$ we have $f(ts)\le t^q f(s)$ since $d\log f(s)/d\log s\le q$. For $y\ge x\ge1$ write $t=y/x$ to obtain
$$
 f(x+y)-f(y)\le ((1+1/t)^q-1) f(y)
                 \le ((t+1)^q-t^q) f(x)
                 \le (2^q-1) f(x).
$$

The last step uses $0<q<1$. Thus $f(x)+f(y)-f(x+y)\ge(2-2^q)f(x)$. Fix $\kappa>0$ small enough that $2\kappa f(s)\le\varepsilon s^{3/4}(\log(2s))^b$ always holds.

Suppose the theorem fails. Successively choose $M=j,\ c=j^{-4},\ n_0\ge j^2$ and a violating graph $G_j$ of order $n$. Take a maximal family of pairwise disjoint connected sets of order at most $j$ satisfying the required original boundary bound. There are fewer than $n/j^4$ members, so their union $W$ satisfies $|W|<n/j^3$. For any nonempty vertex set $T$ put
$$
 F(T)=|\partial_G T|+j^2|T\cap W|-\mu |T|,\qquad
 \mu=j^2|W|/n<1/j.
$$

The whole graph has $F(V)=0$. Among nonempty sets with $F(S)<\kappa f(|S|)$ choose one of minimum size $s=|S|$. For any nontrivial partition $S=A\sqcup B$, minimality, additivity of the vertex weights and the preceding bound give
$$
 2e_G(A,B)=F(A)+F(B)-F(S)
 >\kappa(f(|A|)+f(|B|)-f(s))
 \ge \kappa(2-2^q) f(\min(|A|,|B|)).
$$

Thus $G[S]$ is connected and satisfies a uniform internal critical isoperimetric inequality. Its external boundary satisfies
$$
 |\partial_G S|<\kappa f(s)+\mu s .
$$

If $s\to\infty$ along a subsequence then $f(s)=o(s)$ and $\mu\to0$, contradicting the sparse-boundary consequence above. Hence $s$ is bounded along the violating sequence. For sufficiently large $j$ we must have $S\cap W=\varnothing$ since a single intersection contributes $j^2$ to $F(S)$, more than the bounded $\kappa f(s)+\mu s$ can offset. Now $s\le j$ and $\mu s\le\kappa f(s)$, so $S$ meets the required boundary bound. Adding it to the family contradicts maximality. ∎

The conclusion controls every outgoing edge of each set in the original graph. Many such sets may still be joined through only a few ports. The proof supplies no simple power-of-two cycle passing through them.

## Packing inside any shore of vanishing relative boundary

Let $G_j$ be bounded-degree 2-connected counterexamples as above and let $Y_j\subseteq V(G_j)$ with $|Y_j|\to\infty$ and $|\partial_{G_j}Y_j|=o(|Y_j|)$. For fixed $b>1/4$ and $\varepsilon>0$, each sufficiently late $Y_j$ contains at least $c|Y_j|$ vertex-disjoint connected sets $S$ with $|S|\le M$ and $|\partial_{G_j}S|\le\varepsilon |S|^{3/4}(\log(2|S|))^b$. The shore $Y_j$ need not be connected. The constants $c>0,M<\infty$ can be uniform over the sequence. In fact there are $c,M,N,\tau>0$ depending only on $D,b,\varepsilon$ for which $|Y|\ge N$ and $|\partial_GY|\le\tau|Y|$ suffice.

If this uniform version fails, at step $j$ take $M=j,c=j^{-4},N=j^2,\tau=1/j$. Again take a maximal family, now restricted to subsets of $Y=Y_j$. Its union satisfies $|W|<|Y|/j^3$. In the earlier definition of $F(T)$ use

$$\mu=(|\partial_GY|+j^2|W|)/|Y|\le2/j,$$

and minimize the order of a violating nonempty $T\subseteq Y$. Again $F(Y)=0$. For each partition of the minimal $S$ the two parts lie in $Y$ and the difference identity is unchanged. If $|S|\to\infty$ we again have $|\partial_G S|=o(|S|)$ in the original graph alongside uniform internal isoperimetry, a contradiction. If $|S|$ is bounded, it is disjoint from $W$ and augments the family inside $Y$. The proof still measures the small sets' boundaries in all of $G$.

**Local limits.** In any rooted local weak limit of the counterexamples above, almost surely for every $b>1/4$,
$$\inf_{\varnothing\ne S\text{ finite and connected}}\frac{|\partial S|}{|S|^{3/4}(\log(2|S|))^b}=0.$$

Indeed suppose for a fixed $b$ that the infimum is at least $a>0$ with positive probability. This is a measurable event $A$ invariant under rerooting in the same component. Approximate $A$ in measure by finite rooted-ball events. Increase the radius sufficiently slowly with $j$ and take $Y_j$ to be the vertices satisfying the corresponding rooted-ball event. Then $|Y_j|/|G_j|\to\Pr(A)>0$, and for any fixed rooted-ball event $E$ the probability that a uniform root lies in $Y_j$ and satisfies $E$ tends to $\Pr(A\cap E)$. Moreover $|\partial Y_j|/|G_j|\to0$. For a fixed approximating event count at a uniform root the edges whose other endpoints carry different marks. Local convergence transfers the expectation. In the limit the indicator of $A$ agrees at all neighbors, so the expected disagreement from the approximation is at most $2D\Pr(E_{\rm approx}\triangle A)$, using the mass-transport identity for rerooting in undirected graphs to count misclassified neighbors. Now increase the approximation radius diagonally.

Pack bounded sets in $Y_j$ using $\varepsilon=a/2$. A positive proportion of marked vertices belong to some such $S$. The event $E$ that the root belongs to a connected set of at most $M$ vertices with sufficiently small boundary can be checked in the rooted ball of radius $M+1$. This contradicts $\Pr(A\cap E)=0$. A countable sequence of rational $b\downarrow1/4$ gives simultaneity. The limit component is almost surely infinite since the parent graphs are connected of bounded degree and diverging order. Each such typical component is therefore amenable, with finite sets of arbitrarily small boundary-to-volume ratio. This gives existence of sets within the component. It gives no partition into bounded components after deleting few edges.

This excludes a matching model that fixed cycle lengths alone cannot exclude. In the [two-rail limit with fixed even rungs and random matching elsewhere](eg64-zero-density-neighbour-rails.zh.md), even coordinates of each strip are joined across the rails, and each odd vertex has a bridge to another strip. Contracting strips gives a tree. For a nonempty finite set $S$ put $s=|S|$, let $u$ be the number of its odd vertices and $k$ the number of strips met. The horizontal boundary $H\ge2k$, since each nonempty finite rail segment has at least two outgoing horizontal edges. Also $H\ge2(s-2u)$ since each even vertex has two horizontal edges and at most $2u$ of these can meet odd vertices inside $S$. At most $k-1$ inter-strip bridges lie in $S$, so the bridge boundary is at least $u-2(k-1)$. The two types of edges are disjoint, giving

$$ |\partial S|\ge\max\{u,\,2(s-2u)\}\ge 2s/5.$$

Thus even though this limit has no finite power-of-two cycle, it cannot occur with positive probability as a limit component of bounded-degree 2-connected finite graphs free of all power-of-two cycles. In particular, any sequence of 2-connected cubic graphs formed by matching two cycles and having this local weak limit must eventually contain power-of-two cycles. Their lengths may grow with the order.
