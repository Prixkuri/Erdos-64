# When an even length is missing, most nonbacktracking paths near the girth remain unique geodesics

[中文原文](dyadic-return-port-rigidity.zh.md) · [Catalogue](../library.en.md#n031) · [Lean scope](../lean.en.md)

> Written result. No complete Lean proof is claimed.

Let $G$ be a finite simple graph of minimum degree $\delta\ge3$. Given an integer $m\ge2$, assume the ordinary girth exceeds $m$ and there is no simple cycle of length $2m$. Choose an oriented edge uniformly, then at each step choose uniformly among the nonreversing continuations. Write $P_k$ for the resulting $k$-step walk, $b=\delta-1$ and $a=b^{-1/2}$.

**Theorem.** For $1\le k<m$,
$$
 \Pr[P_k\text{ is not the unique shortest path between its ends}]
 \ \le\ \frac{a^{\,m-k-1}}{(1-a)^3}. \tag{1}
$$
In particular for $m\ge15$ more than half the sampled $(m-14)$-edge paths are unique shortest paths in the whole graph. In a regular graph the sampling is uniform over all oriented nonbacktracking paths of this length. Even with arbitrary degree variation the order satisfies

$$ n\ \ge\ 1+\tfrac12\delta(\delta-1)^{m-15}. \tag{2} $$

In an Erdős–Gyárfás counterexample let $g$ be the shortest even cycle length and $m$ the largest power of two below $g$. Since $g$ is not itself such a power, $m<g<2m$. Odd girth above $m$, including the bipartite case, then gives all the hypotheses. Ordinary girth alone immediately guarantees unique geodesics only for lengths strictly below half the girth. Estimate (1) reaches $m-O(1)$, whether short cycles have large overlaps or lie far apart.

## The two end exits cannot both vary freely

Fix $x,y$. Two simple $m$-edge paths between them with different first edges and different last edges must be internally disjoint. Indeed a common interior vertex $z$ gives distinct prefixes to $z$ and distinct suffixes from $z$. Each pair of distinct paths between common endpoints contains a cycle in its union, and the four segments total $2m$ edges. One union therefore contains a cycle of length at most $m$, contrary to girth. But two internally disjoint paths give a $2m$-cycle, also excluded.

For any $\ell>m$ set $t=\ell-m$. Fix an oriented simple $t$-edge path $S$. Each $\ell$-cycle through $S$ supplies a pair of exits at its ends, since the complementary path has length $m$. By the preceding paragraph any two pairs agree at the first or last exit. In a family of ordered pairs agreeing pairwise in at least one coordinate, one coordinate is constant throughout. If two first coordinates differ, the second coordinates agree. A third pair with another second coordinate could not meet both. Thus whenever $S$ has an exit pair, the usable exit on at least one side is unique. Here $\ell$ need neither be the shortest even cycle length nor even. This is the same form of constraint as in the [one-step shortest-cycle coverage bound](distance-regular-girth-cycles.en.md).

## Exponential decay of multi-step coverage

For $k\ge t+1$, let $E_{\ell,k}$ mean that every consecutive $(t+1)$-step window of $P_k$ lies on some $\ell$-cycle. The cycles may differ between windows. Then

$$
 \Pr(E_{\ell,k})\le b^{-(k-t-1)/2}. \tag{3}
$$

After a history that has passed the tests so far, examine the last $t$ steps. If there is just one forward exit that can stay on an $\ell$-cycle, call the next step forced. Its conditional success probability is at most $1/b$. Let $F_\to$ count the forward forced steps on a walk passing all window tests. From step $t+1$ onward give failed branches zero weight, and multiply the sampling weight by $b$ on a successful forced step. Summing at each step, a forced step retains at most $b/b=1$ times the previous weight. A free step has success probability at most one as well. Thus

$$ \mathbb E[{\bf1}_{E_{\ell,k}}b^{F_\to}]\le1. $$

The uniform oriented edge law is stationary. For a given $xy$ there are $d(x)-1$ possible predecessor edges, each turning into it with probability $1/(d(x)-1)$. The probability of a full path is $(2|E(G)|)^{-1}$ times the product of $(d(v)-1)^{-1}$ over internal positions, so reversal preserves the law. The same bound holds for the reverse forced count $F_\leftarrow$.

On $E_{\ell,k}$, each $t$-step window with at least one step available on each side meets the fixed-exit criterion. At least one direction counts as forced, giving $F_\to+F_\leftarrow\ge k-t-1$. Apply Cauchy–Schwarz to the weighted counts to obtain

$$
 b^{(k-t-1)/2}\Pr(E_{\ell,k})
 \le\mathbb E[{\bf1}_{E_{\ell,k}} b^{(F_\to+F_\leftarrow)/2}]\le1.
$$

This proves (3) and also bounds the event that the entire $P_k$ lies on one $\ell$-cycle.

## Failure of unique shortestness leaves a short cycle on some window

Now take $1\le k<m$. Girth makes $P_k$ simple. Label its vertices $0,\ldots,k$ in order. If it is not the unique geodesic, take a different simple path $R$ with the same ends and length at most $k$. Cut $R$ at successive visits to $P_k$. The label sequence runs from $0$ to $k$, possibly nonmonotonically. The sum of absolute label differences is at least $k$. Each segment following an original edge has length one, equal to its label difference in absolute value. If all other segments were strictly longer than their differences, $R$ would be longer than $k$, since at least one such segment occurs on a distinct simple path. Thus there is a segment using no original path edge and avoiding its vertices internally, of length at most the absolute label difference $j$ between its ends. With the original segment it gives a simple cycle of length $m<\ell\le2j$. Simplicity of the graph rules out a digon of two different single edges.

Consequently failure requires some consecutive $j$-edge window lying wholly on a cycle of length at most $2j$. Since $j\le k<m$, every $m<\ell\le2j$ satisfies $j\ge(\ell-m)+1$, allowing (3). By stationarity the probability for a fixed window is at most

$$
 \sum_{\ell=m+1}^{2j} a^{j-(\ell-m)-1}
 \le \frac{a^{m-j-1}}{1-a}.
$$

There are $k-j+1$ windows for each $j$. Sum over them, set $i=k-j$ and use $\sum_{i\ge0}(i+1)a^i=(1-a)^{-2}$ to obtain (1).

At $k=m-14$ the bound is at most $2^{-13/2}(2+\sqrt2)^3=(14+10\sqrt2)/64<1/2$. Each particular $k$-edge path has probability at most $(2|E(G)| b^{k-1})^{-1}$. At most $n(n-1)$ paths can be unique geodesics, one per ordered pair of distinct endpoints. Counting from the probability lower bound and using $2|E(G)|\ge n\delta$ proves (2). This gives no upper bound on the order and leaves open counterexamples in larger graphs.
