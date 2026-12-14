# Bounded shores with small edge boundary in 2-connected counterexamples

[中文原文](bounded-shores.zh.md) · [Catalogue](../library.en.md#n010) · [Lean scope](../lean.en.md)

> Written result. No complete Lean proof is claimed.

Fix an integer $b\ge3$, $\epsilon>0$ and $a=11/12$. There exists $N=N(b,\epsilon)$ such that every 2-connected finite simple graph $G$ with $3\le\delta(G)\le\Delta(G)\le b$ and no simple power cycle has a nonempty connected vertex set $U$ satisfying

$$ |U|\le N,\qquad |\partial_E^G U|\le\epsilon |U|^a. \tag{1}$$

The boundary counts all edges of the original graph with exactly one end in $U$. If $|G|=n>N$, one can find $\Omega_{b,\epsilon}(n^a)$ pairwise vertex-disjoint such sets. In cubic graphs the boundary size equals the degree deficit of the induced subgraph relative to three. The [original local theorem](local-degree-deficit.zh.md) directly controls only this latter deficit in irregular graphs. To obtain (1), we keep track of each original vertex degree throughout subgraph selection.

## A local assertion with target degrees

Give each vertex $v$ an integer label $w(v)\in[3,b]$ with degree at most $w(v)$. Keep these labels on taking subgraphs. Put

$$ \Phi_w(S)=w(S)-2e(S)=\sum_{v\in S}\big(w(v)-d_{G[S]}(v)\big). $$

Assume without loss that $\epsilon\le1$ and take $\tau=\epsilon/(100b)$. If $\Phi_w(V(G))\le\tau n^a$ and the graph has no power cycle, at least one of the following holds for a nonempty input.

- Some nonempty connected vertex set $S$ has $|S|\le N$ and $\Phi_w(S)\le\epsilon |S|^a$.
- Some connected set $S$ with $v\in S$ has $2\le|S|\le N$ and $d_{G[S]}(u)=w(u)$ for every $u\in S\setminus\{v\}$.

We check how the labels enter the proof of the original local theorem. Any such witness found in a subgraph persists upon restoring original edges on the same vertices. In the second case, vertices attaining their targets retain equality since their full degrees cannot exceed their targets. Suppose neither witness exists and take a minimum-order counterexample to this assertion among graphs satisfying the total deficit condition. For every nonempty proper subset $S$,

$$2e_G(S)<w(S)-\tau |S|^a. \tag{2}$$

Among nonempty induced subgraphs maximize $q=e(H)/(w(H)\phi(m))$, where $m=|H|$ and $\phi(m)=1-\tau m^{-1/12}$. The whole graph gives $q\ge 1/2-\tau n^{-1/12}/6$. Thus $q\phi(m)\ge1/2-(2\tau/3)m^{-1/12}$ and $\Phi_w(H)\le (4\tau b/3)m^a$. If $m\le N$, summing deficits over components and using $\sum_i m_i^a\ge m^a$ gives the first alternative. Hence $m>N$.

For $S\subset H$ let $I_H(S)$ count edges meeting $S$. The maximizing inequality for $H-S$ gives $I_H(S)\ge q\phi(m)w(S)$. For $1\le |S|\le m/2$, split $H$ into the two sides and bound the internal edges of each to obtain

$$|\partial_E^H S|\ge q\,w(S)(\phi(m)-\phi(|S|))\ge c |S|^a.$$

These are precisely the three inputs for the two rounds of deletion and pruning in the original proof, namely (2), the lower bound on incident edges and this cut bound. The numerical estimates there need only $3|S|\le w(S)\le b|S|$. In detail, each deletion budget is $O(m^{0.79})$, with a further $O(m^{0.79/a})=o(m^a)$ vertices pruned. In the resulting graph $R'$ every nonempty set of size at most half has $\Omega_{b,\epsilon}(|S|^a)$ external neighbors. Since deleting vertices increases the deficit of survivors by at most $b$ times the number deleted, only $O(m^a)$ vertices of $R'$ fall short of their labels. See the [two pruning thresholds and the construction of endpoint sets](local-degree-deficit.zh.md).

## Components attached at cut vertices

The original proof takes a centroid block $B$ in the block-cut tree of $R'$. External expansion bounds the size of each component $Q$ hanging from $B$ by a uniform constant. It has only one neighbor $v$ in $B$. If the centroid were a bridge or a cut vertex, the total size of all such components would be bounded, contradicting $|R'|=m-o(m)$. Thus $B$ is 2-connected.

If every vertex of some $Q$ attains its target degree in $R'$, then $S=V(Q)\cup\{v\}$ gives the second alternative. Indeed, all its vertices in $Q$ have their entire $R'$ neighborhoods inside $S$. Attaining their targets, they can have no further neighbors in the input graph. The set $S$ is connected and has at least two vertices. Choose $N$ above the bound on a hanging component's size plus one. Every $Q$ must therefore contain a vertex deficient in $R'$. In total the components outside $B$ have $O(m^a)$ vertices. The number of vertices of degree below three in $B$ is also $O(m^a)$, accounting for every affected attachment point.

From this point on the original proof uses only 2-connectivity of $B$, the maximum degree bound, the $\Omega(|S|^a)$ external-neighbor bound and the $O(m^a)$ vertices of degree below three. Assign each attached component to the side containing its attachment point, so $B$ inherits the expansion bound. Use the same short-cycle packing, exclude small sides of vertex boundary at most two containing deficient vertices, then close three adjustable paths into a simple cycle of length $2^{\lceil0.53\log_2m\rceil}$. Length errors are $O(m^{0.26})$ and the adjustable half-width is $\Omega(m^{0.27})$. No vertex labels enter these steps. See the [details of short-cycle selection, two-path connections and the final three paths](local-degree-deficit.zh.md). This proves the labeled assertion.

## Returning to the original graph and packing

Take $w(v)=d_G(v)$. The total deficit is zero and $\Phi_w$ of every vertex set is exactly its original edge boundary. For $n\le N$ use the whole graph. For $n>N$, the vertex $v$ in the second alternative would separate $S\setminus\{v\}$ from the nonempty set $V(G)\setminus S$, contradicting 2-connectivity. Thus the first alternative gives (1).

For $n>N$ take a maximal family of disjoint qualifying sets and let $Z$ be their union. Delete $Z$ while retaining the original labels of the remaining vertices. Their total deficit is the original cut size, at most $b|Z|$. If $|Z|\le n/2$ and $b|Z|\le\tau(n/2)^a$, the labeled assertion yields another witness entirely in the remainder. Its second alternative still gives a cut vertex in the original graph, and its first gives a missed qualifying set. Both are impossible. Thus $|Z|=\Omega_{b,\epsilon}(n^a)$ and each member has at most $N$ vertices, proving the packing estimate.

**Reduction without 2-connectivity.** For any counterexample with $3\le\delta(G)\le\Delta(G)\le b$, the same argument gives either the packing or, from a witness $S$ of the second kind, an explicit counterexample on at most $2N$ vertices still of maximum degree at most $b$. Indeed in $G[S]$ every vertex except $v$ has degree at least three and $v$ has degree at least one. If $v$ has degree at least three, use $G[S]$. If its degree is two, bridge the two copies of $v$ in two copies of $G[S]$. If its degree is one, delete it. Only its neighbor can fall to degree two. If it does, bridge two copies as before, and otherwise take one copy. Every simple cycle stays in an original copy. This also works for a witness found after deleting $Z$, since the labels always record original degrees. Thus a minimum-order bounded-degree counterexample of order above $2N$ satisfies the packing conclusion without any extra connectivity hypothesis.
