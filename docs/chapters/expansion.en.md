# §§6.19–6.21 · Exact even lengths, a planar hub and the cycle space

[中文](expansion.zh.md) · [Contents](../index.en.md) · [Lean scope](../lean.en.md) · [← §§6.14–6.18](factors.en.md) · [§§6.22–6.30 →](symmetry.en.md)

> Lean proves four exact even-length intervals in §6.19. The critical four-dimensional case and §6.20 are partial. The new conclusions in §6.21 have no end-to-end formalization.

<a id="sec-6-19"></a>

## 6.19. Exact even lengths from logarithmic to square-root scale in expanders

Fix $D,h,\eta>0$ and an integer $m_0$. Let $G$ be an $n$-vertex 2-connected simple graph with degrees between three and $D$ and edge expansion at least $h$. Suppose at least $\eta n$ vertices lie on cycles of length at most $m_0$. There are $C,c>0$ depending only on these parameters such that for all sufficiently large $n$ **every even integer** in $[C\log n,c\sqrt n]$ is a simple cycle length. Retain alternative routes with common ends along each of three random walks, erase repeated vertices and connect the routes to form three internally disjoint paths with the same ends. Choose an even cycle and change some of its alternative sections to attain the target exactly. Earlier work already ruled out sufficiently large expanders of this kind as counterexamples. With positive short-cycle density the interval here specifies many more even lengths. [Argument and comparison](../notes/eg64-expander-exact-cycles.zh.md) · [Escape ports](../notes/eg64-expander-escape-arcs.zh.md) · [Closing random walks](../notes/eg64-expander-walk-closing.zh.md)

For fixed edge expansion one can also exclude sufficiently large 2-connected counterexamples with $\sum_v d(v)^{1+\alpha}\le An$ for fixed $\alpha>0,A<\infty$, allowing maximum degree to grow with order. The exact interval theorem takes $0<\alpha\le1$. A higher moment bound can first be reduced to $\alpha=1$. For a 2-connected graph of minimum degree at least three with positive volume conductance and positive short-cycle density, set $\pi(v)=d(v)/\sum_w d(w)$. The exact even-length interval is $[C\log n,c/\|\pi\|_2]$. For two walks starting independently conditional on a common stationary root, the probability of meeting at times $s,t$ is $\sum_z\pi(z)K^{s+t}(z,z)$. This identity needs no prior bound on the degree at the meeting vertex. [Degree moments](../notes/eg64-expander-degree-moments.zh.md)

In a 2-connected graph with minimum degree at least three and fixed maximum degree, if every small side has at least $\kappa|S|^{1-1/d}$ outgoing edges for $d>4$, a positive density of short cycles gives all even lengths in $[Cn^{2/d},c\sqrt n]$. In a bounded-degree 2-connected graph of minimum degree at least three, even a single sufficiently large induced subgraph with fixed positive expansion forces a power cycle in the host if its outgoing edge count is sufficiently small compared with its order. Under the specified sparse-cut decomposition a counterexample must have a positive fraction of its vertices in final parts of uniformly bounded order. Assembling a power cycle across these parts remains open here. [Expansion profiles](../notes/eg64-expander-profile-cycles.zh.md) · [Sparse boundary of an induced subgraph](../notes/eg64-expander-sparse-islands.zh.md)

The written argument also reaches the four-dimensional critical exponent for sparse cuts of possible counterexamples. Fix $b>1/4$. For any sequence of bounded-degree 2-connected counterexamples of order tending to infinity there are sets $S_n$ of at most half the order with $|S_n|\to\infty$ and

$$
|\partial_E S_n|=o\!\left(|S_n|^{3/4}(\log(2|S_n|))^b\right).
$$

Under the contrary isoperimetric assumption the key return probability estimate at large time is $O(t^{-2}(\log t)^{-4b})$, making the intersection estimates for two traces summable. This does not ensure that the smaller side is comparable in size to the whole graph. [Critical exponent and separators](../notes/eg64-expander-profile-cycles.zh.md)

Further, for every $\varepsilon>0$ and $b>1/4$ each sufficiently large such counterexample has at least $cn$ pairwise disjoint connected sets of uniformly bounded order $M$, each with at most $\varepsilon |S|^{3/4}(\log(2|S|))^b$ outgoing edges in the original graph. When choosing a smallest violating set, assign weights to used vertices. These cancel in the difference under splitting, upgrading one sparse cut to a linear packing. The earlier boundary exponent for this type of packing was $11/12$. [Bounded-size packing](../notes/eg64-bounded-sparse-shore-packing.en.md) · [Earlier exponent](../notes/linear-bounded-theta-packing.zh.md)

<a id="sec-6-20"></a>

## 6.20. A unique degree-six vertex in a planar graph

Every finite simple planar graph with a single vertex of degree six and all others cubic has a simple cycle of length $4,8,16$ or $32$. Cut vertices, bridges and multiple components are allowed. The proof uses Rehwaldt's planar cubic theorem, constrains port distances via a weighted base after deleting three consecutive spokes and exhausts the extendible neighborhoods. Two independent enumerations for the triangle-matching cases, short-path enumeration in the triangle-free case and distance certificates are available for checking. Lean covers a triangular face boundary step with oriented local charts, cofaciality for both deletions, a lower bound on weighted returns and parts of the splicing argument. The distance bounds take the cofacial three-port threshold theorem as input. The complete theorem still uses written and computational steps. [Proof and checks](../notes/eg64-six-hub-theorem.zh.md) · [Distances for three cofacial ports](../notes/planar-cubic-completions.zh.md)

<a id="sec-6-21"></a>

## 6.21. Cycle-space totals versus one simple cycle

The 3-connected cubic family of Bondy–Simonovits has $10\cdot9^k$ vertices and circumference exactly $9\cdot8^k$. By §6.13 there are vertex-disjoint cycles avoiding a prescribed edge with power-of-two total length. At the power scale chosen from the cycle-space dimension in that proof, every nonempty even edge set of size divisible by that power requires more than $\tfrac5{18}(9/8)^k$ cycles. Each member itself has an 8-cycle. The construction rules out reducing the number of cycles to a constant just by changing the witness at that same scale. [Construction and component bound](../notes/eg64-rank-scale-cycle-space-obstruction.zh.md)
