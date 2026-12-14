# Local restrictions on finitely many long chord spans of a Hamilton cycle

[中文原文](eg64-hamiltonian-finitely-many-spans.zh.md) · [Catalogue](../library.en.md#n147) · [Lean scope](../lean.en.md)

> Written result. No complete Lean proof is claimed.

Let a simple cubic graph have a specified Hamilton cycle with vertices numbered consecutively by $\mathbb Z/n\mathbb Z$. The remaining edges are a perfect matching. Write $t(x)$ for the displacement modulo $n$ from $x$ to its partner and $\rho$ for cyclic distance. Chord span is $\rho(t(x),0)$.

**Theorem.** For each positive integer $q$ there is an integer $M=M(q)$. If $M$ consecutive vertices have chord spans greater than $M$ taking at most $q$ distinct values, the graph has a simple cycle of power-of-two length.

Consequently, in a power-cycle-free graph with at most $q$ matching chord spans, every window of $M(q)$ consecutive vertices contains an endpoint of a chord of span at most $M(q)$. For $n\ge M(q)$ there are at least $\lceil n/(2M(q))\rceil$ such chords, since each endpoint lies in only $M(q)$ windows.

## A cluster of nearby directed displacements

**Lemma.** For each nonnegative integer $B$ there is $H=H(B)$ such that if $\rho(D,0)\ge H$ and $H$ consecutive vertices satisfy $\rho(t(x),D)\le B$, the graph has a simple power cycle. No assumption is made on the chords opposite the window.

Otherwise take a sequence of power-cycle-free graphs with both window size and $\rho(D,0)$ tending to infinity. In graph $s$ take the window midpoint as $0$, label the neighboring vertices $R_i=i$ and the opposite vertices $B_j=D+j$. In each fixed range these two sets are eventually disjoint, with consecutive integers on either side joined by cycle edges. Each $R_i$ in the window has partner $B_{f_s(i)}$ with $|f_s(i)-i|\le B$. A diagonal subsequence on finite ranges gives an injection $f$ on the integers with $|f(i)-i|\le B$. Each finite simple cycle in the limit embeds unchanged in every sufficiently late graph.

At most $2B$ integers in $[-r-B,r+B]$ lack preimages, as the interval already contains the $2r+1$ distinct integers of $f([-r,r])$. Letting $r\to\infty$, the whole image omits at most $2B$ integers. Now shift both tracks together, taking a subsequential limit $F$ of $f(i+s)-s$ as $s\to+\infty$. This is a bijection. For fixed $j$, eventually $j+s$ has a preimage lying after subtraction of $s$ in $[j-B,j+B]$. Once values on this fixed interval stabilize, some point maps to $j$ under $F$. Injectivity and the displacement bound also pass to the limit.

A matching given by a bounded-displacement bijection $F$ on two integer tracks produces a finite simple power cycle. Its track edges and finitely many matching edges all occur first in a translate of $f$, then together in an original graph. The relevant vertices on both tracks are distinct, so the cycle stays simple, a contradiction. See the [bounded-displacement strip](periodic-strips.zh.md) for the two-track theorem and its inversion proof. ∎

## From one cluster to finitely many

Suppose the theorem fails. Take power-cycle-free graphs with windows of growing size and minimum span tending to infinity, always using at most $q$ spans. There are at most $2q$ directed displacements in a window. Pass to a subsequence with their number fixed at $p$, label them and arrange that each pairwise cyclic distance is uniformly bounded or tends to infinity. Uniformly bounded distance is an equivalence relation. Take $B$ bounding distances within each class and choose one representative per class. Distances between classes and from classes to zero all tend to infinity.

Put $H=H(B)$. By the lemma, eventually every consecutive $H$-vertex segment of the window has a displacement outside any given class. Put $W=(p+1)H+2B+2$. Reserve one class. In each consecutive block of $W$ vertices trim $B+1$ vertices at either end and divide the middle into $p+1$ segments of $H$ vertices. Choose one displacement outside the reserved class per segment. Two chosen positions $u<v$ have identical displacement $t$. The central arc $[u,v]$ can be replaced by the two matching edges and the target arc $[u+t,v+t]$, adding two steps.

Choose a power of two $Q\ge32W$ and put $P_i=Q^{i+1}$, $x_i=P_i-P_i/Q$ for $0\le i\le p$. Take a graph late enough for the window to contain $0,\ldots,P_p$ and for every distance between distinct representatives or a representative and zero to exceed $2(P_p+2B+2)$. For each target class the translate of $[0,P_p]$ by its representative, extended by $B$ vertices on each side, is then disjoint from the central arc and all other target classes.

Two of the $p+1$ positions $x_i,x_j$ have equal displacement. Take $i<j$ and $h=x_j-x_i$. Their chords and the two $h$-step arcs on the central and target tracks form a simple cycle of length $2h+2$. Reserve the class of that displacement. In each full $W$-vertex block inside the central arc we can independently make a detour. Target arcs of different classes are separated. Within a class the buffers of $B+1$ vertices on each side keep each target arc inside its block translated by the representative, so these arcs are pairwise vertex-disjoint. All detours avoid the target arc of the base cycle.

Since $j\ge1$, we have $h\ge P_j/2$ and $1\le P_j-h=P_j/Q+x_i\le2P_j/Q$. Thus $\lfloor(h-1)/W\rfloor\ge P_j-h-1$. Detouring in any $P_j-h-1$ whole blocks gives a simple cycle of length $2P_j$, a contradiction. The cross-class detours use the [two-span arc construction](eg64-hamiltonian-two-spans.zh.md). The lemma allows arbitrarily many displacements within a class. ∎

If all spans lie in $[n/2-B,n/2]$, every directed displacement is within $B$ of the antipodal displacement $n/2$. For $n\ge2H(B)$ apply the lemma directly with $D=n/2$. The number of spans here may depend on $B$.
