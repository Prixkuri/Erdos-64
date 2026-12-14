# Three vertex orbits under a 2-group action

[中文原文](eg64-dec10-two-group-orbit-cycles.zh.md) · [Catalogue](../library.en.md#n099) · [Lean scope](../lean.en.md)

> Written result. No complete Lean proof is claimed.

**Theorem.** Let $G$ be a nonempty finite simple graph with $\delta(G)\ge3$. If a finite 2-group $P$ acts by automorphisms of $G$ with at most three vertex orbits under this particular action, then $G$ itself has a simple cycle of length $2^j$, $j\ge2$. There is no need for transitivity of the full automorphism group, commutativity of $P$, a free action, equal orbit sizes or sufficiently large order.

Call these cycles power cycles. The proof finds a cycle in the original graph without using minimality of a counterexample. The vertex orbit sizes are powers of two, including one.

## Lifting quotient cycles

Take the $P$-orbits as vertices of a simple quotient $Q$, joining distinct orbits whenever an edge runs between them. Let $Q$ contain a simple cycle of length $L\ge3$. Start at any $v_0$ in its initial orbit. Choose actual edges successively for one turn, obtaining $v_0,\ldots,v_L$. This is always possible since each vertex of an orbit has a neighbor in the specified adjacent orbit. Choose $g\in P$ with $v_L=gv_0$. Extend the walk in both directions by $v_{i+L}=gv_i$.

For $0\le i<L$ let $d_i$ be the period of $v_i$ under $\langle g\rangle$. Take $d=\min_i d_i$ and walk $dL$ steps from a phase attaining this minimum. The walk closes. Different phases belong to distinct $P$-orbits. At the same phase the $d$ occurrences before closure are distinct since its period is at least $d$. Thus we have a simple cycle of length $dL$ with $d$ a power of two. In particular a power cycle of the quotient forces one in the original graph. If the original graph is a minimum-order counterexample to the general problem and $Q$ is strictly smaller, then $Q$ is 2-degenerate, since otherwise a subgraph of minimum degree three would already contain a power cycle.

## Edges within one orbit and between two orbits

**Lemma 1.** In a graph without power cycles the edges inside each $P$-orbit form a matching.

If $u\sim v$ in the same orbit, any $g\in P$ with $gu=v$ has $gv=u$, or the successive $g^i u$ give a power cycle of length at least four. Apply this to $gh$ for $h\in P_u$. We get $ghv=u=gv$, so $h$ fixes $v$. The stabilizers have equal size and hence $P_u=P_v$. In any connected component $C$ of the subgraph induced by that orbit, following edges shows that all vertex stabilizers are the same subgroup $K$. The setwise stabilizer of $C$ acts transitively on it. Every element taking $u\in C$ to $v\in C$ sends its component to itself. The kernel of this action is exactly $K$, so quotienting gives a regular 2-group action.

Identify the vertices of $C$ with this regular group acting by left multiplication. The left translates of each edge from the identity to a neighbor are edges. The neighbor labels are involutions. If there are two distinct neighbor labels $a,b$, right multiplication by $a$ and by $b$ gives two edge-disjoint perfect matchings. Each component of their union is an alternating simple even cycle, every two steps acting by right multiplication by $ab$ or $ba$. Its length is $2\operatorname{ord}(ab)\ge4$, a power of two, a contradiction. ∎

**Lemma 2.** A finite simple bipartite graph with a 2-group acting transitively on each of its two nonempty parts and with every degree at least two has a power cycle. Consequently, in a graph without power cycles, if there is an edge between distinct orbits, each vertex of the larger orbit has exactly one neighbor in the smaller. Two equal-sized adjacent orbits are joined by a perfect matching.

For the first assertion induct on order, or equivalently take a smallest counterexample. Divide the group by the kernel of its action on the entire bipartite graph. The resulting group is nontrivial since a trivial group transitive on each part would leave just one vertex on each, incompatible with degree two. Take a central involution $z$. By centrality it fixes each side pointwise or has no fixed vertex there, independently on the two sides. Faithfulness rules out fixing both sides pointwise. If just one side is fixed, a vertex of the free side and its image have two distinct common neighbors, giving a 4-cycle. If both sides are free, quotient by the two-element orbits of $z$. Edges only join opposite sides. Each edge orbit between a pair of such vertex orbits is a matching, and two different matchings give a 4-cycle. Thus in the absence of a 4-cycle the quotient is simple and preserves degrees. Centrality lets $P$ act on the quotient, still transitively on each side. This strictly smaller bipartite graph has a power cycle by induction. Following the matchings edge by edge lifts it to a simple cycle of the same or twice the length, a contradiction. Connectedness is unnecessary for the induction.

Keeping only cross edges between two orbits of a general graph gives a bipartite graph with transitivity on each part, hence constant degree on each side. At least two neighbors on both sides would contradict the first assertion in the absence of power cycles. Since the degree sums of the two sides agree, the larger side has the smaller degree, necessarily one when an edge exists. At equal sizes both degrees are one. ∎

## Two impossible adjacency patterns

**Lemma 3.** In a graph without power cycles an orbit $A$ cannot be adjacent to two distinct orbits $B,C$ both strictly smaller than $A$.

By Lemma 2 each $a\in A$ has a unique neighbor in $B$ and one in $C$. Join these neighbors by an edge labeled $a$ between $B,C$. Two labels giving the same pair yield an original 4-cycle. Otherwise the resulting bipartite graph is simple and inherits the action of $P$ transitive on each side. The degrees are $|A|/|B|$ and $|A|/|C|$, both at least two. Lemma 2 gives a power cycle. Expand each edge to the two-step path through its label. Labels of different edges are distinct and all in $A$, so this gives a simple cycle of exactly twice the length. ∎

**Lemma 4.** In a graph without power cycles two adjacent orbits of equal size cannot both contain internal edges.

The perfect matching between the orbits is a $P$-equivariant bijection. Use it to give both orbits the same label set $X$, calling them the top and bottom layers. Internal edges in either orbit, if present, form a perfect matching by transitivity and Lemma 1. The partner maps $\alpha,\beta$ of the layers are fixed-point-free involutions on $X$ commuting with the action of $P$. The group of all $P$-equivariant permutations of $X$ acts freely. An equivariant permutation fixing one point fixes its entire $P$-orbit. Hence this group has order dividing $|X|$ and is also a 2-group.

If the matchings agree on a pair, these two matching edges in the two layers together with the two cross edges give a 4-cycle. Otherwise their union projected to $X$ consists of alternating simple even cycles. Orient one component. Every two steps act by $\beta\alpha$ or its conjugate. Each label has period equal to the order of this permutation since the equivariant permutation group acts freely. The component therefore has length $2\operatorname{ord}(\beta\alpha)$. Follow the actual matching edges in component order and after each step change layers at that label along its cross edge. Each position of the label cycle occurs once and uses exactly the two distinct vertices with that label in the top and bottom layers. Thus the actual cycle is simple, of length $4\operatorname{ord}(\beta\alpha)$, a contradiction. ∎

**Proof of the theorem.** Suppose there is no power cycle. Choose a largest orbit $A$. Each vertex has at most one neighbor in $A$ and at most one in any other orbit. Fewer than three orbits already contradict minimum degree three. With exactly three, every vertex of $A$ needs a neighbor inside $A$ and in both other orbits. By Lemma 3 one of the other orbits $B$ must be as large as $A$. Being largest as well, $B$ also has an internal matching, yet is adjacent to $A$, contrary to Lemma 4. ∎

**Corollary.** Let a group $A$ of automorphisms have vertex orbit sizes $n_1,\ldots,n_r$ whose odd parts sum to at most three. Then minimum degree at least three forces a power cycle. In particular there is no large-order requirement here for vertex-transitive graphs of order $2^a$ or $3\cdot 2^a$. Take any Sylow 2-subgroup $P$ of $A$. For a vertex $x$ in orbit $i$, $|P_x|\le 2^{v_2(|A_x|)}$, so $|P:P_x|\ge 2^{v_2(n_i)}$. The $i$th orbit of $A$ splits into at most $n_i/2^{v_2(n_i)}$ orbits of $P$, so the theorem applies. For a vertex-transitive graph of order $2^a$, $P$ itself acts transitively and minimum degree two suffices by Lemma 1 alone.

The three-orbit condition is a specific hypothesis on a 2-group action. We have not reduced the automorphism group of an arbitrary graph, or an arbitrary three-orbit group, to a 2-group satisfying this condition. The proof is entirely written.
