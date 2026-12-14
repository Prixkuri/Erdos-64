# Power-length paths to a hub from two steps in a prescribed branch

[中文原文](eg64-dyadic-hub-paths-from-two-steps-on-a-branch.zh.md) · [Catalogue](../library.en.md#n113) · [Lean scope](../lean.en.md)

> Written result. No complete Lean proof is claimed.

Suppose the tree expansion of a finite template of pieces passes the power-cycle test. Write $x$ for the common hub and $W$ for the graph with the hub removed. Every marked vertex is adjacent to $x$, and after restoring these spokes all degrees are at least three. Let $c,t,u$ be a simple two-step path in the core. Require each of $t,u$ either to be marked or to carry a nonempty finite branch which, on removal of its attachment vertex, connects to the rest of the graph only through spokes to $x$. Distinct chosen branches along the two-step path have no overlapping internal vertices. These conditions apply, for example, to the first two degree-two core vertices encountered from an end of a chain of at least three steps. See [branches and marks at degree-two core vertices](eg64-dyadic-hub-paths-in-template-cores.en.md).

**Lemma.** If no counterexample to the original conjecture can be constructed by finite closure of the branches, then there is a simple path from $c$ to $x$ of length $2^k$ with $k\ge1$. In the core it starts with $ct$ and may then use just one further step $tu$. After leaving the core it uses only one selected branch and a spoke. If $t$ is unmarked then $k\ge2$.

When $t$ is marked use $c,t,x$. Now suppose $t$ is unmarked. Choose a finite branch at $t$ and restore $t,x$, the original edges to $t$ and the spokes of the branch, obtaining $J_t$ with no direct edge $tx$. By the preceding branch argument, a branch without marks already gives a finite counterexample by gluing copies at $t$. Thus assume $J_t$ has degree at least one at both ends and at least three elsewhere. If $u$ is marked take only $J_u=ux$. Otherwise similarly take a branch $J_u$ with a mark. The two pieces meet only at $x$. Take them with the original edge $tu$ and add a new edge $xt$. Now $t,x$ both have degree at least three. The hub $x$ already had distinct neighbors from the two pieces, and $t$ had at least one branch edge besides $tu,xt$. The degree of $u$ is at least two and all nonterminals retain degree at least three.

If the new graph has no power cycle, it or two copies glued at the sole possibly deficient vertex $u$ give a finite counterexample. Otherwise a power cycle uses the added edge since before adding it we had an actual subgraph of the tree expansion. Removing that edge leaves a simple path which is either a $t,x$ path in $J_t$ or the edge $tu$ followed by a $u,x$ path in $J_u$. Prepend the original $ct$ to either path for the required $c,x$ path of length equal to that of the power cycle. When $J_u=ux$ the second option with the added edge has just three steps, so the power cycle must use the first. This also gives a specific nonempty set $E$ of candidates from $c$ in this direction. Use $\{2\}$ when $t$ is marked and otherwise take
$$
       E=\mathcal P\cap
         \big((1+L(J_t;t,x))\ \cup\ (2+L(J_u;u,x))\big),
       \qquad \mathcal P=\{4,8,16,\ldots\},
$$
where the terminal spectrum of a single edge is $\{1\}$. The argument used only the local closure at two adjacent core vertices. See [closure of two adjacent branches](eg64-period-sixteen-four-hanging-branches.zh.md).

## Several branches and period restrictions for opposite directions

Suppose the same $c$ has $m$ such two-step paths disjoint except at $c$, with mutually separate chosen branches. Write the candidate sets as $E_1,\ldots,E_m$. Distinct sets are disjoint. If both contained $P$, the corresponding two $c,x$ paths would meet only at their ends, making a simple cycle of length $2P$. In particular, choose a witness from each direction and order them by increasing length. The $j$th has length at least $2^j$. Their union contains at least
$$
                         2+\sum_{j=1}^m(2^j-1)=2^{m+1}-m
$$
vertices. This applies to $m$ internally disjoint parallel chains of at least three steps between the same poles, provided the first two internal vertices from a common pole meet the marking or private-branch conditions of the lemma. The vertex lower bound concerns the union of that pole, the first two internal vertices of each arm, the finite branches used and $x$. It does not require a single traversal using different parallel chains together.

Suppose also that the weighted closed words of the template have period $d=2^h$ with $h\ge3$. For two given branches at $c$, assume in addition that the four-step path formed by their two-step paths fits in opposite directions into the same periodic traversal. The two sites on one side are the two steps before $c$ and the two on the other side are the two steps after $c$, with the finite segment repeatedly liftable into the tree expansion. Then all candidates on at least one of the two sides are less than $d$.

Indeed suppose a chosen $c,x$ path on the left first uses $a\in\{1,2\}$ core edges before reaching the hub in an actual $P-a$ steps. Write $b,Q-b$ for the corresponding quantities on the right. The attachments differ by $a+b$ in position. Place the ends in different copies of the period and insert a closed word at a common state. The resulting simple cycles through the hub include every sufficiently large length congruent to
$$
                        (P-a)+(a+b)+(Q-b)=P+Q\pmod d
$$
If both $P,Q$ are at least $d$, they are multiples of $d$ and we may obtain a power cycle, a contradiction. The proof works equally for positions from different possible traversals provided that after fixing the outer parts the relative coordinates remain $-a,b$ and the branches avoid their respective traversal segments. See the [full lifting argument across periods](eg64-power-cycles-over-a-tree-of-finite-pieces.zh.md).

If the opposite-direction condition holds for every pair among $m$ branches, at most one has a candidate at least $d$. Each other branch occupies a distinct small power length $2,4,\ldots,d/2$, so $m\le h$. If all first sites are unmarked, small candidates start at four and $m\le h-1$. For parallel chains known only to fit in the same direction into a common outer segment the vertex lower bound still applies. The bound involving $h$ requires separate verification of the opposite-direction coordinates.

In particular on any periodically repeatable four-step core path, if each of the four vertices one or two steps from the midpoint is marked or has a private branch, then both directions give power-length hub paths from that midpoint. Their candidate sets are disjoint and at least one direction cannot give a candidate reaching length $d$. This does not exclude arbitrarily large periods.

## Using the same closure in any minimum-order counterexample

Let $G$ be a minimum-order counterexample on $n$ vertices and fix distinct vertices $c,x$. Take $m\ge1$ two-step paths $ct_i u_i$ in $G-x$ meeting only at $c$. For each $v=t_i,u_i$ take a finite connected subgraph $J_v$ joining $v,x$, every nonterminal of which has degree at least three within it. If $vx$ is an original edge we can use just that edge. The subgraphs meet only at $x$, avoid $c$ and contain no other vertex of the two-step paths. The original graph may have additional edges between the chosen subgraphs. Write $F_i$ for the union of $J_{t_i},J_{u_i}$ and $t_i u_i$, and $s_i=|F_i|-1$ excluding the common vertex $x$. Then

$$
                         n\ \ge\ 2^{m+1}-1.
$$

If every $2s_i+1<n$, the bound is $2^{m+1}$. These inequalities come from internally disjoint $c,x$ paths in the original graph of distinct power lengths. Each direction with $2s_i+1<n$ supplies one, and at most one direction misses the order condition.

Indeed if $xt_i$ is an original edge we may always take $ct_i x$. Otherwise add $xt_i$ to $F_i$. Only $u_i$ can have degree less than three and has degree at least two. For $2s_i+1<n$, if the new graph had no power cycle, take it directly or identify two copies only at $u_i$ for a counterexample on at most $2s_i+1$ vertices. Thus there is a power cycle through the new edge. Replacing that edge by $ct_i$ after cutting the cycle gives an actual simple $c,x$ path of the same length. Paths from different directions are internally disjoint and hence give distinct powers of two, or combining two would make a simple power cycle.

If the path has length $p_i$ then $s_i\ge p_i$. Its $p_i-1$ internal vertices belong to $F_i-x$ and at least one more vertex is left over. Going straight to $x$ through the subgraph at $t_i$ misses $u_i$. Going via $t_i u_i$ misses a strict internal vertex of $J_{t_i}$ (we need this choice only when $xt_i$ is not an original edge). Taking the direct two-step path also misses $u_i$.

The sets $F_i-x$ of the directions are disjoint and avoid $c,x$, so $\sum_i s_i\le n-2$. With all directions small, the $m$ distinct power lengths are at least $2,4,\ldots,2^m$ in order, giving $n\ge2+\sum_i p_i\ge2^{m+1}$. A large direction $L$ has $s_L\ge(n-1)/2$ and must be unique. The sum of the other $m-1$ power lengths is at least $2^m-2$ and at most $n-2-s_L\le(n-3)/2$, giving $n\ge2^{m+1}-1$. This section makes no covering or periodicity assumption on the whole graph $G$.

The closure applies to other shapes as well. Take $F\subseteq G-c$ with $x,t\in V(F)$, $ct\in E(G)$ and the three vertices distinct. An original edge $xt$ immediately gives a two-step path. Otherwise, if $x,t$ both have degree at least two in $F$ and all other degrees in $F$ are at least three, adding $xt$ to $F$ gives a strictly smaller graph than $G$ and forces a power cycle. It must use the new edge. Delete that edge and append $ct$ for an original $c,x$ path of power length. If one further vertex is allowed to have degree exactly two in $F$, this still works when $2|F|-1<n$. In particular, even a large direction supplies a power-length path if its $u_i$ has degree at least three in $F_i$.

If $q$ directions all supply power-length paths, there are at least $\binom q2$ distinct lengths of simple cycles through both prescribed vertices $c,x$. Each pair of paths gives a length with exactly two ones in binary, recovering the summands. Thus different pairs have different sums. For $q\ge2$ the longest is at least $2^q+2^{q-1}$.

Each small direction also supplies an odd-length $c,x$ path of length $P-1$ or $P+1$ for some $P\in\{4,8,16,\ldots\}$. Write $u=u_i,t=t_i$. For an original edge $ux$ take $c,t,u,x$ of length three. Otherwise add $ux$ to $F_i$. Now only $t$ may have degree two. Remove the new edge from the forced power cycle. If the remaining $u,x$ path goes into $J_u$, prepend $ct,tu$ for $P+1$ steps. If it goes first via $ut$ and then into $J_t$, replace the first edge by $ct$ for $P-1$ steps. Thus different directions cannot supply $P-1$ and $P+1$ for the same $P$, since they would close to a $2P$-cycle.
