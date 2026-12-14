# How many vertices a matching of edges of weight at least one must miss

[中文原文](eg64-alternating-port-matching.zh.md) · [Catalogue](../library.en.md#n035) · [Lean scope](../lean.en.md)

> Written result. No complete Lean proof is claimed.

Let $Q$ be a finite simple cubic graph on $N>0$ vertices with edge weights $z_e\ge-1$ such that every simple cycle has total weight at most $-3$. The [turn scores in canonical triangle contraction](eg64-signed-port-cycle-weights.zh.md) have this property. Take any matching $M$ whose edges each have weight at least one. Let $d=N-2|M|$ be the number of unmatched vertices. Then $d\ge4$ and

$$N\ \le\ d+\frac{3d}{2}\log_2\!\left(\frac{d-1}{3}\right).$$

Thus even without 3-edge-connectivity every matching on edges of weight at least one misses at least $N/(1+\tfrac32\log_2 N)$ vertices. This bound counts the actual endpoints covered by a single matching.

**Alternating walks.** From an unmatched start $x$ choose any edge. Stop at an unmatched vertex. Upon reaching a matched vertex first traverse its unique matching edge, then choose either of the two other edges. Every consecutive segment has weight at least $-1$ since nonmatching edges outnumber matching edges by at most one. The walk never immediately reverses. At a first repeated vertex the intervening segment would be a simple cycle of weight at least $-1$, impossible. Hence each walk terminates at a vertex other than $x$. If $d=0$, starting with any oriented matching edge and following the rule gives an infinite continuation, again impossible.

Two different choice sequences from one $x$ cannot terminate at the same vertex. If they meet after first diverging, take the first vertex along one suffix met by the other. The two paths from the divergence are internally disjoint with different first edges and each has weight at least $-1$. They give a simple cycle of weight at least $-2$, impossible. This works for divergence on the first step or at a matched vertex. There are therefore at most $d-1$ walks from $x$, and all three first choices are available, giving $d\ge4$.

**Counting branches.** Choose $X$ uniformly among the $d$ starting vertices and choose uniformly at every step among the allowed edges. Treat each traversal of an oriented matching edge as a state. The two nonmatching edges at its initial end are possible entrances and those at its terminal end are exits. The transition graph on states is acyclic, since iterating a directed cycle would yield a first repetition as above. Each oriented nonmatching edge is used with probability exactly $1/(3d)$. For edges out of unmatched vertices this follows from the starting law. For the rest induct in acyclic order. The two entrances of each state each bring probability $1/(3d)$, and splitting their sum equally recovers that same probability. Each state thus has visit probability $2/(3d)$. There are $2|M|=N-d$ states, giving a mean of $2(N-d)/(3d)$ visits.

Conditional on the start the endpoint determines the walk, so its Shannon entropy is at most $\log_2(d-1)$. The first step contributes $\log_2 3$ and each state contributes one bit. Equivalently a walk through $k$ states has conditional probability $1/(3\cdot2^k)$. Averaging over starts gives

$$\log_2 3+\frac{2(N-d)}{3d}\le\log_2(d-1),$$

which proves the assertion. ∎

In the canonical decomposition with only singletons, triangles and seven-vertex pieces, each seven-vertex piece marks one incident half-edge. Positive edges are precisely the base edges marked at at least one end. If these marks are on mutually vertex-disjoint edges, they give a matching of $u$ positive edges with $d=l-u$, where $u$ counts seven-vertex pieces and $l$ counts the others. The bound then restricts the number of seven-vertex pieces directly. In general marked edges can share an endpoint, so one cannot automatically substitute the total count of seven-vertex pieces for $|M|$.

## A linear lower bound in a 2-connected host

Suppose further that $Q$ comes from a 2-connected cubic graph $G$ without power cycles. Its pieces are connected, have at most $15$ vertices each and send three edges to other pieces. Singletons are allowed. The base is simple cubic and $n=|V(G)|$. For every weighting satisfying the preceding assumptions there is an absolute constant $\eta>0$ independent of order such that every matching on edges of weight at least one misses at least $\eta n$ base vertices. Artificially lowering turn scores is allowed as long as the cycle upper bounds and edge lower bounds are retained.

First take a set $W$ of base vertices all covered by the matching. Write $t=|W|>0$ and $b=|\partial_Q W|$. Start uniformly in $W$. At each step cross the matching edge and choose one of the other two edges uniformly. Stop on leaving $W$ at either half-step. Each live vertex has probability at most $1/t$ before any choice. The matching half-step is injective and each subsequent endpoint in $W$ receives at most two contributions of at most $1/(2t)$ each. The probability lost per step is at most $b/t$, with at most $1/t$ per matching cut edge and $1/(2t)$ per nonmatching cut edge. For a fixed start surviving branches cannot meet again by the preceding argument. Survival after $r$ steps therefore has probability at most $t/2^r$. Taking $r=\lceil\log_2(2t)\rceil$ gives

$$ |\partial_Q W|\ge \frac{t}{2\lceil\log_2(2t)\rceil}. $$

Take $\epsilon=1/2000$. For the 2-connected host the packing theorem gives at least $c n$ disjoint nonempty connected vertex sets $A$ with $|\partial_G A|\le\epsilon |A|^{11/12}$, for $c>0$ depending only on the fixed parameters. Let $W$ consist of the base vertices whose pieces meet $A$. For $s=|A|$ we have $s/15\le t\le s$. Every partially intersected piece contains a distinct boundary edge of $A$ by connectivity. Outgoing base edges from wholly included pieces count directly toward the original boundary. Each partial piece adds at most three, so $b\le4|\partial_G A|$. But $\lceil\log_2(2s)\rceil\le 2+\ln(s)/\ln2<9s^{1/12}$, hence

$$\frac{t}{2\lceil\log_2(2t)\rceil}\ge \frac{s^{11/12}}{270}>4\epsilon s^{11/12}.$$

Each such $W$ therefore contains an unmatched vertex. A base vertex belongs to the projections of at most $15$ of the chosen sets, so $d\ge cn/15$ and $\eta=c/15$ works. [Linear packing of small shores in 2-connected graphs](linear-bounded-theta-packing.zh.md)

**Canonical pieces allow bridges in the host.** If each nonsingleton piece is 2-connected with three outgoing edges at distinct vertices, we can drop 2-connectivity of the host. The marked deficit lemma used in the packing proof still gives a set $A$ of uniformly bounded size after deleting a sufficiently small fraction of the vertices. Besides the small-boundary case it can give a second type with $|A|\ge2$ and all outgoing edges of $A$ at one vertex $v\in A$. Greedily removing each whole set chosen yields linearly many disjoint witnesses of these two types. [Marked deficit lemma and deletion estimate](linear-bounded-theta-packing.zh.md)

For the second type again let $W$ consist of all base vertices whose pieces meet $A$, and write $b_v$ for the piece containing $v$. All other intersected pieces lie wholly in $A$ by connectivity. Every base edge leaving $W$ is at $b_v$. We have $|W|\ge2$, since otherwise $A$ lies in one nonsingleton piece. If the piece contains vertices outside $A$, deleting $v$ disconnects the piece. If it equals $A$, its three outgoing edges have distinct endpoints. Both are impossible. Suppose all of $W$ is matched. From $x\in W\setminus\{b_v\}$ start along its two different nonmatching edges, then alternate matching and nonmatching edges, stopping on first reaching $b_v$. Neither walk can intersect itself or terminate in $W\setminus\{b_v\}$. Both must reach $b_v$ eventually. Their first meeting gives a simple cycle of weight at least $-2$, a contradiction. Thus every second-type witness also needs an unmatched base vertex and the linear bound persists. The triangles, both seven-vertex pieces and the fifteen-vertex piece of the canonical contraction are 2-connected and have three distinct ports. Replacing a cubic vertex by a triangle preserves 2-connectivity, and the symmetric seven-vertex piece arises this way from $K_{2,3}$.

**Independent seven- and fifteen-vertex pieces.** Use the [canonical decomposition of triangles and intersecting 4-cycles](eg64-cubic-quotient-squares.en.md) in this host. Let $I$ be any family of seven- or fifteen-vertex pieces with pairwise nonadjacent base vertices. Then

$$ |V(Q)|-2|I|\ \ge\ \eta n/15. $$

Mark one incident edge at each member of $I$. For an asymmetric seven-vertex piece choose the one missed by the special turn, and in the other two types choose arbitrarily. At a member of $I$ give the two turns using the marked edge score $1$ and the other turn score $-1$. Outside $I$ use $-1$ throughout. By the piece path-length table these scores are no larger than the local contributions to the actual $B_C-2A_C$. Thus each base cycle still has new total weight at most $-3$. Independence gives new edge weights $1$ on the $|I|$ marked edges and $-1$ elsewhere.

Write $i=|I|$ and $j=|V(Q)|-i$. Keep only edges between $I$ and the remaining $j$ vertices. At each vertex of $I$ retain its marked edge and one further edge chosen independently and uniformly. The bipartite result has no cycle. A cycle would use one positive and one negative edge at every vertex of $I$, giving total weight zero. Thus it is a spanning forest with $(i+j)-2i=j-i$ components. Each of the other $j$ vertices with no incident marked edge initially has probability at least $1/8$ of being isolated. There are therefore at most $8(j-i)$ such vertices. Choose one incident marked edge at every vertex on that side having one. Each member of $I$ marked only one edge, so this gives a matching missing at most $i+j-2(j-8(j-i))=15(j-i)$ base vertices. The linear lower bound proves the claim. In particular, if all heavier pieces are independent seven-vertex pieces, singletons and triangles together outnumber them by at least $\eta n/15$.

The [layered examples](eg64-signed-density-butterfly.zh.md) show that the cycle score upper bound alone allows a difference of just $\Theta(n/\log n)$. Their expansions actually contain 16-cycles. The linear conclusion uses the small-boundary sets supplied by power-cycle avoidance in the host.
