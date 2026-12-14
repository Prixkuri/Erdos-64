# Exact expected counts of simple cycles by length after expanding vertices into cubic paths

[中文原文](eg64-cubic-path-expansions.zh.md) · [Catalogue](../library.en.md#n057) · [Lean scope](../lean.en.md)

> Written result. No complete Lean proof is claimed.

Let $G$ be a finite simple graph of minimum degree at least three. At each vertex $v$ of degree $d$ place a path on $d-2$ vertices. Attach the $d$ original incident edges to the path so that all new vertices are cubic. For $d\ge4$ each end receives two external edges and each internal vertex one. For $d=3$ keep a single vertex with all three external edges. At each vertex permute its incident edges uniformly in the $d$ slots from left to right, independently across vertices. Denote the result by $G^*$.

The graph $G^*$ is simple cubic on $2|E(G)|-2|V(G)|$ vertices. If $G$ is 2-connected then **every** $G^*$ is 2-connected. Indeed deleting a vertex on the path replacing $v$ leaves all other original vertices and their paths connected by the original edges of $G-v$. Any surviving segment of the cut path contains one of its original ends with an external edge to that connected part.

## When does a closed trail lift to one simple cycle?

Take a nonempty closed trail $T$ in $G$, using each edge at most once. Count trails by cyclic edge order up to reversal and change of starting point. Put $t=|E(T)|$. At each visited vertex $v$ let $2j_v$ count the incident edges used. Cyclic order specifies $j_v$ pairs of edges, the turns. To traverse this trail in $G^*$ one must connect the actual external edges of each turn along the replacement path, taking zero steps if they meet at one vertex. Given the slots, each connection is unique.

Put $d=d_G(v),j=j_v$. Index slots from left to right. The path vertex receiving slot $a$ has index
$$
        f_d(a)=\min\{d-2,\max\{1,a-1\}\},\qquad 1\le a\le d .
$$

Write the selected $2j$ slots in order as $a_1<\cdots<a_{2j}$. Realizing all turns by vertex-disjoint segments is equivalent to the pairing being exactly $(a_1,a_2),(a_3,a_4),\ldots$. Necessity follows from disjointness of intervals on a line. For sufficiency consider slots sharing path vertices. For $d\ge4$ repeated path vertices occur only at the two leftmost and two rightmost slots. If both slots at one end are selected, they form precisely the first or last pair in selected order and cannot be split between two segments. For $d=3$ there is just one turn.

Conditional on the selected slots the trail induces a uniform perfect pairing on them. Just one pairing works, so the probability is $1/(2j-1)!!$, independent of the selected slots. On success the extra steps at $v$ number
$$
      \ell_d(a_1,\ldots,a_{2j})
       =\sum_{k=1}^j\big(f_d(a_{2k})-f_d(a_{2k-1})\big).
$$

Define
$$
  F_{d,j}(z)=
   \frac{\displaystyle\sum_{1\le a_1<\cdots<a_{2j}\le d}
                   z^{\ell_d(a_1,\ldots,a_{2j})}}
        {\binom d{2j}(2j-1)!!}.
$$

Let $N_q(G^*)$ count simple cycles of length $q$, again unoriented and without a starting point. For every $q\ge3$,
$$
 \boxed{\displaystyle
 \mathbb E N_q(G^*)=[z^q]\sum_T z^{|E(T)|}
                   \prod_{v\in V(T)} F_{d_G(v),j_v}(z).}
$$

Indeed each simple cycle in $G^*$ uses some original edge since each replacement is a tree. Contracting the replacement paths along the cycle gives a nonempty original closed trail and its turns at every visit. Conversely if the disjointness test succeeds on each path for a given trail, all connecting segments and original edges in the trail's cyclic order form one simple cycle. This correspondence includes multiple visits to the same original vertex. Multiply the independent vertex contributions for fixed $T$ and sum to get the formula.

For example, any fixed original simple cycle always lifts. At a vertex of degree $d$ its mean number of added steps is $(d-3)(d+4)/(3d)$. Each internal path edge corresponds to a cut after a prefix of slots of size $a=2,\ldots,d-2$. A random pair of original edges straddles that cut with probability $a(d-a)/\binom d2$. Summing over cuts gives the expression.

**All lengths to which a closed trail can lift.** With freedom to choose the arrangements at each vertex, a given $T$ attains every integer from the lower to the upper endpoint
$$
   t+\sum_{v\in V(T)}\max(0,j_v-2)
   \quad\text{to}\quad
   t+\sum_{v\in V(T)}(d_G(v)-2-j_v).
$$
It suffices to determine the positive-coefficient exponents of $F_{d,j}$. For $d=3$ the only exponent is zero. For $d\ge4$ only the two path ends among $j$ vertex-disjoint segments can carry zero-step segments. The added length is at least $\max(0,j-2)$. For $j=1$ take two slots at the same end. For $j\ge2$ take both slots at each end and pair $2j-4$ consecutive internal slots in adjacent pairs. Both attain the lower bound. The segments together use as many path vertices as their total added length plus $j$, giving the upper bound $d-2-j$. For $j=1$ use the whole path. For $j\ge2$ partition all path vertices in order into $j$ nonempty intervals, each end interval with at least one vertex and each other interval with at least two. This needs at least $2j-2\le d-2$ vertices and is feasible. Use slots at the two ends of each interval, taking both slots at a path end in a singleton interval. This attains the upper bound. Any $2j$-subset of slots can be transformed into any other by moving a single slot to a vacant adjacent one repeatedly, since each can be shifted to the leftmost $2j$ slots. Each move changes one ordered position and changes the sum of path distances by at most one. Thus every intermediate integer occurs. One can prescribe slots and turn pairings independently across vertices. Summing the resulting integer intervals gives the global assertion.

## A power-of-two cycle criterion and a closed form at degree four

Sum the formula over $q\in\{4,8,16,\ldots\}$ and call the finite sum $W(G)$. If $W(G)<1$ at least one cubic expansion has no simple power-of-two cycle. A 2-connected input also ensures 2-connectivity of the chosen cubic graph. Thus if all cubic graphs have simple power-of-two cycles, every finite simple graph of minimum degree at least three satisfies the explicit closed-trail weight inequality $W(G)\ge1$. Checking this requires closed trails with ordered turns. Counting original simple cycles alone misses repeated visits to original vertices in projection. See [cycles and cycle pairs under a one-vertex split with a joining edge](eg64-splitting-a-high-vertex.zh.md) and [the obstruction to preserving individual cycle lengths with fixed pieces](eg64-rigidity-of-a-cubic-vertex-replacement.zh.md).

For $\Delta(G)\le4$, a closed trail visiting a degree-four vertex visits it once or twice. Suppose $a$ degree-four vertices are visited once and $b$ twice. On a single visit the two slots are on the same side of the replacement edge in two choices and on opposite sides in four, giving zero or one added step respectively. A double visit must pair the slots separately at each end, with success probability $1/3$ and no added steps. Hence the contribution of $T$ to $W(G)$ is exactly
$$
      3^{-b}\Pr\{t+\operatorname{Bin}(a,2/3)\in\{4,8,16,\ldots\}\}.
$$

If $G$ itself has no power-of-two cycle, the interval $[t,t+a]$ contains at most one power of two. Indeed $a\le t$, so two powers require $t=a$ and $t$ itself a power. Then all $t$ visits of the trail are at different degree-four vertices and the trail is already a simple power-of-two cycle in $G$. Thus if there is a unique power $P$ in the interval, the term equals $\binom a{P-t}2^{P-t}/3^{a+b}$. It is zero if there is none. This expectation criterion still requires a bound on the sum over all closed trails.

## Finite verification

For $K_5$ and wheels with rims of length five and six, enumerate the unoriented unrooted closed trails in the original graph and compute the product formula. Separately enumerate expanded graphs from all local arrangements and directly search for simple cycles in each. The table identifies arrangements up to path reversal and permutations of the two slots at one end while keeping the original edge labels. Each arrangement has the same weight in the original probability space. The check compares the expectations at all lengths. The table displays those for four- and eight-cycles. Run [verify_cubic_path_expansions.py](../../computations/verify_cubic_path_expansions.py) in `computations/` to reproduce it.

| Original graph | Nonempty closed trails | Expansion arrangements | $\mathbb E N_4$ | $\mathbb E N_8$ |
| --- | ---: | ---: | ---: | ---: |
| $K_5$ | 259 | 243 | $65/27$ | $920/81$ |
| Five-cycle rim with hub | 41 | 15 | $3$ | $14/3$ |
| Six-cycle rim with hub | 107 | 90 | $14/5$ | $12$ |

The last wheel allows three visits at the degree-six hub, so the check includes closed trails using three turns simultaneously. The projection correspondence and independence above prove the formula at arbitrary orders.

## Arbitrary cubic trees and the exact condition for preserving length parity

Alternatively choose at each original vertex any tree with $d$ leaves and all nonleaves cubic, with the leaves as labeled slots. To reattach the original graph, remove the marked leaves and attach each original edge to the former neighbor of its marked leaf. The $d-2$ retained internal vertices form a tree. After deleting an internal vertex every remaining branch has an original external edge to $G-v$. Indeed an internal vertex farthest in that branch from the deleted vertex originally had at least two marked leaf neighbors. Thus 2-connectivity again persists at each replacement.

**Turn success probability is independent of the tree shape.** Fix any $2j$ marked leaves. Keep tree edges separating the chosen leaves into two odd parts. Each internal vertex is incident with an even number of kept edges since its branches partition an even number of selected leaves. Its original degree is three, so the number is zero or two. Exactly the selected marked leaves have degree one. The retained edges thus form $j$ vertex-disjoint paths. Conversely any vertex-disjoint path family joining the chosen leaves in pairs must use the unique edge of each odd tree cut and avoid each even one, since each edge can be used at most once. Thus exactly one pairing is feasible, and the extra length is precisely the number of **internal edges** splitting the selected leaves into odd parts. Assigning the original edges randomly to fixed slots still gives turn success probability $1/(2j-1)!!$.

Thus the expectation formula holds for any such tree shapes with the count of internal odd-cut edges replacing $\ell_d$. In particular the **expected total number of simple cycles is identical for all tree shapes** since evaluating the local polynomials at $z=1$ leaves only the pairing probabilities. Expected counts at individual lengths generally depend on shape. To control the maximum extra length per turn, take a full binary tree of $d$ leaves and height at most $\lceil\log_2 d\rceil$ and suppress its degree-two root. Such a tree can be obtained by pruning surplus sibling pairs on the last level of a complete binary tree so the leaves lie on at most two adjacent levels. Leaf distances are at most $2\lceil\log_2d\rceil-1$. Thus each turn adds at most $2\lceil\log_2d\rceil-3$ steps in the replacement tree.

**A tree adding an even number of steps to every turn exists exactly when $3\mid d$.** All neighbors of marked leaves must lie on one side $X$ of the internal tree's bipartition, and this suffices. Every vertex on the other side $Y$ retains degree three in the internal tree, so the internal edge count is both $3|Y|$ and $|X|+|Y|-1$. Hence $d=|X|+|Y|+2=3(|Y|+1)$. Conversely start with one internal vertex and three slots. Choose any slot on side $X$ and change it to an internal edge to a new $Y$ vertex. Join that vertex to two new $X$ vertices, each with two slots. This adds three slots and keeps all slots on side $X$. Thus when each original degree is a multiple of three, choose cubic trees making every expanded cycle have the same parity as its projected closed trail, which may still revisit original vertices.

Finally for $d\ge4$ no such tree can make every extra length divisible by a fixed $k\ge3$. Take an internal edge $uv$ and choose one marked leaf in each of the two other branches at each of $u,v$, for four leaves. Both pairings crossing $uv$ have total path length two greater than the pairing internal to the two sides. Removing the two leaf arms for each pair preserves this difference of two. Any common positive divisor of all extra lengths must therefore divide two.

## Global parity preservation and bipartite cubic expansions

In one piece color the internal tree with $X,Y$ and give each slot the color of its leaf's neighbor. Suppose we want $p$ slots of color $X$ and $q$ of color $Y$, with $p+q=d\ge3$. Such a tree exists exactly when $p\equiv q\pmod3$. Necessity follows from $3|X|=p+e,\ 3|Y|=q+e$ where $e$ is the number of internal edges. For sufficiency induct on $d$. With three slots they all have the same color. For $d\ge4$ swap colors to have $p\ge2$ and first realize $p-2,q+1$. Replace one $Y$ slot by an internal edge to a new $X$ vertex and place two $X$ slots there. Slots can then receive any prescribed original edges of their color.

This gives two global criteria allowing independent tree shapes and attachments.

* A **bipartite cubic expansion** exists exactly when one can orient the original edges with outdegree minus indegree divisible by three at every vertex, equivalently a nowhere-zero flow modulo three. For necessity orient original edges of the bipartite expansion from their $X$ ends to their $Y$ ends. Conversely at each vertex put outgoing edges in $X$ slots and incoming ones in $Y$ slots. For example with all original degrees even, orient along an Euler circuit in each component.
* An expansion where **every expanded simple cycle has the parity of its projected closed trail** exists exactly when one can sign original edges by $\varepsilon_e\in\{-1,1\}$ with incident sign sum divisible by three at each vertex. Given a signing, use slots of the same color at both ends according to each edge's sign. The parity of a turn's added length is the number of its two slots colored one modulo two. Summing over a closed trail, contributions from the ends of each original edge cancel. Conversely choose any two-coloring of each internal tree and let $c_e\in\{0,1\}$ be the sum modulo two of the slot colors of an original edge. Every original simple cycle automatically lifts to a simple cycle, hence $\sum c_e=0\pmod2$ along every original simple cycle. Fix a spanning forest and work from the roots, flipping colors of entire pieces so the two ends of each forest edge agree. Each nontree edge's fundamental cycle guarantees agreement at its ends too. Assign a sign to each original edge by that common color. The slot congruence at each vertex gives the condition.

These criteria impose opposite and equal colors respectively at the two slots of each original edge. If the original graph is bipartite, flipping all slot colors on one side interchanges the two color assignments.
