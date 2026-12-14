# The degree deficit forced by a common odd divisor in bipartite pieces

[中文原文](bipartite-divisor-deficit.zh.md) · [Catalogue](../library.en.md#n007) · [Lean scope](../lean.en.md)

> Written result. No complete Lean proof is claimed.

Let $B$ be a finite connected simple bipartite graph with $n$ vertices, $m$ edges and at least one cycle, and let $r=m-n+1$. If the length of every simple cycle is divisible by the same odd integer $d\ge3$, then

$$m\ge d(r+1),\qquad m\le\frac d{d-1}(n-2).$$

The inequalities are equivalent. Equality holds precisely for the union of $r+1$ internally vertex-disjoint paths of length $d$ between two vertices, a $2d$-cycle when $r=1$. All these graphs attain equality. There is no restriction on the maximum degree.

**Proof.** Let $Z$ be the binary cycle space of dimension $r$. For an edge $e$ its indicator is a linear functional $s_e\in Z^*$. Bridges give zero functionals. The others span $Z^*$, since an even edge set with every indicator zero is empty. Every even edge set splits into edge-disjoint simple cycles, including at vertices of high degree. Thus $d\mid |F|$ for all $F\in Z$. Fix a nonzero functional $s$ and multiply the identity

$$2|F|=\sum_e(1-(-1)^{s_e(F)})$$

by $(-1)^{s(F)}$, then sum over $F\in Z$. Every nonzero linear functional takes both values equally often, so the right side reduces to $-2^r|\{e:s_e=s\}|$. Since $d$ is odd, the size of each nonzero class is a multiple of $d$. See the [cubic application of character counting on the cycle space](even-cycle-divisors.zh.md).

Partition each nonzero class arbitrarily into groups of $d$ edges. Record the coordinate functional of each group, allowing repetitions, obtaining $q$ vectors. They span a space of dimension $r$, and their sum is zero. For every $F\in Z$ the number of groups used is $|F|/d$, which is even by bipartiteness and oddness of $d$. Thus the all-ones coefficients give a nontrivial relation and $q\ge r+1$. Restoring the bridges gives $m\ge dq\ge d(r+1)$.

At equality there are no bridges and $q=r+1$. The vectors of group values of $F$ range over all even-weight vectors, since the image lies in the even-weight space and has dimension $q-1$. Taking just two groups therefore gives an even edge set of size $2d$. Every simple cycle has even length divisible by $d$, hence length at least $2d$. Any two groups together must form a simple $2d$-cycle. When $r=1$, connectivity and absence of bridges give exactly that cycle. Now assume $q\ge3$. At any vertex its degrees in any two groups sum to zero or two. Thus either just one group supplies two incident edges, or every group supplies exactly one. If $b$ vertices are of the latter kind, the degree sum gives

$$2(r-1)=2m-2n=b(q-2)$$

and hence $b=2$. Each group has degree one at these two vertices and degree zero or two elsewhere. It contains no cycle as it has only $d$ edges. Consequently each group forms one $d$-edge path between the two vertices and the paths have disjoint interiors.

**Constraint on counterexample constructions.** For $d=3$ this gives $3n-2m\ge6$. Thus in a piece of minimum degree at least two with just $k$ vertices of degree two and the rest of degree at least three, a common odd divisor of the cycle lengths implies $k\ge6+\sum_{d_B(v)>3}(d_B(v)-3)$. Any odd divisor greater than one gives this bound since $d/(d-1)\le3/2$. In particular, such bipartite pieces with two to five ports cannot exclude powers of two from all internal cycles by a common odd divisor. With $k=6$ attaining the bound and no higher-degree vertices, the only graphs are a 6-cycle and three three-edge paths with common ends. The case of different odd factors on different cycles lies outside this argument.

## A gap for 2-connected pieces

If $B$ is 2-connected and $m=d(r+1)$ fails, then $m\ge d(r+3)$. In fact $B$ is bridgeless, so $q=m/d$. It suffices to exclude $q=r+2$. The group values of even edge sets form a binary space $U$ of length $q$ and dimension $r$. Its orthogonal complement has dimension two and contains the all-ones vector. Take an orthogonal vector other than zero or all ones. Split the groups into its support $S$ and complement $T$. Independence of the two parity conditions means $U$ consists precisely of the vectors having even weight separately on $S,T$.

If a simple cycle used both classes of edges, keeping its group vector on $S$ and setting it to zero on $T$ would still give a vector of $U$. This would be a nonempty proper edge subset of the cycle with all degrees even, which is impossible. But any two edges of a 2-connected graph lie on a common simple cycle. Subdivide both once, preserving 2-connectivity, join the two new vertices by two internally disjoint paths and undo the subdivisions. Since $S,T$ are both nonempty, this rules out the case.

## Exact port counts for subcubic pieces

Suppose $B$ is connected of minimum degree two and maximum degree at most three. Use every degree-two vertex as a port. Among such graphs with some common odd divisor $d\ge3$ of all cycle lengths, the possible port counts $k$ are **exactly $6$ and every $k\ge10$**. For $k\le11$ the list is explicit.

- At $k=6$ there is a 6-cycle or a family of three internally disjoint paths of length three sharing both ends.
- At $k=10$ or $11$ join two disjoint six-port pieces from that list by a path of length one or two respectively. Its ends are originally bivalent vertices of the pieces. At $k=10$ a 10-cycle is also possible.

We always have $m=3r+k-3$. For $d\ge5$, the inequality $m\ge d(r+1)$ gives $k\ge(d-3)r+d+3$. Thus $k\le11$ requires $d=5,r=1$, giving the 10-cycle. Now take $d=3$. Let $t$ be the number of cyclic blocks and $b$ the number of bridges. Cycle rank is additive over blocks. Applying the first bound in each gives $m\ge3(r+t)+b$, or $k\ge3(t+1)+b$. With just one cyclic block there are no bridges by minimum degree two, since otherwise the block tree would have a leaf outside the cycle-containing part. Thus $k$ is a multiple of three, and the preceding section excludes $k=9$.

Two cyclic blocks cannot share a vertex, since its degree would be at least four. Thus $t\ge2$ implies at least one bridge and $k\ge10$. For $k\le11$ we must have $t=2$. The edge count of each block is divisible by three, so $b\equiv k\pmod3$. Hence $k=10,11$ give $b=1,2$ respectively and both blocks attain equality. All bridges form a single path between the two blocks, since there are no leaves outside them. This proves the list. Conversely one may join two 6-cycles by a bridge path of any length $s\ge1$, giving $k=s+9$ while all simple cycles remain 6-cycles. The classification makes no assumption about cycles passing through different pieces after external attachment.

## Every pairing of the three-arm equality pieces forces a power cycle

Let a finite simple graph consist of a nonempty family of vertex-disjoint $\Theta(3,3,3)$ pieces and any perfect matching of all degree-two ports. Matches within one piece and multiple matching edges between two pieces are allowed. The resulting graph contains a simple power cycle, even without bipartiteness.

Each piece has three arms $x a_i b_i y$, $i=0,1,2$. Color the $a$ ports one color and the $b$ ports the other. The table gives available lengths of simple paths between the ports. The last column includes one matching edge.

| Port pair | Local lengths | Including a matching edge |
|---|---|---|
| Same color, different arms | $2,4,6$ | $3,5,7$ |
| Opposite colors, same arm | $1,5$ | $2,6$ |
| Opposite colors, different arms | $3,5,7$ | $4,6,8$ |

For instance $a_0,a_1$ use two edges via $x$, four via $b_0 y b_1$ or six via $x a_2 b_2 y b_1$. Opposite ports $a_0,b_0$ on the same arm are adjacent and can also go via $x a_1 b_1 y$. Opposite ports $a_0,b_1$ on different arms can go via $x a_1$, $x a_2 b_2 y$ or $b_0 y b_2 a_2 x a_1$.

Contract the pieces to get a base with the matching edges. Within a piece an opposite-color match on the same arm is impossible by simplicity. An opposite-color match between arms closes a three-edge path to a 4-cycle. At least two same-color matches inside a piece must include one between two $a$ ports and one between two $b$ ports. If they use the same pair of arms, say $a_0a_1,b_0b_1$, the middle edges complete a 4-cycle. Otherwise relabel them $a_0a_1,b_0b_2$. Then $a_0 x a_2 b_2 b_0 y b_1 a_1 a_0$ is an 8-cycle. We may therefore assume each piece has at most one internal match, between same-color ports on different arms. After deleting loops from the base, every arm of each piece still has at least one port joined to the exterior.

Take a longest simple path in the loopless base. At an end $v$ choose three base edges on distinct arms. All their other ends lie on the path. Call them $p,q,r$ in path order, allowing coincidences. From $v$ to $q$ use the middle edge, or the first or third edge followed by the path to $q$. This gives three internally vertex-disjoint paths with distinct first edges, allowing one-edge paths for parallel edges. Give each base edge $e$ the binary value $1+c_1(e)+c_2(e)\pmod2$, where $c_1,c_2\in\{0,1\}$ are the local colors of its ports. Two paths have value sums of the same parity and form a simple base cycle of even value sum, possibly a pair of parallel edges.

Expand the base cycle using independent internal choices from the table. Every choice has even total length, since the parity of each internal path is the color difference at its ends and each matching edge contributes one. The visited pieces are vertex-disjoint, so the expansion is simple. At $v$ it turns between arms, so at least one increment set is $\{0,2,4\}$. The others are $\{0,2,4\}$ or $\{0,4\}$. Starting with $\{0,2,4\}$ and adding the others successively covers every even increment up to the maximum. Thus if the shortest and longest expansions have lengths $L,M$, every even length in $[L,M]$ occurs. In the last column each maximum is at least twice its minimum, so $M\ge2L$. As $L\ge4$, the interval contains a power of two.

The same proof is local. It suffices to have a nonempty family of disjoint three-arm pieces with matching edges between pieces using at least one port on each arm of each piece. Other vertices, edges and unused ports may be ignored. The longest-path end still has a base edge available on each of three distinct arms. This includes having just three ports per piece matched to other pieces.

Thus in a mixture of 6-cycles and three-arm pieces with simple contracted base, suppose three-arm pieces occur and each is adjacent to at most one 6-cycle piece. After deleting all 6-cycle pieces, every arm still has a port joined to a different three-arm piece, giving a power cycle directly. In particular this applies with just one 6-cycle or when all 6-cycles are pairwise at distance at least three in the base. No global coloring is required.

When these three-arm pieces are mixed with single 6-cycles and the matched graph is bipartite, the [factor-four reduction for a hexagon factor](hexagon-factor-reduction.zh.md) still applies. Orient the matching edges consistently with the global bipartition. In each three-arm piece same-color ports have connections of lengths two and four, and opposite-color ports have a connection of length three or both one and five. These are all the local choices required by the reduction. An internal opposite-color match gives a 4-cycle, and parallel edges with the same direction give an 8-cycle. Otherwise a smaller simple graph of minimum degree at least three results, with every base cycle expandable to exactly four times its length. For three-arm pieces alone the present argument gives a power cycle directly, independently of the conjecture on smaller graphs.
