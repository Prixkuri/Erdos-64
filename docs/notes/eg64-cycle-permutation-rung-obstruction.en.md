# Large power cycles in nonaffine matchings of two cycles can require linearly many matching edges

[中文原文](eg64-cycle-permutation-rung-obstruction.zh.md) · [Catalogue](../library.en.md#n070) · [Lean scope](../lean.en.md) · [Computations](../../computations)

> Written and computational evidence. No complete Lean proof is claimed.

The nonaffine family of the title, the alignment gap bounds and the common interval criterion have written proofs. The local restriction for two open paths of at most 20 vertices each and the result for all permutations at track length 28 rely on finite enumerations.

## With alternate positions aligned, one extra matching edge suffices

**Theorem.** Take two cycles of length $2m$ with $m\ge2$, numbered $A_j,B_j$ in corresponding directions. Keep every edge $A_{2i}B_{2i}$ and add any one edge $A_{2i+1}B_{2p+1}$ between odd positions. This subgraph already has a simple power cycle. All other odd vertices may have degree two. In particular the conjecture holds at all orders for perfect matchings between two cycles aligned at every even position and paired by an arbitrary permutation on the odd positions.

By a simultaneous even shift and reflection if necessary, the endpoints can be written as $A_1,B_{2d+1}$, with $d$ the shorter distance from $i$ to $p$ modulo $m$, $0\le d\le m/2$. If $d=0$ use a neighboring even matching edge to make a 4-cycle. If $d=1$ use the intervening even matching edge for another 4-cycle. For $d\ge2$ a whole interval of simple even cycle lengths occurs.

$$[2d+4,\ 4m-2d+2]\cap 2\mathbb Z.$$

For any $0\le j\le m-d-1$, go backward along the first track from $A_1$ to $A_{-2j}$, cross to $B_{-2j}$ on the aligned edge, proceed forward to $B_{2d+1}$ and close with the extra edge. This has length $2d+4+4j$. Replacing $B_2B_3B_4$ on the second track by $B_2A_2A_3A_4B_4$ adds exactly two. The integer interval from $-2j$ to $2d+1$ has span at most $2m-1$, so its coordinates are distinct modulo $2m$. None of $A_2,A_3,A_4$ occurs on the original first-track segment. Thus both walks give simple cycles. Varying $j$ fills the claimed interval. For $d=2$ the lower endpoint is eight. For $d\ge3$ we have $m\ge6$ and $4m-2d+2\ge2(2d+4)$, so the interval contains a power of two. Each cycle uses at most four cross edges. An independent small-order check for all 959 pairs $(m,d)$ with $2\le m\le60$ verified adjacency, distinctness and interval coverage in the actual vertex orders of 50,578 cycles.

**Larger gaps between aligned edges.** Suppose two $n$-cycles have aligned edges at corresponding positions with successive gaps at most $h$ in cyclic order. Suppose also that another cross edge can be written, after choosing orientation, as $A_uB_{u+D}$ where $D$ is even, $2h^2\le D\le n/2$ and $n\ge12h+4$. The graph realizes every even length in

$$[D+2h+2,\ 2n-D-2h+2]\cap 2\mathbb Z$$

and in particular a power of two. Choose an aligned edge inside the complementary arc from $u+D$ to $u$ as the turning point, with forward distance $a$ to $u$. Go backward from $A_u$ to the turn, switch tracks, go forward to $B_{u+D}$ and close along the extra edge, giving base length $D+2a+2$. The complementary arc has length at least $n/2>2h$. Available values of $a$ start at most at $h$, end at least at $n-D-h$ and have successive gaps at most $h$. The other open arc of length $D$ has at least $\lfloor D/h\rfloor-1\ge2h-1$ available switch coordinates. Switch at any even number of these in order to end at the required endpoint. None occurs in the initial backward segment, so the cycles remain simple. The even increments at each $a$ run from zero through at least $2h-2$, filling all even gaps between successive base lengths. Finally $2n-D-2h+2\ge 2(D+2h+2)$ follows from the assumed bounds.

Thus for fixed $h$, sufficiently large **bipartite** matchings between two cycles with consecutive alignment gaps at most $h$ have power cycles. Both tracks are even, and one aligned edge puts their two-colorings in opposite phases, forcing the indices of every cross edge to have equal parity. A matching edge with short displacement at least $2h^2$ is handled above. Otherwise all absolute displacements are below $2h^2$. If there were arbitrarily large counterexamples of this fixed bandwidth, take a local limit of the two tracks rooted at a uniform coordinate. This gives two integer paths with a full matching of bounded offsets. The [bounded-offset two-track theorem](bounded-offset-bipartite-edge-cover.en.md) gives a finite power cycle, still simple in sufficiently large finite graphs, a contradiction. This last argument applies at sufficiently large orders. The alternate-alignment theorem at the start covers all orders.

## Power cycles of logarithmic length for bounded alignment gaps

**Theorem.** Fix an integer $h\ge1$. Join two cycles of length $n$ by any perfect matching. Suppose some choice of origins and directions gives cyclic gaps at most $h$ between successive indices where $A_iB_i$ is a matching edge. For sufficiently large $n$ the graph contains a simple power cycle of length at most $C_h\log n$. Odd track lengths and nonbipartite matchings are allowed. The proof does not make $C_h$ or the order threshold explicit.

**Small coordinate displacements.** If no such constants existed, choose a sequence with $n\to\infty$ in which graph $j$ lacks power cycles of length at most $j\log n$. Observe both labeled tracks from a uniform coordinate. Pass to a subsequence so that for the short displacement $d$ of a random matching edge each tail probability $\Pr(d>r)$ converges for integer $r$. If those limits tend to zero as $r\to\infty$, the displacement distributions are tight. A further subsequence then gives a full matching on two integer tracks invariant under simultaneous translation. Both sides have the same absolute displacement law, so at each fixed coordinate the partners on both sides almost surely lie at finite distance. Take the countable intersection over the integers. The [stationary two-track edge cover theorem](bounded-offset-bipartite-edge-cover.en.md) gives a finite power cycle almost surely in the limit. Some fixed finite coordinate window contains a witness with positive probability. This yields bounded power length in the finite graphs, a contradiction.

**Reserving independent intervals for rerouting.** Otherwise some $\eta>0$ gives, above every fixed threshold, at least $\eta n$ matching edges of greater short displacement for all sufficiently late terms. Set $d_0=(2h+4)h$. Partition the coordinate circle into $r=\lfloor n/B\rfloor$ consecutive intervals of sizes in $[B,2B]$, for a large fixed integer $B$ chosen below. Independently give each interval a fair bit and select it only if its bit is one and the eight intervals on each side all have bit zero. Each has selection probability $p=2^{-17}$, and intervals at cyclic interval distance greater than sixteen have independent selection events. Reserve for each selected interval its own region on both tracks, consisting of that interval and the $4B$ coordinates immediately to its left. The regions are disjoint since selected intervals have at least eight unselected intervals between them.

An edge of short displacement greater than $40B$ joins intervals at distance greater than sixteen. Thus the expected number of these edges with both intervals selected is at least $p^2\eta n$. Fix a choice attaining at least the expectation. Greedily thin these edges so that within any selected interval retained port coordinates differ by at least $d_0$, even on different tracks. Each coordinate originally has at most two matching endpoints, so selecting an edge rules out at most $8d_0+2$ edges including itself. Contract the selected intervals to quotient vertices with retained matching edges as quotient edges. This gives a loopless multigraph with at most $n/B$ vertices and at least $p^2\eta n/(8d_0+2)$ edges. Choose $B\ge d_0$ large enough in advance that the edge count exceeds eight times the vertex count. It remains constant for given $\eta,h$, so the previous bound for lengths exceeding $40B$ applies.

Within each reserved region two-color track $A$ by parity in its unwrapped integer coordinates and give track $B$ the opposite coloring. Track edges and aligned edges inside have differently colored endpoints, since each region is a proper interval even for odd $n$. Independently flip the colors of whole regions with equal probabilities and retain quotient edges with differently colored endpoints. Their ends are in distinct quotient vertices, so some choice retains at least half the edges. Two parallel quotient edges give a 2-cycle. Otherwise in the resulting simple graph repeatedly remove vertices of degree at most two. A nonempty subgraph of minimum degree three remains since the average degree exceeds four. Breadth first search at least doubles layer sizes until a repetition, giving a simple quotient cycle of length $s=O(\log n)$. Each expansion below is even because every actual edge used joins opposite colors.

**Filling path lengths between actual endpoints.** When the quotient cycle visits an interval let its port coordinates be $x<y$. Write $k=y-x$, so $d_0\le k\le2B$. Go backward on the track of $x$ to an aligned position $x-t$ with $1\le t\le4B$, switch tracks and proceed forward to $y$. Switch at any subset of the aligned positions in $(x,y)$ giving the required final track. With $v$ intermediate switches the length is $k+2t+1+v$. The endpoints fix the parity of $v$, which ranges from zero or one to the largest integer of that parity at most the number of aligned interior positions. There are at least $\lfloor k/h\rfloor-1\ge 2h+3$ such positions, giving an even-step range of span at least $2h$. The turning distances $t$ have minimum at most $h$, maximum at least $4B-h$ and successive gaps at most $h$. The resulting lengths fill one parity throughout an interval with minimum at most $k+2h+2$ and maximum at least $k+8B-2h+1$. The backward and forward parts overlap in coordinates only on $[x-t,x]$ where they use opposite tracks. The remaining coordinates are traversed in one direction, using one actual vertex on each track at every intermediate switch. The path is simple and confined to the reserved region.

Add one to both endpoints of each length interval for the next quotient edge. Since $B\ge d_0$ and $k\le2B$, the long endpoint is at least twice the short one. Choices in different regions are independent, so total length runs through every even number from some even $L$ to at least $2L$. For a 2-cycle the two connectors also lie in different regions. The smallest power of two at least $L$ is therefore a simple cycle length. Each interval costs $O(B)$ steps, giving $O(B\log n)$ total length, contradicting the chosen sequence. This proves the theorem.

**Logarithmic order is sharp already at $h=2$.** For large $n=2m$ start with just the tracks and aligned edges at every even position. A simple cycle of length $L<n$ cannot wind around the circle since each step changes the coordinate by at most one. It lies in the unwrapped two-track ladder and consists of two aligned edges with the intervening track segments, of length $4k+2$. In detail, each vertical cut crosses just two track edges. A finite cycle must use both at every cut between its leftmost and rightmost coordinates, so it switches only at the extremes.

Take $L=\lfloor(\log_2 n)/2\rfloor$. Greedily add a matching between odd positions on the two sides, keeping every cycle using any added edge longer than $L$. It suffices to add edges whose endpoints are at distance at least $L$ beforehand. If a maximal matching still leaves odd vertices $u$ on $A$ and $v$ on $B$ unmatched, all unmatched odd vertices on $B$ are in the ball of radius $L-1$ around $u$. Choose an odd vertex $y$ of $B$ outside the balls of radius $L+1$ around $u,v$. Each ball has at most $1+3(2^{L+1}-1)=O(\sqrt n)$ vertices, so this is possible. The vertex $y$ is matched to an odd $x$ on $A$. Delete $xy$ and match $uy,xv$. A cycle using just one new edge must cross between two formerly distant sets at distance greater than $L$ on its other path. If it uses both, the other paths either each cross between the sets or join $u,v$ and $x,y$ respectively. In the latter case $x,y$ are at distance at least $L$ after deletion, since a shorter path would have given an old cycle of length at most $L$ through the previously added matching edge $xy$. Thus each augmentation preserves the exclusion and increases the matching size by one. Extend greedily to maximality again and repeat to reach a perfect matching. The shortest power cycle is longer than $L$, and the all-order alternate-alignment theorem guarantees one exists. The worst shortest power-cycle length in this class is therefore $\Theta(\log n)$.

### One Hamilton cycle or several pairs of long paths

The logarithmic upper bound also applies to the following cubic graphs. Suppose a Hamilton cycle has length $2n$ and consecutive labels, with coordinates $i$ and $i+n$ corresponding in the two halves. If the positions of diametral chords have consecutive gaps at most a fixed $h$ modulo $n$, then for sufficiently large $n$ there is a power cycle of length $O_h(\log n)$. The other chords may pair vertices arbitrarily, even within one half.

More generally fix $h$ and take a sequence of cubic graphs of orders $N\to\infty$. Each has pairs of mutually vertex-disjoint actual paths, the two paths of a pair equal in length with corresponding coordinates increasing left to right. In every $h$ consecutive coordinates at least one has the two vertices joined by an actual edge. Suppose for each fixed $M$ the vertices outside these paths together with those on paths of length at most $M$ number $o(N)$. The sequence eventually has power cycles of length $O_h(\log N)$, with a uniform interpretation over sequences in the limiting contradiction. Precisely, there is no sequence satisfying these path coverage conditions in which the shortest power-cycle length divided by $\log N$ tends to infinity, counting an absent power cycle as infinite length.

After removing the endpoints of the paths from consideration, every interior vertex has exactly one edge besides its two track edges. Those extra edges between interior vertices form a matching. The number of endpoints missing from this matching is $o(N)$ since uncovered vertices, path endpoints and their original neighbors total $o(N)$. For a matching edge within a pair of paths use the absolute coordinate difference as its displacement, allowing both ends on the same track. Assign infinite displacement to edges between different pairs. If the displacements at a uniform random root are tight, a typical limiting root component has only the two tracks, with every interior vertex matched to its own track or its partner. The alignment condition gives probability at least $1/h$ of a match to the other track. The root law is invariant under shifts along the tracks and across the matching, since the fractions of path ends and unmatched vertices vanish. One can also close each path artificially only for shifting the root. The [finite neighboring tracks corollary for stationary matchings](eg64-zero-density-neighbour-rails.zh.md) rules out almost sure absence of finite power cycles in this limit.

If displacements are not tight, take a subsequence and fixed $\eta>0$ giving at least $\eta N$ matching edges above each fixed threshold, always counting edges to other pairs. Use the fixed $B$ from the previous argument and partition each path pair into intervals. Allow only intervals at least ten intervals from both ends as candidates. Bounded-length short paths and the $O(B)$ end coordinates removed per pair total $o(N)$ and do not affect the positive proportion of long edges. Use independent bits across pairs and the original eight-interval separation rule within each pair. The quotient edge estimate, turns in reserved regions, two-coloring and logarithmic even-cycle argument all apply. Opening a Hamilton cycle at the two seams of its halves gives one such pair of long paths. The two edges across the seams need not be used.

## A nonaffine permutation and the spectrum for four matching edges

Let $n=2m\ge8$. Number the vertices of two $n$-cycles $R_j,B_j$, join consecutive indices on each cycle and add the matching $R_jB_{\pi(j)}$ where

$$\pi(2i)=2i+1,\qquad \pi(2i+1)=2i.$$

Indices are taken modulo $n$. The successive image differences alternate between $-1,3$, so this permutation is not of the form $j\mapsto aj+b\pmod n$. Below only edges between the two base cycles count as matching edges.

**Theorem.** The length set for simple cycles using exactly four matching edges in this graph is

$$\{4k-2:3\le k\le m\}\ \cup\ \{n,n+2,n+4,n+6,n+8\}.$$

In particular for $n=2^a+2$, $a\ge4$, there is no power cycle using exactly four matching edges. The only power cycle lengths in the graph are $4$ and $2^{a+1}$. Every 4-cycle uses exactly two matching edges, while a $2^{a+1}$-cycle uses at least $2^{a-1}=(n-2)/2$, and this minimum is attained. Thus no constant bound on matching edges suffices to find a power cycle longer than four in this family.

## Classifying all simple cycles by consecutive pairs of positions

Block $i$ has $R_{2i},B_{2i}$ on its left and $R_{2i+1},B_{2i+1}$ on its right. It induces a $K_{2,2}$ with like colors joined by track edges and unlike colors by matching edges. Two like-color track edges join the right of a block to the left of the next. Call this pair a seam. For a simple cycle let $s_i\in\{0,1,2\}$ count its edges in seam $i$. The cycle crosses the boundary of each block evenly, so $s_{i-1}+s_i$ is even and all $s_i$ have the same parity.

* **Some seam unused.** If none is used, the cycle is a single block 4-cycle with two matching edges. Otherwise connectivity makes the cycle traverse $k$ consecutive blocks, $2\le k\le m$, using both edges in each of the $k-1$ intervening seams. Each end block joins two endpoints on the same side, possible only by a two-step path in $K_{2,2}$ with exactly one matching edge. Each intermediate block joins two left and two right ends, each already incident with one seam edge. Thus the block contributes a perfect matching. Straight connections use no cross edges and a swap uses two. Both ends join the strands, so all such choices give one simple cycle. It has length $2(k-1)+4+2(k-2)=4k-2$ and matching edge count $2+2u$ for any $0\le u\le k-2$.
* **Every seam used twice.** Each block again contributes a perfect matching. An even number of swaps closes into two cycles, and an odd number gives one simple cycle of length $2n$. With $u$ swaps it uses $2u$ matching edges, never exactly four for a single cycle.
* **Every seam used once.** Each block contributes a simple left-to-right path of length one or three. With $t$ three-step blocks the total is $m+(m-t)+3t=n+2t$. Let $u$ count three-step blocks entering and leaving in the same color, and $v$ one-step blocks changing color. A three-step path uses two matching edges for equal colors and one for different colors. A one-step path uses one for different colors and none for equal colors. Thus $r=t+u+v$ matching edges occur, with $0\le u\le t$ and $0\le v\le m-t$. Closure requires only that the number of color changes $t-u+v$ be even, equivalently $r$ even. Given this, choose an initial color, determine each seam color by the block specifications and take the required path in each $K_{2,2}$. This realizes all even $r\in[t,t+m]$, with minimum $2\lceil t/2\rceil$. Every $0\le t\le m$ occurs.

In the first class $u=1$ gives all lengths $4k-2$ with $3\le k\le m$. In the third for $m\ge4$ one can take $r=4$ exactly when $0\le t\le4$. This gives the exact length set for four matching edges.

For $n=2^a+2$, lengths of the first kind outside single block 4-cycles are two modulo four. In the second kind $2n$ is not a power of two either. The only power of two in the third interval $[n,2n]$ is $2^{a+1}=2n-4$. It corresponds to $t=m-2=2^{a-1}-1$, so the minimum number of matching edges is exactly $2^{a-1}$. This family already has 4-cycles in its blocks. It limits methods that bound the matching edge count and gives no counterexample to the Erdős–Gyárfás conjecture.

## An affine family for which two matching edges always fail

A different obstruction comes from the following congruence construction. Take a positive integer $t\equiv9\pmod {70}$, track length $n=4t$, $a=2t-1$ and matching $A_iB_{ai}$ with indices modulo $n$. This is perfect since $a^2\equiv1\pmod n$. The partners of any $2t$ consecutive vertices form $2t-1$ runs. For example the image of $0,\ldots,2t-1$ consists of $0$, the odd numbers from $1$ to $2t-1$ and the even numbers from $2t+2$ to $4t-2$. The only adjacent pair is $0,1$. Any other half-circle translates this image.

Take two matching edges with shorter arc length $d$ on $A$. If $d$ is even the shorter arc length on $B$ is also $d$, and all four cycle lengths are two modulo four. If $d$ is odd the shorter arc length on $B$ is $2t-d$ and the four lengths are

$$2+2t,\quad 2+6t,\quad 2+2t+2d,\quad 2+6t-2d.$$

The first two are multiples of $5,7$ respectively, and the last two are two modulo four. Neither base cycle has power length. Thus every power cycle in this family uses at least four matching edges.

Four suffice by the general affine formula. For a matching $A_iB_{ai+b}$ with $a$ a unit modulo $n$, if $a=\pm1$ adjacent matching edges give a 4-cycle. Otherwise put $r=a^{-1}$ and for any $i$ put $y=ai+b$. The following is an 8-cycle with distinct vertices.

$$A_i,A_{i+1},B_{y+a},B_{y+a+1},A_{i+1+r},A_{i+r},B_{y+1},B_y,A_i.$$

This is the four-spoke 8-cycle in a generalized Petersen graph. The formula tolerates some errors. If a matching agrees with this affine formula except at $q$ positions, at least $n-4q$ of the $n$ starts still give actual 8-cycles, since each error can spoil only four starts. If $a=\pm1$, at least $n-2q$ starts retain the corresponding 4-cycle. These count starts and may repeat cycles. Thus fewer than $n/4$ disagreements with some affine matching force a 4- or 8-cycle. [Classification of 8-cycles in generalized Petersen graphs](https://arxiv.org/abs/1701.05806)

## Local restrictions when two and four matching edges both fail

**Proposition.** In any perfect matching between two cycles, if the partners of $h$ consecutive red vertices are exactly $h$ consecutive blue vertices with $2\le h\le20$, then those paths and their matching alone give a power cycle of length at most $32$ using two or four matching edges. Either arc may wrap past the origin of its numbering. The order of the matching between the paths is arbitrary.

Here is the finite check. Build injective prefixes of the blue images starting at red position zero. When adding image $y$ for red position $i$, a previous position $j$ gives a cycle using two matching edges, of length $i-j+|y-\pi(j)|+2$. For $a<b<c<i$ the two red segments must be $[a,b],[c,i]$. Let $[u,v],[s,t]$ denote the intervals spanned by their respective partners on blue, smaller end first. If these intervals are disjoint, the only pair of disjoint blue segments gives the same pairing as red, closing into two cycles. If they meet, the four distinct positions have both smaller ends before both larger ends. The unique disjoint blue pairing joins smaller to smaller and larger to larger. It differs from red and closes a single simple cycle of length

$$4+(b-a)+(i-c)+|u-s|+|v-t|.$$

Prune only when one of these integers is a power of two. Thus surviving complete prefixes are exactly the avoiding permutations. No complete prefix survives for $h=2,\ldots,20$. The last three sizes visit $658743,1297612,2616873$ prefix states respectively. Consequently in any instance avoiding power cycles with either two or four matching edges, every common matching interval of size greater than one has at least $21$ positions. This finite check leaves simultaneous avoidance on longer pairs of open paths unresolved. [Reproducible verification](../../computations/verify_two_four_rung_blocks.mjs)

## Bipartite graphs with track length four below a power of two

**Theorem.** Let $n=2^a-4$, $a\ge3$. If at least $3/4$ or at most $1/4$ of the matching edges join indices of equal parity on the two tracks, there is a simple cycle of length $4$ or $n+4$ using just two or four matching edges. In particular this holds for every bipartite matching graph on two cycles of this length. In the bipartite case, if neither length occurs using two matching edges, then at least $n$ distinct $(n+4)$-cycles use four matching edges.

The cycle spectrum statement also holds for arbitrary even $n\ge4$. A class of equal- or opposite-parity edges with more than $3\lfloor n/4\rfloor$ members suffices. When $4\mid n$, equality at $3n/4$ also suffices. The same conclusion and count hold for bipartite graphs of every even track length.

Choose either blue direction and write its matching labels as $\sigma(i)=\pi(i)$ or $-\pi(i)$. Put $F(i)=i-\sigma(i)\pmod n$. If two occupied $F$ values differ by $2$, exchange their names so that $F(j)-F(i)\equiv2\pmod n$. Let the forward arc lengths from $i$ to $j$ and from $\sigma(i)$ to $\sigma(j)$ be $r,s\in[1,n-1]$. Closing with the forward red arc and reverse blue arc or taking both complementary arcs gives two simple cycles of the following lengths.

| $r-s$ | $2+r+(n-s)$ | $2+(n-r)+s$ |
|---|---:|---:|
| $2$ | $n+4$ | $n$ |
| $2-n$ | $4$ | $2n$ |

The reverse blue arc here has length $n-s$ between the two matching ends. There is only one segment on each track so the cycle closes without repetitions. The table covers all possible integer representatives of $r-s$. The two blue orientations handle the difference signature $i-\pi(i)$ and sum signature $i+\pi(i)$.

In the absence of such two-matching-edge solutions, within each parity class the occupied $F$ values are independent on the step-two cycle. This cycle has length $n/2$, giving at most $n/4$ occupied values. On the other hand, any four matching positions with equal $F$ are in the same cyclic order on both tracks with equal corresponding arc lengths. Starting at one, travel once forward alternating red and blue arcs, switching at the four positions. This gives a simple $(n+4)$-cycle. The opposite starting track gives another. Thus in the absence of four-matching-edge solutions as well, each parity class has at most $3n/4$ matching positions. The number joining equal parities is the sum of the even-to-even and odd-to-odd counts, which are equal. Hence both equal- and opposite-parity counts are even. Since $3n/4=3(2^{a-2}-1)$ is odd, equality is excluded too.

For arbitrary even $n$ the step-two cycle permits at most $\lfloor n/4\rfloor$ values in each parity class. If $4\mid n$ and one class has $3n/4$ matching edges, absence of solutions forces both its difference and sum signatures to occupy the full $n/4$ values each. Maximum independent sets in an even cycle alternate, so each signature is constant modulo four in this class. Adding them gives $2i$ constant modulo four, requiring all red endpoints to have the same parity. Yet this class has equal positive counts of even and odd red endpoints, a contradiction.

In a bipartite graph the alternating two-colorings of the tracks force one parity relation on all matching edges. For each orientation of blue at most $n/4$ occupied $F$ values together account for $n$ positions. A value of multiplicity $h$ gives $\binom h4\ge h-3$ quadruples. Hence each orientation gives at least $n/4$ quadruples. If a quadruple had constant signatures in both orientations, its four positions would all have the same $2i\bmod n$, a congruence with at most two solutions. Thus the orientations give distinct quadruples, each producing at least two cycles, for at least $n$ cycles as claimed.

## Larger deficits and congruence conditions on the matching

Let $t=2^b$, $b\ge2$, and take track length $n=2^a-t$, $a>b$. Choose $g\mid\gcd(n,t-2)$. If for some sign and residue $c$,

$$\#\{i:\ i\pm\pi(i)\equiv c\pmod g\}>\frac{(t-1)n}{2g},$$

then there is a simple cycle of length $t$ or $n+t$ using two or $t$ matching edges. At $t=4,g=2$ this gives the preceding strict parity threshold. For $t=8,g=6$ and odd $a\ge5$, more than $7n/12$ edges satisfying the same translation or reflection relation modulo six suffice to give an 8-cycle or a $2^a$-cycle, with all other matching edges unrestricted.

Repeat the arc calculation with the chosen signature $F$. If $F(j)-F(i)\equiv t-2$, then $r-s=t-2$ or $t-2-n$, and the first mixed arc cycle has length $n+t$ or $t$ respectively. Excluding both, the values occupied in the given residue class are independent on each cycle of step $t-2$. These cycles have common length $n/\gcd(n,t-2)$, even since $t\mid n$, $4\mid t$ and $t-2\equiv2\pmod4$. Each cycle stays inside its class modulo $g$. Thus at most $n/(2g)$ values are occupied in the specified class. The counting hypothesis forces some value to occur at least $t$ times. Choose $t$ such positions and travel forward around the tracks, switching alternately and closing since $t$ is even. This gives a simple cycle of length exactly $n+t$.

Every fixed $b\ge3$ gives infinitely many admissible orders. Take $g=t-2$ and $a>b$ with $a\equiv1\pmod{b-1}$, so $t-2\mid 2^a-t$. A fraction greater than $(t-1)/(2(t-2))$ of matching edges in one such residue class suffices. For $t>4$ merely preserving or reversing parity across tracks does not reach the threshold by this count.

## A lower bound on equal short arcs

**Proposition.** For any track length $n\ge4$, assume that no simple cycle of length $4$ or $n+4$ uses exactly two or four matching edges. If a pair of matching edges cuts out short arcs of the same length $d$ on red and blue, then

$$d>\frac{7-\sqrt{21}}{14}\,n>\frac n6.$$

For $d<n/2$ we also have the integer inequality $n^2-7nd+7d^2+6d-1\le0$. In particular, for $n=2^a-4$ any shorter pair of equal arcs forces a power cycle with at most four matching edges.

It suffices to prove the case $d<n/2$. Fix the two short arcs. The two remaining long arcs each have $q=n-d-1$ interior vertices, labeled in order $1,\ldots,q$. The short arcs contain $d+1$ vertices each and count the two endpoint matching edges twice. Thus the number of matching edges with both ends interior to the long arcs is $p\ge n-2d>0$. Regard them as grid points $(i,j)$ with at most one in each row and column.

Write $D=i-j$ and $S=i+j-q-1$ as integers on these points. If two distinct points have equal $D$ or equal $S$, their linear subarcs within the long arcs have equal lengths. This gives two pairs of equal arcs, the original short pair and a pair strictly inside the respective long arcs. Replace both blue segments by a matching edge, the corresponding red arc and another matching edge. The blue arcs are disjoint, as are the red arcs, all four junctions are distinct, and each red arc can be oriented independently according to its ends. This gives a simple $(n+4)$-cycle. Hence neither $D$ nor $S$ repeats on the grid points. Neither has values differing by two, since the difference and sum signatures on the original tracks are these coordinates up to signs, interchange and translations, and the arc table excluded this difference.

For every integer $r\ge0$, a subset of $[-r,r]$ avoiding difference two has at most $r+1$ integers. Arrange each parity in a path of step two and take at most half its vertices rounded up. In nondecreasing order of the $p$ values of $|D|$, term $j$ is at least $j-1$, and likewise for $|S|$. Thus

$$\sum(D^2+S^2)\ge 2\sum_{j=0}^{p-1}j^2
=\frac{p(p-1)(2p-1)}3.$$

Put $x=i-(q+1)/2$, $y=j-(q+1)/2$. Then $D^2+S^2=2x^2+2y^2$. All $x$ are distinct, and the unit intervals centered at them are interior-disjoint and lie in $[-q/2,q/2]$. The integral of $z^2$ over a subset of total length $p$ is maximized by taking the two end intervals of length $p/2$ each, since the intervening points removed have smaller squares than the outside points added. Each unit interval contributes $x^2+1/12$, so

$$\sum x^2\le\frac{q^3-(q-p)^3-p}{12}.$$

The column coordinates $y$ satisfy the same bound. Combine the inequalities and cancel $p$ to obtain $p^2+3(q-1)p+2-3q^2\le0$. Its left side increases for $p\ge1$. Substitute $p\ge n-2d$ and $q=n-d-1$ to get the claimed integer inequality. Since $6d-1>0$, the quadratic $n^2-7nd+7d^2$ is strictly negative. Its smaller root gives the result.

## Common intervals at all scales and their complements

**Theorem.** Take any $n\ge4$ and a perfect matching between the tracks. If $h$ consecutive red vertices match exactly to $h$ consecutive blue vertices with $2\le h\le n-2$, there is a simple cycle of length $4$ or $n+4$ using just two or four matching edges. Thus for $n=2^a-4$ a matching avoiding such power cycles has no cyclic common interval at any nontrivial scale.

Suppose two intervals of $q$ vertices have $p>0$ matching edges between them. Assume there is no 4- or $(n+4)$-cycle with two matching edges and no pair of matching edges in the intervals cuts out equal linear subarcs on the two tracks. Then $D,S$ from the preceding section each have distinct values and avoid difference two. The same grid second moment bound gives

$$F(p,q):=p^2+3(q-1)p+2-3q^2\le0.$$

For a full common interval of $q$ vertices, $p=q$, so $F(q,q)=(q-1)(q-2)$. For $q\ge3$ this forces equal linear subarcs. For $q=2$ the two matching and two track edges already form a 4-cycle. The given interval and its complement are full common intervals of $h$ and $n-h$ vertices. Choose a pair of equal subarcs in each and use their matching edges to substitute red arcs for blue arcs. The two sets of base vertices are disjoint, giving a simple $(n+4)$-cycle.

This reasoning allows some matching edges to leave the intervals. If two $q$-vertex intervals have $p$ matching edges between them, the complements each have $n-q$ vertices with exactly $n-2q+p$ matching edges between them. Hence for nontrivial intervals a sufficient condition is

$$F(p,q)>0,\qquad F(n-2q+p,n-q)>0$$

For instance if $60\le q\le n/2$ and $p\ge4q/5$, the complementary intervals also retain at least $4/5$ of their vertices and $F(4q/5,q)=(q^2-60q+50)/25>0$. Asymptotically for any $\epsilon>0$ one can replace $4/5$ by $(\sqrt{21}-3)/2+\epsilon$ and use a constant lower bound on $q$ depending on $\epsilon$.

The conclusion also detects a type of edge cut. If $n\ge5$ and at most four edge deletions separate the graph into two shores each containing a cycle, the graph has the specified 4- or $(n+4)$-cycle. Each base track contributes evenly many cut edges. A shore with no red vertices must contain the entire blue track to contain a cycle, forcing at least $n$ crossing matching edges. The same holds with colors reversed. Thus both tracks meet both shores and each contributes at least two cut edges. At most four forces exactly two each and no crossing matching edge. Either shore consists of one interval on each track with a bijective matching between them. Both shores contain cycles, so the complementary common intervals each have at least two positions, and the theorem applies.

## Two opposite changes of arc length

Take two vertex-disjoint intervals on each of red and blue and pair the intervals across tracks. In pair $k$ select $m_k$ matching positions, ordered by the red interval. Choose a direction on the blue interval so the red coordinates $x$ and blue coordinates $y$ both increase strictly in that order. The two blue directions may differ. Further require $x-y$ to increase strictly in the first group and decrease strictly in the second. Write $W_1,W_2$ for the respective ranges of $x-y$. If

$$m_1m_2>W_1+W_2+1,$$

then there is a simple $(n+4)$-cycle using exactly four matching edges.

Indeed, adding one difference coordinate from each group gives $m_1m_2$ integers in a closed interval of length $W_1+W_2$. Two choices give the same sum. Since differences within each group are distinct, in the first group moving from the earlier to the later position increases the difference by $t>0$. The corresponding move in the second group is also from earlier to later, decreasing the difference by $t$. The red minus blue arc lengths in the two pairs are therefore $t$ and $-t$. Replace the two blue arcs on the blue cycle by the corresponding red arcs with their endpoint matching edges. Total length becomes $n+4$. The actual replacement arcs of each color are disjoint. This proposition allows all corresponding subarc pairs within the two groups to have unequal lengths.

## Two complete enumerations for track length twenty-eight

For $n=28$ every matching admits length $4$ or $32$ using two or four matching edges. No parity ratio or common interval is assumed.

Take any four matched positions and sort the four endpoints cyclically on each track. There are exactly two ways to join them with two vertex-disjoint arcs, using the first and third or second and fourth consecutive gaps. If the two endpoint pairings differ, the four matching edges and chosen arcs form one simple cycle. Conversely every simple cycle with four matching edges arises from such choices. For two matching edges choose either arc on each track.

The first search rotates blue so red zero matches blue zero. It successively assigns a position with the fewest available images, sorting newly determined pairs or quadruples directly to compute lengths, and prunes by the necessary equal short arc condition proved above. It visits $40\,484$ states with no complete avoiding permutation. The second search independently rotates an adjacent red pair of minimum blue span to red zero and one, then fixes their two images by blue rotation and reflection. It computes the cyclic gaps of four points from three offsets modulo $28$, precomputes incompatible red and blue choices and propagates only new restrictions caused by one assignment. Four matching edges require total track arc length $28$, and two use the criterion of difference two between sum or difference signatures. This search omits the equal short arc condition. It visits $9\,026$ states and again has no complete avoiding permutation. Run `node verify_cycle_permutation_n_plus_four.mjs 28` to reproduce both. [Verification program](../../computations/verify_cycle_permutation_n_plus_four.mjs)
