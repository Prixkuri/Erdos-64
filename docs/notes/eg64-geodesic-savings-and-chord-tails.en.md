# Savings along geodesics and tail bounds for long chords

[中文原文](eg64-geodesic-savings-and-chord-tails.zh.md) · [Catalogue](../library.en.md#n143) · [Lean scope](../lean.en.md)

> Written result. No complete Lean proof is claimed.

Call a base cycle length $k$ good if $[2k,3k]$ contains a power of two. All graphs here are simple. Among cycle lengths up to sixteen only $5,9,10$ are not good.

## A strict ratio for savings along a shortest path

**Lemma.** Let $G$ be connected with maximum degree at most three, and suppose every simple cycle of length at most sixteen has length $5,9$ or $10$. Take a shortest path $P=(v_0,\ldots,v_\ell)$ with distinct endpoints of degree at most two. Put $r=|V(G)\setminus V(P)|$ and $m=|E(G)|-|V(G)|+1$. Then

$$29r\ \ge\ 44m.$$

In particular, after adding $m$ chords with distinct endpoints to a spanning path under the same short cycle restriction, a shortest path between the original endpoints is at least $44m/29$ steps shorter than the spanning path. The coefficient is strictly greater than $3/2$.

**First layer off the path.** Every segment of $P$ is shortest. There is no chord, and each $v_i$ has at most one neighbor outside $P$, using the endpoint degree assumption. An outside vertex cannot meet two vertices $v_i,v_j$, since then $|i-j|\le2$ and there would be a triangle or 4-cycle. Denote an outside neighbor of $v_i$ by $u_i$ with anchor $i$. Let $T$ be the set of these vertices, of size $t$. Let $X$ be the vertices outside $P$ and $T$ adjacent to $T$, and $Y$ the remaining outside vertices. Write $u=|X|+|Y|=r-t$ and let $d_T,d_U$ sum $3-\deg_G(v)$ on $T$ and $X\cup Y$ respectively.

If distinct $u_i,u_j$ are adjacent, the path through them has length three, so $|i-j|\le3$. Together with $P$ it gives length $3+|i-j|$, which can only be five. Hence $|i-j|=2$. If they are joined through a vertex of $X$, similarly $4+|i-j|$ can only be five and $|i-j|=1$. Each gives a pentagon. Distinct pentagons are vertex-disjoint. If they shared a vertex they would share an edge by the degree bound three. Any two shared vertices have a path of length at most two on each pentagon, unique since triangles and 4-cycles are absent. Thus the intersection is connected. If it contains a three-edge path, the complementary two-edge path between its endpoints is also identical, so the pentagons coincide. Distinct pentagons could only share a path of one or two edges. The complementary arcs then give an 8- or 6-cycle, both forbidden.

Let $p$ count pentagons of the first kind and $b$ those of the second. Each $X$ vertex has at most two neighbors in $T$, and with two it is precisely the middle vertex of a pentagon of the second kind. Thus the number of edges from $T$ to $X$ equals both $|X|+b$ and $2t-2p-d_T$, giving

$$|X|=2t-2p-b-d_T.$$

We show

$$|Y|+d_T+d_U\ge 2p+b. \tag{1}$$

For each of the two $T$ vertices of every first-kind pentagon, and for the middle vertex of every second-kind pentagon, assign a distinct vertex of $Y$ or a unit of degree deficit. We construct these assignments next.

**Two charges from adjacent vertices of $T$.** Write the ends as $u_i,u_{i+2}$, reversing $P$ to start at the other end when needed. If $u_i$ has degree less than three use its deficit. Otherwise its remaining edge goes to some $z\in X$. This is the only neighbor of $z$ in $T$, or another pentagon meets this one. If $z$ meets another $w\in X$, choose any neighbor $u_j$ of $w$ in $T$. For $j=i$ or $i+2$ there is a triangle or 4-cycle. Otherwise the paths from anchors $i$ and $i+2$ through $z,w$ to $j$ have lengths five and six. They meet $P$ only at their ends. Closing with $P$ and using geodesicity gives

$$|j-i|\in\{4,5\},\qquad |j-i-2|\in\{3,4\}.$$

Only $j=i+5$ is possible. Thus $w$ also has only one $T$ neighbor. If $z$ had two such neighbors $w$, they would form a 4-cycle with $u_{i+5}$ and $z$. Hence $z$ has at most one $X$ neighbor. If it has no $Y$ neighbor, take a unit of its deficit. Otherwise assign an adjacent $Y$ vertex.

**One charge from a common neighbor in $X$.** Suppose $u_i,u_{i+1}$ share $c\in X$. If $c$ has degree below three use its deficit. A third edge cannot lead to $T$, since three different anchors cannot all be pairwise at distance one. If it leads to $Y$ use that neighbor. It remains that $c$ meets $z\in X$. Choose any $T$ neighbor $u_j$ of $z$. For $j=i,i+1$ there is a triangle. Otherwise the two five-step paths from the anchors force $|j-i|,|j-i-1|\in\{4,5\}$. Thus $j=i-4$ or $i+5$, and both cannot occur at $z$ since their distance is nine. Reverse $P$ if necessary to take $j=i+5$.

If $z$ meets a further $w\in X$ other than $c$, take a $T$ neighbor $u_k$ of $w$. For $k=j$ we obtain a triangle and for $k=i,i+1$ a 4-cycle. Otherwise the five-step path from $j$ through $z,w$ to $k$ requires $k\in\{i,i+1,i+9,i+10\}$. But for the last two choices the path from $i$ to $k$ through $c,z,w$ has only six steps, contradicting geodesicity. Thus $z$ has no $X$ neighbor besides $c$. If it has no $Y$ neighbor use its deficit, and otherwise assign an adjacent $Y$ vertex.

**Distinctness of assignments.** The pentagons are disjoint. Each $z$ found from an end of a first-kind pentagon meets just one $T$ vertex, so these $z$ are distinct. A $z$ needed by a second-kind pentagon has just one $X$ neighbor $c$ and cannot serve two such pentagons. It cannot serve a first-kind pentagon either, since any $X$ neighbor of a first-kind $z$ has just one $T$ neighbor, whereas $c$ has two. Both kinds of $z$ have exactly one $T$ neighbor and cannot be middle vertices of second-kind pentagons. Thus all assigned deficits occur at distinct vertices.

If both ends of a first-kind pentagon assigned the same $y\in Y$, the two paths from $u_i,u_{i+2}$ via their respective $z$ to $y$ together with $u_iu_{i+2}$ would form a second pentagon sharing an edge with the first. If two different pentagons assigned the same $y$, both anchors of either pentagon have paths to $y$ meeting $P$ only at the start. For the first kind the anchors have distance two, with path lengths three and four. For the second kind they have distance one and equal path lengths, either three or four. The paths from different pentagons meet only at $y$ by the checks on the $z$ vertices and disjointness of the pentagons. The anchor intervals are also disjoint since each entire interval lies on its pentagon.

For a left anchor $i$ and right anchor $j$ let the corresponding lengths to $y$ be $a_i,b_j$. Each of the four choices of anchor pair gives an actual simple cycle of length

$$ (a_i-i)+(b_j+j). $$

It has length at least seven and $j-i\le a_i+b_j\le8$, so its length is at most sixteen and can only be nine or ten. But the two left values $a_i-i$ differ, since for anchor distance two the lengths differ by just one and for distance one they coincide. The two right values $b_j+j$ also differ. Two two-element integer sets have at least three distinct sums, a contradiction. This proves (1).

**Additional neighbors in the second and third layers.** Let $d_X,d_Y$ count deficits from $X,Y$ respectively and put $d=d_T+d_X+d_Y$. There are three restrictions.

1. The maximum degree of $G[X]$ is at most one. Given a path $x_1x_2x_3$, choose anchors $i_1,i_2,i_3$ of arbitrary $T$ neighbors of its vertices. Equal consecutive anchors form a triangle. Otherwise the five-step path through $X$ requires the absolute difference to be four or five. Equal end anchors form a 4-cycle. Otherwise a six-step path between the ends requires distance three or four. Two steps from $\{\pm4,\pm5\}$ cannot sum to $\pm3$ or $\pm4$.
2. Each $y\in Y$ has at most two $X$ neighbors. With three, choose an anchor of a $T$ neighbor for each. Coincident anchors give a 4-cycle, so all are distinct. Each pair has a six-step path through $y$, making all pairwise differences in absolute value three or four. No three integers have this property.
3. The assigned $Y$ vertices form an independent set. If the two assigned vertices of a first-kind pentagon were adjacent, the two branches and $u_iu_{i+2}$ would give a 6-cycle. If assignments for different pentagons were adjacent, combine the two anchors on either side through the new edge as before. The lengths are now $(a_i-i)+1+(b_j+j)$. The four cycles have at least three different lengths and all are between eight and eighteen by geodesicity, since the outside path has length at most nine. On each side the two signed values differ by at most three, so the lengths have range at most six. Only $9,10,17,18$ are allowed. The groups are separated by seven and an interval of span at most six contains at most two of those numbers, a contradiction.

Put $w=2p+b$ and let $z$ count assigned vertices in $Y$. The distinct deficits used instead of vertices are in $T\cup X$, so $z\ge w-d_T-d_X$. By restrictions 2 and 3 each assigned cubic vertex of $Y$ needs an unassigned neighbor in $Y$, with at most three such charges per unassigned vertex. Thus $3(|Y|-z)+d_Y\ge z$. Also the $|X|-b$ vertices of $X$ with just one neighbor in $T$ each need a neighbor in $Y$ or a deficit by restriction 1. Restriction 2 gives $2|Y|+d_X\ge |X|-b=2t-w-b-d_T$. Write

$$F=|Y|-w+2d_T+3(d_X+d_Y)=r-3t+3d.$$

The first count gives $F\ge w/3$. The second with $b\le w$ gives $F\ge t-2w$. Taking weights $6/7$ and $1/7$ gives $F\ge t/7$, that is, $t\le7(r+3d)/22$.

Finally the edge count of $G$ minus that of $P$ is the number of edges touching outside vertices. The outside degree sum is $3r-d$, with exactly $t$ edges from outside to $P$, so

$$2m=r+t-d\le (29r-d)/22.$$

This yields $44m\le29r$.

## Span tail and total number of chords on a circle

Add arbitrary matching chords to a circle of length $q$ and suppose the resulting subgraph contains no good cycle. Put $\alpha=123/128$. For two disjoint consecutive arcs on $b_1,b_2$ vertices, at most $(3/5)(b_1+b_2)^\alpha$ chords join them. Apply [Rehwaldt's two-dimensional lattice point theorem](https://github.com/lollipoll/erdos-gyarfas/blob/main/paper2_clawfree/manuscript/clawfree_eg.tex#L85-L96) to endpoint coordinates $(i+j,i-j)$. The new coordinate sum is even. Since the chords form a matching, the sums of the two new coordinates are pairwise distinct, as are their differences. Two chords and the endpoint paths in the two arcs give a base cycle of length $|i-i'|+|j-j'|+2$, the maximum-norm distance in the new coordinates plus two. Each coordinate range is at most $b_1+b_2-2$.

For $s\ge2$ count chords of span in $[s,2s)$. Partition the circle into successive segments of at most $\lfloor s/2\rfloor$ vertices, filling all except possibly the last. Chord endpoints lie in different segments. The shorter arc has fewer than $2s$ steps, so only boundedly many neighboring segments in either direction need be considered per segment, even across the possibly shorter final segment. There are $O(q/s)$ segments and $O(s^\alpha)$ chords per pair, for $O(qs^{\alpha-1})$ in this range. Double $s$ starting from $k\ge2$ up to $q/2$. Geometric summation bounds the number of chords of span at least $k$ by $O(qk^{-5/128})$, uniformly in $q,k$.

There is also a total chord estimate without a further cutoff. Let the power of two $P$ satisfy $P<q<4P/3$. Split the circle into four disjoint paths with vertex counts differing by at most one. There are at most $(18/5)(2\lceil q/4\rceil)^\alpha$ chords between paths. Keep all chords within each path and apply the geodesic lemma. Replace each arc by a shortest path between its endpoints, saving at least $44/29$ times the number of internal chords. The four replacements are independent and the intervening circle edges are retained. Each saves at most $\lceil q/4\rceil-2<q/4<P/3$ steps, with replacements needed only for segments on at least two vertices. If the total savings reached $q-P$, on first reaching that threshold we would have a simple cycle of length in $(2P/3,P]$, contradicting the absence of good cycles. Thus the total chord count satisfies

$$m\ \le\ \tfrac{29}{44}(q-P-1)+\tfrac{18}{5}(2\lceil q/4\rceil)^{123/128}
  \ \le\ \left(\tfrac16-\tfrac1{528}\right)q+O(q^{123/128}).$$

This strict asymptotic density bound is uniform over all phases of a bad band. An explicit sufficient threshold is $q\ge2^{256}$. Then $q^{5/128}\ge1024$ and $(2\lceil q/4\rceil/q)^{123/128}\le 2^{-123/128}(1+4/q)<0.52\cdot1.001$. The relative error is below $0.00184$, while $1/528-0.00184>1/20000$. Hence $m<(1/6-1/20000)q$. Individual smaller lengths can also be substituted in the exact bound. The error term does not automatically cover all finite intermediate scales. [Finite certificates for the early bad bands](eg64-triangle-coverage-and-pentagon-quotient.zh.md)

## Error-free bound on short chords

Write $\delta=q-P$. Short chords, those of span $d\le\delta$, satisfy at every finite scale

$$m_{\mathrm S}\le \left\lfloor\tfrac{29}{44}(\delta-1)\right\rfloor.$$

We first show some circle edge lies on no short arc of any short chord. Greedily take disjoint short arcs in order of greatest remaining span, removing each time all other short arcs sharing a vertex with the chosen one. For a selected span $d_j$ all arcs removed at this step lie in an extended arc of length $3d_j$. Every $d_j\ge4$ since shorter chords immediately give a good cycle. If every circle edge were covered then $q\le3\sum d_j\le4\sum(d_j-1)$. But the chosen arcs can simultaneously be replaced by their chords, saving fewer than $P/3$ steps each. If total savings reached $\delta$, some prefix would yield a good cycle. Thus $\sum(d_j-1)<\delta<q/4$, a contradiction.

Remove this uncovered edge, view the other circle edges as a spanning path between its endpoints and add all short chords back one at a time. Adding a chord of span $d$ can lower the shortest distance between the endpoints by at most $d-1$. If a new shortest path uses this chord, replace it by the original short arc of $d$ steps to get an old walk, since that arc avoids the removed edge. Restoring the removed edge closes every intermediate shortest path into a simple cycle. Each decrease is at most $\delta-1<P/3$, so the total decrease cannot reach $\delta$. The final graph before restoring the edge has cycle rank exactly $m_{\mathrm S}$. The lemma gives savings of at least $44m_{\mathrm S}/29$, proving the claim.

When there are no other chords this removes the scale error entirely. In general a chord of span greater than $\delta$ must satisfy $d\ge P/2$. Indeed $q-d+1\in(P/2,P]$ is bad and hence $q-d+1\le\lfloor2P/3\rfloor$. Then $d+1>P/3$ being bad forces $d+1>P/2$. The short-chord estimate leaves open whether there is a sufficiently strong bound on such nearly antipodal chords at all finite orders.

## Narrow rectangles for long chords

The uniform threshold can be reduced from $2^{256}$ to $2^{128}$. Write $w=4P/3-q=q/3-4\delta/3\ge0$ and $\beta=123/256$. If there are long chords let $A$ be the range of their spans. The bounds $P/2\le d\le q/2$ and $q-d+1\le\lfloor2P/3\rfloor$ imply $A\le\min(\delta/2,w/2)$. In particular $A\le q/14$ since $\delta>q/7$ gives $w<q/7$.

Orient each long chord clockwise along the shorter arc, choosing either direction at exact antipodes. Divide the starts into three consecutive sectors in each of which their linear coordinates have range less than $q/3$. Within a sector the arc containing the starts and that containing the ends are disjoint since $d\ge P/2>q/3$ and $d\le q/2$. Cut the circle at the beginning of the start arc for coordinates without wraparound. For a start $s$ and end $s+d$ use rotated coordinates $(2s+d,-d)$ with respective ranges at most $2q/3+A$ and $A$. The paths between corresponding endpoints of two chords in the two arcs always form a simple cycle with the chords. Thus the [rectangle form of Rehwaldt's Main Theorem 1](https://github.com/lollipoll/erdos-gyarfas/blob/main/paper2_clawfree/manuscript/clawfree_eg.tex#L85-L96) gives

$$m_{\mathrm L}\le \tfrac95[(2q/3+A+2)(A+2)]^\beta.$$

Suppose $q\ge2^{128}$ and put $x=(w+4)/q$. The first factor is at most $3q/4$ and the second at most $(w+4)/2$. Hence

$$ m_{\mathrm L}/q\le \tfrac95 q^{-5/128}(3x/8)^\beta
   \le \tfrac1{1024}+\tfrac9{20}x. $$

For the last step independently of rounding, $q^{-5/128}\le1/32$ and $(3/4096)^\beta\le1/32$, the latter equivalent to $3^{123}\le2^{196}$. The tangent to $x^\beta$ at $x_0=1/512$ gives the upper bound $(9/5120)[(1-\beta)+512\beta x]$. Its constant term is less than $1/1024$ and its linear coefficient less than $9/20$.

Add this to $m_{\mathrm S}\le(29/44)(\delta-1)=29q/176-87w/176-29/44$. Since $9/20<87/176$, $29/176+1/1024<1/6-1/1200$ and $q\ge2^{128}$ absorbs the remaining constant $9/5-29/44$, we obtain

$$ m\le\left(\tfrac16-\tfrac1{1200}\right)q\qquad(q\ge2^{128}).$$

Thus the quantity $q-2\lceil q/3\rceil-2m$ from division into thirds has a positive linear lower bound at these orders. For $q\le256$ there are band-by-band arguments or direct proofs of good length. Smaller finite errors can also be tested by substitution for each $q$ above. The exact remaining question is whether $q-2\lceil q/3\rceil-2m>0$ for all bad lengths $256<q<2^{128}$ when short and long matching chords occur together with arbitrary crossings. This note provides no estimate or certificate covering the whole finite interval. Merely retaining $m<q/6$ without tracking integer slack is insufficient for strict positivity in some residue classes. See also the [separate results for the two ends of the phase range and noncrossing chords](eg64-polygon-band-edge-phases.zh.md).
