# Matching displacements and the density of chords of one span on a 2-factor

[中文原文](eg64-dec10-span-density.zh.md) · [Catalogue](../library.en.md#n092) · [Lean scope](../lean.en.md) · [Computations](../../computations)

> Written and computational evidence. No complete Lean proof is claimed.

Let $G$ be a finite simple cubic graph with a specified oriented 2-factor. Let $T$ send each vertex to its successor and $M$ be the complementary perfect matching. We give two independent sufficient conditions. The first uses the [four-position theorem](eg64-dec10-projection.en.md) directly. The second checks actual chords in the original graph, improving the [criterion of seven consecutive vertices with one span](eg64-hamiltonian-chord-spans.zh.md).

## Concentration of displacement after two matching steps

Put $B=MTM$ and $U=B^{-1}TB$. Take any map $S$ commuting with $T$, for example $S=T^c$. If $G$ has no 4-, 8- or 16-cycle, then on any oriented factor cycle $C$ of length $L$,
$$
 \#\{x\in C:TBx=BSx\}\le \lfloor4L/5\rfloor.
$$
If $G$ also lacks any one of a triangle, a 6-cycle and a 7-cycle, the right side can be replaced by $\lfloor3L/4\rfloor$. The choice of $S$ may be made separately for each factor cycle. We need only $S(Tx)=T(Sx)$ on the cycle under consideration.

Indeed the event counted is $Ux=Sx$. If it holds at five consecutive vertices then $U$ commutes with $T$ at the first four, so the four-position theorem already gives a power cycle. Thus each five-vertex window contains an exception and each exception is counted in just five windows with multiplicity. Sum over windows. With any of the additional exclusions use the three-position conclusion instead.

In particular, number a Hamilton cycle by $\mathbb Z/n$ and denote the partner of $i$ by $m(i)$. Compute directly from the matching table
$$
  a(j)=m\bigl(m(j)-1\bigr),\qquad d(j)=a(j+1)-a(j)\pmod n.
$$
If some value $c$ occurs more than $4n/5$ times among the $d(j)$, the graph has a 4-, 8- or 16-cycle. Indeed $a=B^{-1}$, so writing $j=B x$ gives $d(j)=U x-x$. The condition permits arbitrary variation on almost a fifth of the entries. Here $d$ takes adjacent differences of the points reached after two matching steps with one backward factor step between them.

This condition detects graphs in which the shortest power cycle has length sixteen. On $\mathbb Z/40$ take a Hamilton cycle and the involution $m(i)=-2-i$ for even $i$ and $m(i)=8-i$ for odd $i$. Both formulas are modulo $40$, have no fixed points in their respective parity classes and do not duplicate any cycle edge. We have $B(i)=21i+9$, so $21^2\equiv1\pmod{40}$ gives $d(j)=21$ throughout. The Node.js program below enumerates simple cycles of length up to eight, finding no 4- or 8-cycle. The four-position theorem gives a 16-cycle. The ordinary partner displacement $m(i)-i$ is not constant in this example.

The matching itself also admits comparison with linear tolerance. Let $n=8h$ with $h$ odd. Fix $e\equiv2\pmod4$ and set $m_0(i)=e-i$ on even vertices, $m_0(i)=e+2h-i$ on odd vertices. This is a fixed-point-free perfect matching within the parity classes and so does not duplicate Hamilton cycle edges. We have $B_0(i)=(1+n/2)i+2h-1$, giving $U_0=T^{1+n/2}$. Allow arbitrary re-pairing subject to keeping a simple perfect matching in the cubic graph. If $b<n/20$ vertices change partners, the new graph still has a 4-, 8- or 16-cycle. The word $U=MT^{-1}MTMTM$ uses the matching just four times. Starting uniformly and following the reference word, each intermediate vertex is uniform. At least $n-4b>4n/5$ starting vertices encounter no changed partner at any of the four steps. From those vertices $U(i)=i+1+n/2$ still holds and the preceding global bound applies. This infinite family requires no concentration of exceptional edges in a short interval.

## The two-thirds bound for a single span on any factor cycle

**Theorem.** Suppose $G$ has no simple cycle of length 4, 8 or 16. On any factor cycle $C$ of length $L$, fix $2\le d\le L/2$. At most $\lfloor 2L/3\rfloor$ vertices of $C$ are covered by matching edges of span exactly $d$ within $C$. Equivalently, there are at most $\lfloor L/3\rfloor$ such edges. There are no conditions on the lengths of other matching edges, whether they leave $C$, or the number of other factor cycles. In particular a span covering more than $2/3$ forces a power cycle of length at most sixteen.

**Proof.** Number vertices cyclically along $C$. Give each vertex one symbol among $+,-,0$ for a match at displacement $+d$, one at $-d$, or any other case. When $2d=L$ label both ends of each diameter chord $+$. Examine eight successive sites and their translates by $+d,-d$, giving three arcs. Draw only seven actual cycle steps on each arc, identifying coincidences modulo $L$ as in the original graph. Draw the specified matching edges for the middle eight symbols. A site repeated by wraparound must carry the same symbol. Specified matches must be consistent and a zero site cannot receive a match specified elsewhere in the window. Reject any word whose local graph contains a 4-, 8- or 16-cycle. There is no need to complete degrees outside the window.

The three nominal arc starts are $0,d,L-d$, with consecutive gaps $d,r,d$, where $r=L-2d$ can be odd or even. It suffices to check $d'=\min(d,9)$ and $r'=\min(r,9)$ with representative cycle length $L'=2d'+r'$. Each window extends only seven steps forward. In any gap larger than nine we can remove sites covered by none of the arcs until just nine steps remain. This preserves the retained ends on each arc, the order of intersections, the seven edges and the matching options between corresponding offsets. The case $r=0$ of two coincident arc starts is treated by the same formula. Thus there are only eighty representatives with $2\le d'\le9$, $0\le r'\le9$.

In each representative make every legal eight-symbol word a directed edge from its first seven symbols to its last seven. The edge weight $w$ indicates a nonzero last symbol. The finite check finds an integer potential $h$ satisfying, for **every** transition $u\to v$,
$$
             h(v)-h(u)\ge 3w-2 .
$$
Start at zero, repeatedly updating the required lower bounds on the potential from the right side, then verify the inequalities edge by edge. The successive eight-site windows of the actual cycle give a closed walk. Summing the inequalities for one turn cancels the left side. The right side is three times the coverage minus $2L$, proving the claim. Two implementations agree on the eighty cases, 9,276 transitions counted separately per representative and maximum potential 6.

Before inserting each matching edge the [Python program](../../computations/check_dec10_all_span_cases.py) looks for an existing simple path that would close a forbidden cycle with it. The [potential on overlapping words](../../computations/verify_dec10_span_density.py) is obtained by relaxing directed edges. The [independent Node.js program](../../computations/crosscheck_dec10_span_density.mjs) starts afresh with all $3^8$ words in each representative, directly enumerates simple cycles after building the graph and computes the potential by synchronous updates. This is a finite computer-assisted proof without Lean formalization. The following construction attains two thirds.

To reproduce the checks run `python -B check_dec10_all_span_cases.py` and `node crosscheck_dec10_span_density.mjs`.

### Equality at two thirds without a uniform finite bound on power-cycle length

Given $K\ge16$, first take a finite simple Hamiltonian cubic graph $H$ of girth greater than $K$. Replace each vertex of $H$ by a triangle and attach the three original incident edges to different corners. On entering and leaving a triangle along the original Hamilton cycle, visit its third corner before exiting. This gives a Hamilton cycle through all the new vertices. The unused closing edge of each triangle is a matching chord of span two covering two vertices of the triangle. The other matching chords between third corners have spans divisible by three. The coverage is exactly $2/3$.

A simple cycle in the new graph lying in no single triangle uses exactly two external edges of each triangle it visits. It crosses a three-edge cut an even number of times and at most three times. When it uses two edges, its part inside the triangle is one simple path. Contracting triangles therefore gives a simple base cycle and the new cycle has length greater than $K$. A triangle itself has nonpower length.

For existence of the base, here is a short [distant matching and edge-switching argument](eg64-hamiltonian-chord-spans.zh.md). On a sufficiently large even cycle add disjoint chords so that girth stays greater than $K$, maximizing the number of chords. Two uncovered vertices at distance greater than $K$ can be matched directly. Thus if uncovered vertices remain, there are at least two and all lie in the radius-$K$ ball about any one of them. In maximum degree three a radius-$(K+2)$ ball has size bounded in terms of $K$ alone. We can find a matching chord $uv$ with both ends farther than $K$ from each of two specified uncovered vertices $x,y$ by choosing a vertex outside both radius-$(K+1)$ balls and its partner. Delete $uv$ and add $xu,yv$. A cycle using just one new edge needs an old connecting path longer than $K$. The same holds if it uses both and an old connection goes from the near pair to the distant pair. Otherwise the old paths join $x,y$ and $u,v$ separately. The latter has at least $K$ steps since it previously formed a cycle with $uv$. Thus no short cycle is introduced and the matching gains an edge, a contradiction. This gives the required $H$.
