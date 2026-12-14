# A bounded number of spans also bounds the second smallest span

[中文原文](eg64-hamiltonian-second-small-span.zh.md) · [Catalogue](../library.en.md#n148) · [Lean scope](../lean.en.md)

> Written result. No complete Lean proof is claimed.

**Theorem.** For each fixed positive integer $k$ there is $D(k)$ such that if a finite simple cubic graph without power cycles has a Hamilton cycle whose complementary matching uses at most $k$ spans, at least two distinct spans are at most $D(k)$. Span means the shorter distance on the specified cycle between the matching endpoints.

Suppose a sequence has second smallest span tending to infinity. The [two-span theorem](eg64-hamiltonian-two-spans.zh.md) already excludes a single span (also immediate from the seven-vertex result below for order at least seven, with smaller orders elementary). By the [local restriction on finitely many long spans](eg64-hamiltonian-finitely-many-spans.en.md), every $M(k)$ consecutive vertices meet an endpoint of a chord of span at most $M(k)$. Pass to a subsequence with minimum span fixed at $a$. Eventually every $M(k)$-vertex window meets such a short chord. Call the others long chords. They have at most $2k$ directed displacements. Every seven consecutive vertices meet a long endpoint, since otherwise all seven spans equal $a$ and there is a [short power cycle](eg64-hamiltonian-chord-spans.en.md).

Pass to a subsequence where the distance between each pair of long displacements is uniformly bounded or tends to infinity. Group them by bounded distance and choose $B$ bounding the absolute signed deviations from any representative within a group. Distances between groups and from groups to zero tend to infinity. On any fixed finite scale, eventually the entire target arcs reached by displacements in different groups are disjoint from each other and from the central arc.

### Two possible savings in one window

Write $\delta=a-1$. Our base cycle consists of two equal arcs closed at their ends by chords of the same long displacement. Call the arcs the central and target tracks. In each sufficiently large disjoint block inside the central track a single short chord replaces an $a$-step arc and saves $\delta$ steps. If $4\mid\delta$, we also seek a saving $\eta$ in each block with $4\nmid\eta$ and uniformly bounded $|\eta|$. It may be negative or odd. Leave buffers of more than $2B+2$ at both ends of every block and trim these margins throughout.

Divide the interior of a block into $2k+1$ intervals. Choose a short chord $x(x+a)$ in each with $[x-2a,x+2a]$ inside the interval. Width $M(k)+6a+2$ suffices by the bound above. If any $[x-a,x+a]$ has two forward starts of short chords at even distance $s$ with $0<s<a$, take the two chords and a reversed arc of length $a-s$ in place of the $a+s$ steps, saving $2(s-1)\equiv2\pmod4$. Assume all intervals lack such a pair.

Consider one chosen chord. Other starts strictly within distance $a$ of $x$ have opposite parity to $x$, at most one on either side, since two on the same side would give the even-distance pair. At least $a-3$ of the $a-1$ interior vertices are therefore long endpoints, at least six if $a\ge9$. For $a=5$ another start at distance one or three would give a four- or eight-cycle using the two equal-span chords. Thus all four interior vertices are long endpoints.

If at least $2k+1$ long endpoints among the chosen intervals point outside the group of the base cycle's target track, two $u<v$ have identical long displacement. The two matching edges and their target segment can replace $[u,v]$ on the central track, adding exactly two steps. Otherwise at most $2k$ intervals contain such endpoints. In one interval all long endpoints inside the short chord point to the target group of the base cycle. Write the partner of $u$ in coordinates relative to the base displacement as $f(u)$, so $|f(u)-u|\le B$.

Take two such interior vertices $u<v$. Use the short chord on the central track. On the target track replace the arc between $f(u),f(v)$ by the two matching edges and the newly vacated central segment $[u,v]$. These are vertex-disjoint longitudinal paths with total saving

$$\delta+|f(v)-f(u)|-(v-u)-2.$$

If all such numbers are divisible by four, **no three successive choices of interior vertices can have monotone images**. Otherwise on the two consecutive subintervals the differences between image and original distances are both $2\pmod4$, adding to zero, whereas the difference on the full interval must be $2\pmod4$. Any five distinct numbers have a monotone triple. If not, the lengths of the longest increasing and decreasing subsequences ending at each term would be in $\{1,2\}$ and these pairs of lengths would be distinct, too few for five terms. Thus a suitable pair exists for $a\ge9$.

If there is still no suitable pair for $a=5$, the four consecutive interior vertices cannot have increasing images. Take an adjacent inversion $u<v=u+1$. This time remove the segments $[u,v]$ and $[f(v),f(u)]$ on the two tracks and insert $u f(u),v f(v)$. The longitudinal paths exchange their end pairing, saving in total

$$1+|f(v)-f(u)|-2\equiv2\pmod4,$$

by the assumed distance difference of $2\pmod4$. Several such exchanges still join the two left endpoints to the two right endpoints by two disjoint paths. The closing edges at both ends always yield one simple cycle. This gives the second option in every block, with absolute saving at most the block size plus $2B+2$. Buffers keep the affected target intervals of different blocks disjoint. For detours on an outside track from another group, use only those of one directed displacement together, so translation also keeps the blocks disjoint.

### Choosing a power length and correcting residues

Fix a block size $W$ accommodating all the intervals and buffers. Let $U$ bound absolute second savings and $J$ bound the number of types classified by saving and any outside directed displacement used. These depend only on $k,a,B,W$. Let $u_0$ be the largest odd divisor of $\delta$. Choose a sufficiently large power of two $Q\equiv1\pmod {u_0}$, for instance $Q>1000(W+1)(\delta+1)(U+1)(J+1)$. Put $P_i=Q^{i+1}$ for $0\le i\le2ku_0$. Among the seven vertices starting at $P_i+4P_i/Q$ pick a long endpoint $z_i$. These positions and all relevant arcs fit on a fixed finite scale. Take a graph late enough for the target arcs of the groups to be separated as above.

Two positions $z_i,z_j$, $i<j$, have the same long displacement and the same residue modulo $u_0$. Use their two chords and equally directed arcs of length $h=z_j-z_i$ as the base cycle, aiming at $2P_j$. The required saving $D=2h+2-2P_j$ satisfies

$$2P_j/Q\le D\le10P_j/Q,\qquad h\ge P_j,\qquad 2u_0\mid D.$$

The first two bounds follow from offsets of at most six and $P_i\le P_j/Q$. The last uses $P_j\equiv1\pmod {u_0}$. Divide the central interior into $W$-vertex blocks alternating between the two types of detour, discarding up to two end blocks. Each type has at least $P_j/(2W)-4$ blocks. Since $P_j\ge Q^2$ and by the choice of $Q$, there are at least $D+\delta U$ of the first kind and at least $J\delta$ of the second if needed.

If $4\nmid\delta$, use $D/\delta$ short chords. Otherwise choose at least $\delta$ second blocks of the same type with saving $\eta$. Put $g=\gcd(\delta,|\eta|)$. Then $g\mid2u_0$ since the odd part divides $u_0$ and $4\nmid\eta$. Take $0\le t<\delta/g$ with $t\eta\equiv D\pmod\delta$. As $D\ge 2Q>\delta U$, we have $0\le D-t\eta\le D+\delta U$. Taking $t$ second blocks and $(D-t\eta)/\delta$ first blocks closes a cycle of exactly $2P_j$ steps. The longitudinal paths and any external detours are already separated, so this cycle is simple, a contradiction. ∎
