# Crossing macroscopic chords and shortening past half the order while preserving parity

[中文原文](eg64-even-surplus-from-crossing-support.zh.md) · [Catalogue](../library.en.md#n122) · [Lean scope](../lean.en.md)

> Written and computational evidence. No complete Lean proof is claimed.

**Theorem.** Given an integer $w\ge2$ and $\rho>0$, a sufficiently large cubic Hamiltonian simple graph with at least $\rho n$ matching chords of span at most $w$ on a specified Hamiltonian cycle contains a simple cycle of power-of-two length. Thus for any sequence of cubic Hamiltonian counterexamples with orders tending to infinity, the number of chords below each fixed span bound is $o(n)$.

The window distance estimate used here relies on a finite check through order 26. The lower bound on the number of long chords uses the near-linear version of the cited span result with $\gamma=1/2$.

We exclude the last parity obstruction. Along a subsequence of supposed counterexamples fix a span $s\le w$ occurring a positive proportion of the time. Greedily choose $\alpha n$ vertex-disjoint short arcs of length $s$, each replaceable by its chord to save exactly $d=s-1$ steps, for some fixed $\alpha>0$. Write $P$ for the largest power of two at most $n$. When $P/n$ tends to a value in $(1/2,1)$, the earlier shortening theorem preserving short arcs applies. In the remaining cases take $T=P$ or $T=P/2$ so that $T/n\to1/2$. The new argument keeps the base cycle even as it crosses half the order and works for either parity of $d$. [Bounded-span reserves and residue adjustment](eg64-hamiltonian-bounded-span-reservoir.en.md)

Number the cycle vertices $0,\ldots,n-1$ in order and divide the coordinates by $n$. Put mass $1/n$ in the square of the circle for each of the two orientations of each matching chord. Take a subsequence on which these probability measures converge weakly to $\mu$. Both marginals are arc-length measure. Two pairs in the support strictly cross if their four coordinates are distinct and the pairs alternate in cyclic order. In the arguments below fix the lengths of the relevant arcs before letting $n\to\infty$.

## Two strictly crossing support chords

Suppose two strictly crossing pairs have their coordinates in four successive open intervals $A,B,C,D$, paired as $A\times C$ and $B\times D$. Take the total length of these intervals arbitrarily small, in particular less than $\min(\alpha/10,10^{-5})$. Both boxes have positive limiting mass. Pass to a further subsequence with limits separated by the parity of the sum of the two endpoint indices. In each open box choose a color of positive mass, possibly different in the two boxes. Restrict to the chosen box and color. Both marginals are still atomless.

In a box take five support points with all first coordinates different and all second coordinates different. We can do this successively because finitely many rows and columns have zero mass. Read both sides forward around the cycle. By Erdős–Szekeres there are three points in the same or opposite order. Enclose them in three small open boxes with their coordinate intervals strictly separated on each side and contained in the original box. In the finite graphs each small box contains a positive proportion of chords of the selected color.

If one triple is in the same order, take a chord from the first and one from the last small box. Write their ends in cyclic order as $a<b<c<e$, with chords $ac,be$. Remove the interiors of $(a,b),(c,e)$ and close using these chords and the other two original arcs. The saving

$$(b-a)+(e-c)-2$$

is even because the two chords have the same color. Linearly many chords in the middle box have both ends in the deleted interiors.

If both triples have opposite order, at each take one chord from the first and one from the last box. Their endpoints in the two sides of the original box occur in opposite order. Write the four short intervals between the selected endpoints in $A,B,C,D$ as $[u_1,v_1],\ldots,[u_4,v_4]$, read forward. The four chords are

$$u_1v_3,\quad v_1u_3,\quad u_2v_4,\quad v_2u_4.$$

Remove the interiors of the four intervals. Traverse

$$u_1,\ v_3,\ u_4,\ v_2,\ u_3,\ v_1,\ u_2,\ v_4,\ u_1,$$

where the odd-numbered segments are matching chords and the even-numbered ones are retained arcs of the original cycle, the last crossing the numbering cut. The four original arcs are pairwise disjoint and each is used once, so the cycle is simple. The saving is $\sum_{h=1}^4(v_h-u_h)-4$, congruent modulo two to the sum of endpoint indices of the four chosen chords. Each original box contributes two chords of one color, so the saving is even. Endpoints in each middle small box lie strictly inside the corresponding two deleted intervals. Thus $z\ge\xi n$ matching chords have both ends removed for some fixed $\xi>0$.

Both reroutings give an even cycle longer than $0.9n$ with the deleted vertices covered by at most four paths of the original track. The $z$ chords are outside these covering paths' edge sets. By the small total size of the removed segments, a positive proportion of intact reserve $s$-arcs and a positive proportion of original long chords remain on the retained track segments. Here long chords may be taken to have span greater than $\sqrt n$. The theorem on long even cycles gives at least $n/1000$ vertices incident with such chords in the absence of power cycles. Deleting one vertex loses at most one matching chord. The number of disjoint reserve arcs destroyed is also at most the number of deleted vertices plus a constant for the cut endpoints. [Span lower bound on long even cycles](eg64-hamiltonian-short-chord-density.zh.md)

## No two support chords strictly cross

Call a fixed closed arc $J$ approximately closed if only $o(n)$ matching chords of the finite graphs go from its vertices to its exterior. For any support chord $xy$ with distinct ends, both arcs it bounds are approximately closed. A support chord with one endpoint strictly inside each of these arcs would strictly cross $xy$. The coordinates equal to $x,y$ have zero mass, so the proportion of outgoing matching edges tends to zero.

Every such positive-length arc $K$ contains arbitrarily small approximately closed subarcs of positive length with closure in its interior. Use the linear order within $K$ for lengths. If there are support chords in its interior with arbitrarily small positive separation, take their short intervals. If no support chord in the interior has distinct endpoints, approximate closure of $K$ puts its interior matching measure on the diagonal, so any small interior arc works. Otherwise suppose the infimum of interior nondegenerate chord separations is $l>0$. Take a sequence tending to it and a subsequence with endpoints converging to $x,y\in K$, where $y-x=l$. By closedness of the support, $xy$ is a support chord. Its open interval can send no positive mass outside and contains no nondegenerate support chord, since that would have span strictly less than $l$. Thus the interior measure there is again on the diagonal and a small subarc suffices.

Choose a support chord with distinct ends and find two disjoint positive-length approximately closed arcs $J_1,J_2$, one on each side. If the whole support is diagonal any two disjoint small positive-length arcs are approximately closed. Again take total length less than $\min(\alpha/10,10^{-5})$. Choose $J_1,J_2$ first and retain the reserves outside them. As the original short arcs are disjoint and the long chords a matching, positive proportions of both remain.

Let $j_h$ count the actual vertices in $J_h$. Keep the original track in each $J_h$ and every chord with both ends there. All but $o(n)$ vertices have degree three, the deficiencies coming from external matching endpoints or the two ports. By the window distance estimate in the absence of 4-, 8- and 16-cycles, the ends of each $J_h$ can be joined by a simple path on at most $17j_h/35+o(n)$ vertices. Apply the estimate directly to all of $J_h$, without restricting the internal chord spans. [Window endpoint distance bound](eg64-hamiltonian-short-chord-density.zh.md)

If the shortest path on one arc saves an even number relative to the track, use just that arc. If both save odd numbers, use both. The total saving is even and each chosen arc saves strictly more than half its vertices. Write $j$ for the total number of vertices in the chosen arcs. It is still bounded below by a positive fraction of $n$. If the choice varies pass to a subsequence fixing it. The total number of outgoing matching edges is $o(n)$.

## Reaching the target from an even base cycle

On the retained track segments still containing a positive fraction of the selected short arcs, take a small closed arc $I$ of $i$ vertices containing $\kappa n$ intact reserves with $\kappa>0$ fixed. We can prescribe any positive upper bound on $i/n$ first, then divide into a fixed number of segments and use pigeonholing. In the crossing case take $i<\xi n/10$, otherwise $i<j/400$. Decrease the bound further so a positive proportion of the original long chords still avoids $I$.

From these long chords select finitely many residue-adjustment patterns with intact disjoint arcs in the retained original cycle, avoiding $I$, the chosen $J_h$ and the deleted intervals. First partition into bins at these endpoints and on a fine grid. Then apply the theorem that every positive-proportion set of long chords contains any fixed permutation. Modulo $2d$, four- and six-chord patterns can save $-4,-6$ respectively. Taking $2d$ copies of each supplies every even residue. Fix a subdivision and then refine slowly so the total support has size $o(n)$. Each pattern preserves the pairing of its two pairs of physical endpoints, so even if its carrying arcs later reverse orientation as a whole, it can be used independently on the same simple cycle. [Patterns in long matching edges](eg64-energy-of-the-entire-cycle-matching.en.md) · [Residue adjustments and pairing](eg64-low-energy-subsets-of-cycle-permutation-matchings.zh.md)

In the crossing case start with the even cycle above, protecting $I$ and all adjustment arcs and retaining the extra $z$ off-cycle chords. Otherwise start from the Hamiltonian cycle, protecting $I$, the adjustment arcs and the entire original tracks of the chosen $J_h$. On each actual cycle one can simultaneously replace the chosen $J_h$ by their fixed shortest paths. By [shortening past half the order with protected arcs](eg64-rooted-path-spectrum-interpolation.zh.md), for any fixed small $\eta,\tau>0$ we can use positive even single-step savings at most $\eta n$ to reach actual lengths at most, respectively,

$$\frac n2+i-z+\tau n+o(n),\qquad
  \frac n2+i-\frac{j}{70}+\tau n+o(n).$$

The first estimate uses the protected boundary bound $i+o(n)$. The second also uses that each chosen $J_h$ has only $o(n)$ external endpoints. For small enough $\tau$ both bounds lie below $n/2$ by a fixed fraction of $n$. The crossing case starts above $0.9n$ and the noncrossing case has actual starting length greater than $n-j>0.9n$. All actual cycles have even length. Decrease $\kappa$ suitably and take $\eta<\kappa d/10$. Some step then has base length $B$ satisfying

$$\kappa dn/4\le B-T\le 3\kappa dn/4.$$

The difference $B-T$ is even. Use the adjustment support of size $o(n)$ to make the remaining saving a multiple of $d$, then take the appropriate number of reserves in $I$. This gives a $T$-cycle, a contradiction.

The same proof covers all order phases of [multisegment reroutings of a fixed step size](eg64-hamiltonian-bounded-span-reservoir.en.md). More precisely, suppose there are $\alpha n$ vertex-disjoint reroutings supported on at most a fixed $k$ disjoint original arcs of bounded length each. Each rerouting still joins the original endpoint pairs within these vertices and saves a fixed $d>0$ steps in total. For the four short segments in the crossing case or the two small arcs in the noncrossing case still take total length below $\min(\alpha/10,10^{-5})$. By disjointness of entire supports, the number of copies meeting these segments is at most their vertex count plus a constant for the cuts. Divide the remaining intact original track segments into a fixed number of small cells. Only boundedly many patterns meet cell boundaries. Classify the others by the cells of their at most $k$ arcs. Some class still has $\kappa n$ copies for fixed $\kappa>0$. Use the union of its at most $k$ cells as $I$. With cells sufficiently short, $i<\xi n/10$ or $i<j/400$ still holds in advance for the total number $i$ of their vertices. At most $2k$ original track edges leave the cells, so $|\partial I|\le i+2k$. The remaining counts, parity preservation and exact adjustment proceed unchanged.
