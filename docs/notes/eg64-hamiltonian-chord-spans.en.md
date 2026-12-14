# Chord spans at consecutive vertices of a Hamilton cycle

[中文原文](eg64-hamiltonian-chord-spans.zh.md) · [Catalogue](../library.en.md#n146) · [Lean scope](../lean.en.md) · [Computations](../../computations)

> Written and computational evidence. No complete Lean proof is claimed.

Let $C$ be a Hamilton cycle of length $n$ in a simple cubic graph. The remaining edges form a perfect matching. The **chord span** at a vertex is the distance on $C$ between the ends of its matching edge, measured on the shorter arc. Hamiltonian graphs of minimum degree at least three are known to have $n^{1-o(1)}$ distinct cycle lengths, a count that does not specify the integers realized. Here we seek the particular lengths $4,8,16$. See the [cycle-length count of Bucić, Gishboliner and Sudakov](https://doi.org/10.1017/fms.2022.42).

## Seven consecutive vertices of equal span

**Theorem.** If seven consecutive distinct vertices of $C$ have the same chord span, the graph has a cycle of length four, eight or sixteen. Hence in a cubic Hamiltonian graph avoiding these three lengths, every Hamilton cycle has at least $\lceil n/6\rceil$ adjacent pairs where the chord span changes ($n\ge7$).

Label the seven vertices $0,1,\ldots,6$ modulo $n$ and let their common span be $d$. We have $2\le d\le n/2$ and $n$ is even by cubicity. If $2d=n$, two neighboring diameters and two cycle edges make a four-cycle. Otherwise each directed chord displacement is uniquely $+d$ or $-d$. Equal signs at consecutive vertices give consecutive far endpoints and four distinct endpoints, hence a four-cycle. We may assume strict alternation. Reverse the numbering of the seven vertices if necessary so that even vertices jump by $+d$ and odd vertices by $-d$.

If $n-2d=2$, the chords from $1,2$ reach $1-d\equiv d+3$ and $d+2$, again giving a four-cycle. Assume $n-2d\ge4$. For $d=2,4,6$, vertices $0$ and $d$ both jump by $+d$, contradicting the matching edge $0d$. For $d=3,7$, one chord and the short arc already give length four or eight. For $d=5$ an eight-cycle visits

$$-4,-3,-2,3,4,5,0,1.$$

For $d\ge7$ use chords $0d$ and $6(6+d)$ and two arcs of length six to make a 14-cycle. In it replace the two steps through $3,4,5$ by

$$3,\ 3-d,\ 4-d,\ 5-d,\ 5.$$

The three shifted vertices avoid both old arcs. They precede $0$, and written as $n+3-d,\ldots,n+5-d$ their first is greater than $d+6$ and their last less than $n$. The rerouted cycle is simple and has length sixteen. ∎

## Six vertices do not suffice

**Proposition.** For every sufficiently large even $n$ there is a cubic Hamiltonian graph on $n$ vertices without cycles of lengths four, eight or sixteen, in which six consecutive vertices all have chord span forty.

Start with the $n$-cycle and add six chords at $0,\ldots,5$, going $+40$ from even vertices and $-40$ from odd ones. They are pairwise disjoint. For large $n$ any cycle of length at most sixteen lies in the three arcs $[-39,-35]$, $[0,5]$, $[40,44]$ and the six chords. The other gaps between the arcs each have length greater than sixteen, as does the original cycle.

The two outer arcs have three chords each to the odd and even vertices, respectively, of the central arc. A simple cycle using a side takes exactly two of its three chords. If it uses only one side the two connecting vertices on each arc are at the same distance, two or four, giving length six or ten. If it uses both sides, the four chords and two outer subarcs take at least eight steps and two nonempty middle paths are still needed. The middle paths are vertex-disjoint and total at most four steps. Each outer subarc has length at most four. To reach sixteen both outer subarcs must have length four and the middle paths must total four. But the endpoint pairs are then $0,4$ and $1,5$, and the only disjoint joining paths in the middle are $0,1$ and $4,5$, totaling two steps. Thus the initial graph avoids the three lengths.

We can complete the matching preserving the short-cycle conditions. Set $K=1+3(2^{16}-1)$, an upper bound on the order of a ball of radius sixteen in a graph of maximum degree three. Add chords between unmatched vertices at current distance greater than sixteen until this becomes impossible. None of these new chords lies on any cycle of length at most sixteen since no addition creates such a cycle. If unmatched vertices remain, they all lie in the radius-sixteen ball of any one of them, so number at most $K$.

Take two unmatched vertices $u,v$. Apart from the six prescribed chords at least $(n-K-12)/2$ matching edges are available for switching. For $n>5K+12$ there is such an edge $ab$ with both ends outside the radius-sixteen balls of $u,v$. Delete $ab$ and add $ua,vb$. A cycle using just one new edge has length greater than sixteen. If it uses both, one remaining path still joins distant groups, or one is an $a,b$ path avoiding $ab$. The latter, if present, has at least sixteen steps because $ab$ was on no cycle of length at most sixteen. So the new chords lie on no short cycle either. Each switch removes two unmatched vertices and enough edges remain available. After finitely many steps we have the desired cubic graph, retaining the Hamilton cycle and all six prescribed edges. ∎

More generally, for any integer $W\ge16$, six consecutive vertices of equal span cannot force a power cycle of length at most $W$. Take common span $d=W+6$ with alternating directions. The gaps between the three short arcs can all be made longer than $W$. Simple cycles wholly within the three arcs and six chords have length at most sixteen and the preceding classification excludes powers. Replace the radius sixteen throughout the matching and switching proof by $W$. For all sufficiently large even $n$ the resulting cubic Hamiltonian graph retains those six chords and has no power cycle of length at most $W$.

## Local density of shorter chords

The equal-span condition can be weakened. For $n\ge46$, if some $26$ consecutive vertices have spans at most $10$, a cycle of length four, eight or sixteen exists. For $n\ge49$ the same holds for $27$ consecutive vertices of span at most $11$. The second conclusion forces at least $\lceil n/54\rceil$ matching edges of span at least $12$ in any such graph avoiding the three lengths. Every sliding window of $27$ vertices meets a long-chord endpoint and each endpoint covers only $27$ windows.

The finite check works on an integer path. For span bound $w$ and window size $m$, keep the window with $w$ extra vertices on either side, giving $m+2w$ distinct vertices. Take the first unmatched window vertex $x$ and try each unmatched $y$ with $2\le |x-y|\le w$. If there is already a simple $x,y$ path of length three, seven or fifteen the new edge closes a forbidden cycle, so discard the choice. Recurse on every other choice. Each actual short-chord window gives such a branch. Omitting other outside chords and the wraparound edge only relaxes the search. For $(w,m)=(10,26),(11,27)$ the [verification program](../../computations/verify_hamiltonian_chord_windows.mjs) visits $285040,936540$ states respectively and cannot complete either window.

Both window sizes are sharp. With the first vertex labeled $0$, the following prescribed matchings cover $0,\ldots,24$ and $0,\ldots,25$ with maximum spans ten and eleven respectively.

| Maximum span | Prescribed edges |
|---|---|
| 10 | $(-7,1),(-4,5),(0,2),(3,7),(4,10),(6,8),(9,14),(11,16),(12,18),(13,15),(17,23),(19,21),(20,24),(22,31)$ |
| 11 | $(-11,0),(-6,3),(1,5),(2,8),(4,6),(7,11),(9,13),(10,16),(12,14),(15,20),(17,22),(18,29),(19,21),(23,25),(24,32)$ |

Add the given edges to the integer path containing all their endpoints. Enumerating simple cycles of length at most sixteen from every vertex gives the same length set in both rows, $\{3,5,6,7,9,10,11,12,13,14,15\}$. Embed the path on a sufficiently large even cycle with the unused arc longer than sixteen. This adds no short cycle. Apply the distant matching and switching argument from the six-vertex construction with six replaced by the number of prescribed edges in the row. Both examples therefore extend to cubic Hamiltonian graphs avoiding four-, eight- and sixteen-cycles.

The seven-vertex theorem uses equal-span chords for a two-step adjustment on a 14-cycle. The six-vertex construction can push the possible shortest power length beyond any fixed bound, with the construction depending on the bound. The general conjecture still requires handling Hamiltonian graphs with constantly changing adjacent spans and many long chords, as well as non-Hamiltonian graphs.
