# Span-five chords covering half an even cycle force a power cycle

[中文原文](eg64-dec10-span-five-half.zh.md) · [Catalogue](../library.en.md#n096) · [Lean scope](../lean.en.md)

> Written result. No complete Lean proof is claimed.

This uniform criterion was subsequently strengthened to an [exact threshold for each even cycle length](eg64-dec10-span-five-exact.en.md), including constructions failing with one fewer chord.

Let $C$ be a simple even cycle of length $L\ge10$ with a specified set of span-five chords having disjoint ends and covering $z=2m$ cycle vertices. **If $z\ge L/2$, then $C$ together with the chords contains a 4-cycle, an 8-cycle or a simple cycle of length $P$, the largest power of two at most $L$.** No assumptions on uncovered cycle vertices or outside edges are needed.

The argument is noncomputational. The [earlier span-five criterion](eg64-dec10-span-five.en.md) gives an interval of consecutive even lengths and can also work with fewer chords when $P$ is close to $L$. Here we seek a uniform threshold even when $L$ is close to the next power of two. The chord set at the end covers $L/2-5$ vertices yet has no power cycle, so the asymptotic coefficient one half cannot be reduced.

## Spacing of starts and independent shortenings

For $L=10$ the span-five chords are diameters. Covering half the vertices requires at least three. Three of the five diameter positions necessarily contain two cyclically adjacent positions, giving a 4-cycle together with two cycle edges. Henceforth $L\ge12$. Write each chord uniquely as $i\sim i+5$, with indices taken forward modulo the cycle length. Assume there is no 4- or 8-cycle.

* Starts cannot differ by one or three steps. The two chords with two equal-length cycle arcs close to a 4- or 8-cycle respectively. Nor can they differ by five since they would share an end.
* The starts $i,i+2,i+4$ cannot all occur. Translating to $i=0$, the sequence $0,1,2,7,8,9,4,5,0$ gives an 8-cycle.
* Each window of five sites contains at most two starts. After excluding adjacent starts, three would have to form the forbidden $0,2,4$ pattern.

The chord from $i$ alone can replace the forward arc $[i,i+5]$ and save four steps. Two such replacements can conflict only when the arc between their starts in some direction has fewer than five steps. Since each five-site window has at most two starts, conflicting starts are consecutive in the cyclic order of all starts. Thus at least $\lfloor m/2\rfloor$ nonconflicting chords can be selected. When replacements are confined to a given linear arc, taking alternate starts in linear order similarly selects at least $\lceil m'/2\rceil$ of $m'$ candidates. The interiors of the shortened arcs are disjoint, and any subset of the selected chords still produces a simple cycle.

For $L\equiv0\pmod4$ put $q=(L-P)/4$. Since $P>L/2$ and $m\ge L/4$, we have $q<m/2$. Any $q$ selected chords give the desired cycle (for $q=0$ just retain $C$).

## When the required saving is two modulo four

Let $L=4t+2$ and $m\ge t+1$. Write $L-P=4q+2$. Then $P\ge2t+2$, so
$$
                 0\le q\le \lfloor(t-1)/2\rfloor\le\lfloor(m-2)/2\rfloor.
$$
Two starts must be two steps apart, or consecutive starts are at least four apart and $L\ge4m$, contrary to $m\ge t+1$.

Use the following two local replacements. Each reroutes just one arc by a specified simple path. Subsequent single-chord replacements avoid the interior of that arc. Number from the first start as zero.

1. For starts $0,2$, use $0,5,4,3,2,7$ instead of $[0,7]$, saving two steps. Any single-chord arc intersecting the interior of $[0,7]$ must start in $[-4,6]$. By the forbidden distances above and the exclusions of $-2,0,2$ and $0,2,4$, only $-4,0,2,6$ are possible. If there is no pair of starts four steps apart anywhere, $-4,6$ are impossible as well.
2. For starts $0,4$, use $0,5,4,9$ instead of $[0,9]$, saving six steps. Conflicting starts lie in $[-4,8]$. Odd indices are excluded by differences one, three or five. The start $2$ is also impossible. At most one of $-4,-2$ is possible (both with $0$ give a forbidden triple), and similarly at most one of $6,8$. Including $0,4$, at most four candidates are lost. This replacement is used only for $q\ge1$, when $L\ge14$ and the indicated integer interval does not wrap a full turn.

If $q=0$ the first replacement suffices. For $q\ge1$ with a difference four, use the second. In the outside linear arc we can independently choose at least $\lceil(m-4)/2\rceil\ge q-1$ chords. Using $q-1$ more gives exactly $6+4(q-1)=L-P$ savings. In the absence of any difference four, use the first replacement. Now only two candidates are lost and we can independently choose at least $\lceil(m-2)/2\rceil\ge q$ outside. Use $q$ more. ∎

If starts have neither difference two nor difference four, gaps are at least six and $z/L\le1/3$. There is no uniform guarantee of a power cycle in this case. For instance take $L\equiv6\pmod{12}$, $L>10$ and place a span-five chord every six steps. Internal cycles have length six while simple cycles around the whole chain have length $L-4j\equiv2\pmod4$. This example covers exactly one third.

## Sharpness of the asymptotic coefficient near one half

For any sufficiently large power of two $P$ take $L=2P-2$, $m=P/2-3$, adding on a consecutive arc $[0,4m+1]$ of the original cycle the chords
$$
                     (4i,4i+5)\qquad(0\le i<m).
$$
They form a matching covering $z=2m=P-6=L/2-5$ vertices.

The linear arc and the chords form a chain of 6-cycles. Consecutive cycles share just one cycle edge, and nonconsecutive cycles do not meet. Every local simple cycle has length two modulo four. To see this, add one 6-cycle at a time. A new cycle crossing the ends of the last shared edge and using private edges from both sides must use five steps in the new block. Replacing this portion by the shared edge gives a simple cycle in the previous stage, shorter by four. All other simple cycles are on one side, proving the claim by induction.

Every simple cycle outside the chain must use the entire complementary arc, which has no internal chords. A path in the chain from $0$ to $4m+1$ has at least $2m-1$ steps. Give the vertices in the chain integer heights
$$
h(4j)=2j,\quad h(4j+1)=2j-1,\quad h(4j+2)=2j,\quad h(4j+3)=2j+1 .
$$
Each chord and each unit edge changes height by just one, so the path length is at least the height difference of its ends. Thus a cycle using the complementary arc has length at least
$$
                    L-(4m+1)+(2m-1)=L-2m-2=P+2 ,
$$
and at most $L<2P$. Hence **the graph consisting of this cycle and the specified chords has no simple cycle of power-of-two length**. It has degree-two vertices and is no counterexample to the original conjecture.

Moreover, for any prescribed finite $K$, taking $P$ sufficiently large permits completion to a simple bipartite Hamiltonian cubic graph retaining the chords and introducing no new cycle of length at most $K$. The original span-five chords all cross parity classes. The two colors have equally many unmatched vertices, linearly many of each. Complete by [distant matching and edge switching in the equality construction](eg64-dec10-span-equality.en.md). Forbid new short cycles through $\max(K,6)$ when adding edges. Then no further span-five chord can be added since it would make a 6-cycle with a five-step original arc. Thus actual bipartite Hamiltonian cubic graphs can have coverage $1/2-5/L$ and avoid all power cycles up to any prescribed length. The completion offers no guarantee against longer power cycles.
