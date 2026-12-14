# Equality in the two-thirds bound for one span and a strict improvement for long spans

[中文原文](eg64-dec10-span-equality.zh.md) · [Catalogue](../library.en.md#n093) · [Lean scope](../lean.en.md) · [Computations](../../computations)

> Written and computational evidence. No complete Lean proof is claimed.

Use the [single-span density theorem](eg64-dec10-span-density.en.md). Let $C$ be an oriented cycle of length $L$ of the chosen 2-factor, $d$ a fixed unoriented chord span, $A$ the number of cycle vertices covered by matching edges of span $d$, and $r=L-2d$. Throughout, the original graph has no 4-, 8- or 16-cycle.

## Exact bounds in the eighty local state graphs

Put $d'=\min(d,9)$ and $r'=\min(r,9)$. Find the maximum mean edge weight of a directed cycle in the seven-symbol state graph. For any proposed rational $p/q$, verify $h(v)-h(u)\ge qw-p$ edge by edge for an upper bound. Then verify that the tight edges contain a directed cycle. This proves the exact extremum in the **state graph**. It gives an upper bound for actual graphs, with no assertion of an actual completion of matching order in every representative.

| $d'\backslash r'$ | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 |
|---|---|---|---|---|---|---|---|---|---|---|
| 2 | — | 0 | 1/3 | 4/7 | — | 0 | 1/5 | 2/5 | 2/3 | 2/3 |
| 3 | 0 | 0 | — | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| 4 | — | 4/9 | 1/5 | 0 | 1/2 | 1/3 | 2/7 | 4/7 | 4/7 | 4/7 |
| 5 | 1/5 | 4/11 | 0 | 6/13 | 4/13 | 8/15 | — | 8/15 | 2/3 | 2/3 |
| 6 | 1/2 | 0 | 2/7 | 2/5 | — | 4/7 | 4/17 | 1/2 | 14/25 | 14/25 |
| 7 | 0 | 0 | — | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| 8 or 9 | 1/2 | 8/15 | 1/2 | 10/17 | 1/2 | 14/23 | 1/2 | 10/17 | 2/3 | 2/3 |

A dash means there is no legal eight-symbol word. Among local bounds strictly below $2/3$ the worst value is $14/23$, dropping to $4/7$ for nonequality representatives with even $L$.

For $p/q=2/3$ consider edges tight in the potential inequality. Only the following components can support infinite periodic words. Each is a single directed cycle, with its period given up to cyclic shift.

| $d'$ | $r'$ | All periodic words | Total local states |
|---|---|---|---:|
| 2 | 8 or 9 | `+0-` | 41 |
| 5 | 8 or 9 | `+-+00-` | 107 |
| 8 or 9 | 8 or 9 | `+-+-0-0-0-+-+0+0+0` | 313 |

The [exact rational bounds, tight components and actual path checks](../../computations/check_dec10_span_equality.py) can be recomputed by `python -B check_dec10_span_equality.py`. In an equality representative, if the actual cycle also satisfies $A=2L/3$, its closed state walk has zero slack. Each step stays in the corresponding component in the table. Thus $L$ is divisible by the period of the word. In the actual matching, translating the positions of $+$ by $d$ gives exactly those of $-$. The unique allowable residue classes in the three rows are $2\bmod3$, $5\bmod6$ and $9\bmod18$, respectively. In particular $d=8$ cannot actually attain $2/3$.

## A uniform positive gap for long spans

**Theorem.** If the original graph also has no 32-cycle, then for each $d\ge8$,
$$
                  A/L\le 2/3-1/6228.
$$
Here $C$ can be just one cycle of the 2-factor.

We need only treat the four representatives with $313$ states. The others already have $A/L\le14/23$. Put $\Delta=2L-3A$. Each nontight edge has integer slack at least one and the total slack around the cycle is $\Delta$. Thus at most $\Delta$ steps are nontight.

Suppose a walk consisting of tight edges contains a segment of 64 positions with at least 313 tight steps on either side. This middle segment follows the unique eighteen-state cycle in order. Indeed each of the flanking runs of 313 steps repeats a vertex among the 313 states. Both repeated vertices must be in the unique strongly connected component containing a directed cycle. The walk between them must stay within the same component. We may repeat the closed walk periodically, so the argument applies even when $L$ is shorter than this extended window.

If $3\cdot692\Delta<L$, choose a cycle position $j$ so that the three 64-symbol windows starting at $j,j+d,j+2d$, with 313 steps before and after each, are all tight. Each nontight step rules out at most $313+64+313+2=692$ starting positions for each translate. All three windows read the period-eighteen word above. Advance at most seventeen steps within the first window to set its phase at the beginning of the displayed word. In each eighteen consecutive positions, the six $+$ sites of the first window must be $-$ at the corresponding sites of the next window, since they are joined by the matching. The only phase shift taking all six $+$ sites to all six $-$ sites in this word is nine. The same relation holds between the second and third windows. Hence their phases in order are $0,9,0$.

If $8\le d\le14$, the first two windows overlap for at least eighteen steps on the actual cycle. As parts of the same actual symbol sequence their phase difference is both $d$ and nine modulo eighteen, leaving $d=9$. Number from zero at the adjusted phase. The period-eighteen word gives the 16-cycle
$$
0,1,2,11,12,13,14,15,16,25,26,27,18,19,10,9,0 .
$$
For $L\le27$ we must check for vertex coincidences from wraparound. Here $r\ge8$, so only $L=26,27$ remain. Both 64-site windows follow the eighteen-periodic word over at least a full turn plus eighteen positions. Thus $L$ must be a multiple of eighteen, excluding both values. For $L\ge28$ the listed vertices before closure are distinct.

If $d\ge15$, follow in order
$$
     T^{14},\ +d,\ T^{-11},\ +d,\ T^{-2},\ -d,\ T^{-1},\ -d.
$$
The four matching steps start at $14,d+3,2d+1,d$ with phases $14,12,1,9$, having the indicated signs. The four cycle arcs occupy $[0,14]$, $[d+3,d+14]$, $[2d+1,2d+3]$ and $[d,d+1]$. They are pairwise disjoint without wraparound by $d\ge15$ and $r\ge8$. The resulting simple cycle has length $14+11+2+1+4=32$. Both cases contradict the hypotheses. Thus $\Delta\ge L/2076$, proving the inequality.

When only 4, 8 and 16 are forbidden, the last row also has actual equality examples. Fix any $d\ge27$ with $d\equiv9\pmod{18}$. On a very long cycle of length divisible by eighteen use the periodic word in the table, matching each $+$ site at displacement $+d$. For $L>16d+32$, a path of total length at most sixteen from phase $i$ can be checked in coordinates $(h,v)$. Its actual coordinate is $h+dv\pmod L$, a factor edge changes $h$ by one, a matching edge changes $v$ by one and the sign is given by $h+9v\pmod{18}$. Two visited points project to the same vertex exactly when their coordinate pairs agree, since $|\Delta h|,|\Delta v|\le16$, $d>16$ and $L>16d+32$. The checking program enumerates these paths from the eighteen starting phases and finds no 4-, 8- or 16-cycle in the partial graph. The unmatched third of the vertices can be paired to complete a perfect matching as in the next section, preserving these exclusions.

## Equality cycles for span five and larger powers

Let $d=5$ and $A=2L/3$. The tight word divides the $L=6k$ vertices into blocks $[6i,6i+5]$. Inside each block is a 6-cycle closed by the chord $6i\sim6i+5$. Successive blocks are joined by the original cycle edge $6i+5\sim6i+6$ and the span-five chord $6i+2\sim6i+7$.

Follow the cycle of blocks, choosing either connector across each boundary. For the same type of incoming and outgoing connector at a block, its ports are adjacent on the 6-cycle, giving one or five steps. For different types they are two steps apart, giving two or four steps. If $k$ is even choose the same type throughout. All simple cycle lengths $2k+4j$, $0\le j\le k$, occur and include a power of two. If $k$ is odd, change type exactly twice and fix the two switching blocks at two steps each. We get every multiple of four from $2k+2$ to $6k-6$. For $k\ge5$ the upper end is at least twice the lower, and for $k=3$ we have an 8-cycle. The condition $r\ge8$ ensures $k\ge3$.

For an even factor cycle there is already a [power-cycle criterion for the entire graph at span-five coverage of at least five eighths](eg64-dec10-span-five.en.md) below this extremum. We show here that the power cycle at equality cannot be given a uniform length bound independent of $k$. Take $k>K$. Any simple cycle of length at most $K$ misses some block boundary. If it crosses blocks, it must use both connectors at each traversed boundary along the open chain. Inside the leftmost block the exits $2,5$ are joined in three steps. In the rightmost the entries $0,1$ are joined in one or five steps. In each internal block two internally disjoint through paths can only use $0\sim5$ and $1\sim2$, totaling two steps. Joining each side to itself instead would give two cycles. Thus crossing $b\ge2$ blocks has total length $4b-2$ or $4b+2$. A cycle within one block has length six. None of these lengths is a power of two.

All assigned edges cross parity classes, so the partial graph is bipartite. There are $L/3$ unpaired vertices, half black and half white. Take $6k$ very large. Keep all assigned edges and add as many black-white matching edges as possible on the free sites subject to no added edge lying on any cycle of length at most $K$. If the matching is incomplete, every unmatched black and unmatched white vertex must be at distance at most $K$ from each other. The ball bound for maximum degree three bounds the total number of unmatched vertices in terms of $K$ alone. Thus linearly many matching edges have been added. Take an unmatched black vertex $x$ and white vertex $y$, find an added edge $uv$ with both ends at distance greater than $K$ from both $x,y$, $u$ white and $v$ black, and replace it by $xu,yv$. A short cycle using just one new edge is impossible. One using both has either an old path connecting distant points or an old $u,v$ path of length at least $K$ (otherwise the previously added $uv$ was on a short cycle). This allows us to match two more vertices, a contradiction. This method also applies to the period-eighteen example of the previous section with $K=16$. Its zero sites are balanced between black and white since both the cycle and the assigned matching edges are balanced. Ultimately no short cycle was added, so neither could any additional chord of the same span push coverage beyond $2/3$. Thus bipartite Hamiltonian cubic graphs attaining equality for span five can avoid power cycles up to any prescribed finite length.

## Consequence for general minimum-order counterexamples

In summary, in a graph avoiding **all** power cycles, if any one span covers exactly two thirds of a factor cycle then that span can only be two. The cycle partitions into disjoint triangles according to `+0-`. If the factor cycle is Hamiltonian, the whole graph is a triangle expansion of a cubic graph. Contracting the triangles gives no loop because the third corner cannot be matched to another vertex of its own triangle. Parallel edges would give a 4-cycle in the original graph by taking a single step between ports in each triangle. Thus the base is simple. It is strictly smaller and has minimum degree three. If the original graph were of minimum order among all counterexamples, the base would have a power cycle. Lifting with one step in each triangle gives a simple power cycle of twice the length in the original graph, a contradiction. Thus in such a Hamiltonian minimum-order counterexample the coverage of every span is strictly below two thirds. For a single nonspanning factor cycle we obtain only its partition into triangles.
