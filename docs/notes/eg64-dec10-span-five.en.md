# Span-five chords on an even cycle and consecutive even cycle lengths

[中文原文](eg64-dec10-span-five.zh.md) · [Catalogue](../library.en.md#n094) · [Lean scope](../lean.en.md) · [Computations](../../computations)

> Written and computational evidence. No complete Lean proof is claimed.

For the existence of just one power cycle there is also an [exact threshold for each cycle length](eg64-dec10-span-five-exact.en.md). Here we retain the conclusion giving a longer interval of consecutive even lengths.

Let $C$ be an even cycle of length $L\ge10$ in a simple graph, with a specified set of chords having pairwise disjoint ends. Let $z$ be the number of vertices covered by the specified chords of span five, where span is measured along the shorter arc. We need no Hamiltonicity of $C$ and no degree condition on other vertices.

**Theorem.** Either $C$ with the chords already contains a 4-, 8- or 16-cycle, or there is a simple cycle of length $m$ for every even integer $m$ with
$$
                  L-4\max(0,z-L/2)\le m\le L
$$
In particular let $P$ be the largest power of two at most $L$. If $z\ge L/2+\lceil(L-P)/4\rceil$, the graph contains a power cycle. Uniformly, coverage of at least $5/8$ suffices. This applies even when $L$ is near the next power of two.

**Counting.** Assume there is no cycle of length 4, 8 or 16. As in the [single-span proof](eg64-dec10-span-density.en.md), record symbols $+,-,0$ along $C$ for a partner five steps forward, one five steps back, or a vertex outside the chosen span-five chords. For $L=10$ mark both ends of a diameter chord $+$. Let $g$ count occurrences of the six-symbol string `+-+00-` in the cyclic word. Then
$$
                       g\ge z-L/2.
$$
Here is a finite certificate. For the ten representatives $r=\min(L-10,9)$ take the directed graph on seven-symbol overlaps obtained from legal eight-symbol words. Give an edge $u\to v$ weight $w=1$ if its last symbol is nonzero, and zero otherwise. Put $I=1$ if the last six symbols of $v$ are `+-+00-` and zero otherwise. Verify an integer potential edge by edge with
$$
                     h(v)-h(u)\ge6w-3-6I .
$$
Summing around $C$ gives the asserted count. The single-span proof above explains the truncation to representatives, symbol consistency and retention of every real window. The [verifier](../../computations/verify_dec10_span_five.py) starts with zero potentials and relaxes the inequalities, then traverses every edge separately to check the final inequalities. Run `python -B verify_dec10_span_five.py` from `computations/`.

**Joining the changes in one cycle.** No nonempty proper prefix of the six-symbol string is a suffix, so the six-vertex blocks of the occurrences are disjoint. When a block starts at $i$ there are chords $(i,i+5)$ and $(i+2,i+7)$ modulo $L$. In any subset of the blocks replace the five-step arc by its end-to-end chord. Each independently saves four steps, giving cycles with savings $0,4,\ldots,4g$.

Now assume $g\ge1$. If at least one vertex outside all blocks follows some block, replace the seven-step arc from its start $i$ to $i+7$ by
$$
                i,\ i+5,\ i+4,\ i+3,\ i+2,\ i+7 .
$$
This saves two steps and shares at most the junction $i+7$ with the next block. Each of the other $g-1$ blocks can still save four steps. If every block is followed immediately by another then the blocks partition all vertices. Take two consecutive blocks and use the chord from $i+2$ to $i+7$ to cross the junction. In the first block go from $i$ to $i+2$ and in the second from $i+7$ to $i+11$. Both portions can use two or four steps on their respective 6-cycles. With the crossing chord the total length can be five, seven or nine in place of the original eleven-edge arc. Thus these blocks together can save two or six steps while each of the remaining $g-2$ blocks can still save four. In both cases all savings $2+4j$, $0\le j\le g-1$, are possible. Every rerouting is confined to arcs with disjoint interiors on the original cycle and uses a simple path, so the combination still gives one simple cycle.

Together the residue classes give all even savings from $0$ through $4g$. Even the shortest resulting length is at least $L-4\lfloor L/6\rfloor\ge4$. The theorem follows from $g\ge\max(0,z-L/2)$. Without enough span-five chords the shortening argument offers no guarantee of a power cycle.
