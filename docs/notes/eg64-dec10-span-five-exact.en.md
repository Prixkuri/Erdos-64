# The exact number of span-five chords needed on an even cycle

[中文原文](eg64-dec10-span-five-exact.zh.md) · [Catalogue](../library.en.md#n095) · [Lean scope](../lean.en.md) · [Computations](../../computations)

> Written result. No complete Lean proof is claimed.

On an even cycle of length $L\ge10$ add chords of span five in the given cyclic order, with no shared ends. Let $m_*(L)$ be the least number of chords guaranteeing a simple cycle of power length. Every choice with at least $m_*(L)$ chords succeeds and, when $m_*(L)>0$, some choice with exactly one fewer fails. We need not bring unmatched vertices up to degree three. Even when the cycle belongs to a larger graph, the upper bounds use just the given edges.

Let $P$ be the largest power of two at most $L$. The **exact values** are as follows.

| Condition | $m_*(L)$ |
|---|---:|
| $L=P$ | $0$ |
| $4\mid L$ and $L>P$ | $(L-P)/2-1$ |
| $L=P+2$ | $\lfloor L/4\rfloor$ |
| $L\equiv2\pmod4$ and $L>P+2$ | $\max\{\lfloor L/6\rfloor+1,(L-P)/2\}$ |

For example at $L=16,18,20,22,24,26,28,30,32$ the numbers are $0,4,1,4,3,5,5,7,0$, respectively. In particular, for a coverage guarantee independent of $L$, span-five chords covering half the cycle vertices always suffice. At infinitely many orders one can still avoid every power cycle with $L/2-3$ vertices covered. The proof below does not depend on programs. A separate [direct enumeration of chord sets](../../computations/crosscheck_dec10_five_exact.py) for all even $10\le L\le30$ agrees with the formula.

## Two kinds of shortening that can be combined

For $L=10$, any two of the five diameter chords have starting positions at distance one or two on a 5-cycle. In the first case two one-step arcs give a 4-cycle, in the second two three-step arcs give an 8-cycle. One chord creates just two 6-cycles in addition to the original cycle. Henceforth $L\ge12$. If there is already a 4- or 8-cycle we are done. Otherwise each chord has a unique clockwise start $i$ and end $i+5$. Starts cannot differ by one, three or five steps. The first two differences give a 4- or 8-cycle, and the last repeats an end. Nor can there be three starts $i,i+2,i+4$. Translating to zero, the sequence $0,1,2,7,8,9,4,5,0$ is an 8-cycle.

Thus every five-site window contains at most two starts. A single chord can replace its five-step arc and save four steps. If two such arcs overlap internally then their starts must be consecutive in the cyclic order of all starts. Hence at least $\lfloor m/2\rfloor$ of $m$ chords can be used independently. If the order is cut open with no conflict across the cut, at least $\lceil m/2\rceil$ can be used. Any subset of these replacements still gives one simple cycle.

Two further replacements change the residue modulo four. The [local proof of the half-coverage theorem](eg64-dec10-span-five-half.en.md) gives the following precise counts. With starts $0,4$ at distance four, replace the nine-step arc by $0,5,4,9$ to save six. Conflicting starts lie in $[-4,8]$. Apart from $0,4$ there is at most one of $-4,-2$ and at most one of $6,8$. Thus on the remaining linear arc we can independently save another $4j$ for $0\le j\le\lceil(m-4)/2\rceil$ (choosing none is always allowed). If there is no difference four anywhere but there are starts $0,2$, replace the seven-step arc by $0,5,4,3,2,7$, saving two. Only the starts $0,2$ conflict, so another $4j$ can be saved for $0\le j\le\lceil(m-2)/2\rceil$. If we need only save two, any pair at difference two suffices.

## Upper bounds

When $4\mid L$ and $L>P$, write $L-P=4q$. For $m\ge2q$ we may save four steps independently $q$ times. For $m=2q-1$ we have $4m<L$ since $P>L/2$. Some gap between consecutive starts around the circle must be at least five. Cutting there leaves no conflict across the cut, so from the odd number of starts we can choose $\lceil m/2\rceil=q$ chords. Both cases give a $P$-cycle.

When $L\equiv2\pmod4$ and $L>P+2$, write $L-P=4q+2$ with $q\ge1$. The bound in the table gives $m>L/6$ and $m\ge2q+1$. The first ensures a gap of at most five between consecutive starts, hence a difference of two or four. If a difference four occurs, first save six and then take $q-1\le\lceil(m-4)/2\rceil$ nonconflicting chords. Otherwise first save two, then use $q\le\lceil(m-2)/2\rceil$ chords. Both yield a $P$-cycle.

Finally let $L=P+2=4t+2$ and $m\ge t$. A difference two immediately saves two steps giving $P$. Otherwise gaps are at least four and cannot equal five. From total length $4t+2$ it follows that $m=t$, exactly one gap is six and all others are four. Rotate the numbering so that the starts are $0,4,\ldots,4(m-1)$. On the original arc from $0$ to $4m+1$ use all chords successively, moving back one step between consecutive chords. This gives a simple path of length $2m-1$ and saves $2m+2$ steps. It closes with the complementary arc to a cycle of length $L-2m-2=2t=P/2$. The case $L=10$ was handled separately.

## Lower bounds for each row

On eight successive vertices $0,\ldots,7$ add chords $(0,5),(2,7)$. This block consists of three three-step paths between $2,5$. Every internal cycle has length six and the shortest path from $0$ to $7$ has three steps, saving at most four. Repeat on disjoint eight-vertex blocks on the original cycle. A simple cycle crossing blocks must traverse them all and has length between $L-4h$ and $L$, where $h$ counts the blocks.

* For $L-P=4q>0$ take $h=q-1$, giving $2q-2$ chords. Every cycle going through the blocks is longer than $P$. For $q=1$ take the original chordless cycle.
* For $L-P=4q+2$ and $q\ge1$ take $h=q$, giving $2q$ chords. Cycles crossing the blocks have length at least $P+2$. Alternatively, in each of $\lfloor L/6\rfloor$ disjoint six-vertex blocks add a chord between its ends. The only internal cycles again have length six and all cycles crossing blocks have lengths $L-4j\equiv2\pmod4$. The larger of the two chord counts is precisely one below the threshold in the table. All these blocks fit since $P>L/2$.

For $L=P+2\ge18$ take $m=P/4-1$ and add only $(4i,4i+5)$ for $0\le i<m$. In the arc $[0,4m+1]$ successive 6-cycles share an edge, and nonconsecutive ones are disjoint. Every cycle in the chain has length two modulo four. If a cycle crosses the shared edge between the last 6-cycle and the preceding chain, it must use five steps in the new block. Replacing these by the shared edge gives a cycle in the preceding chain shorter by four. The other cycles stay on one side, proving the claim by induction.

Every cycle outside the chain uses the full complementary arc. To count the remaining actual terminal path, write $a_i=4i,b_i=4i+1$. From layer $i$ to layer $i+1$ the only connections are the chord $a_i b_{i+1}$ and the three-step chain $b_i\leadsto a_{i+1}$. The terminal path must cross each boundary an odd number of times and at most twice, hence exactly once, in increasing layer order. If it chooses $x$ chords in $j$ nonempty consecutive runs of choices, the total saving from the original long arc is $2(x+j)$. Each chosen chord saves two in the interlayer portion. The horizontal edge inside a layer is needed only when consecutive choices have the same type. Treat the positions before and after the chain as nonchord choices. There are exactly $2j$ switches, saving one each. For $x>0$ we have $1\le j\le m-x+1$, so the saving is between four and $2m+2$. Cycle lengths outside the chain can only be $P+2$ or in $[P/2+2,P-2]$, all nonpowers. This failing example uses exactly one fewer chord. The entire table follows. ∎
